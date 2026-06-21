// Copyright 2026, QunDev (tissot)

//! Build-time-gated rewrite of the hardware key-attestation RootOfTrust inside the leaf
//! certificate that keystore2 returns to an app.
//!
//! On an unlocked bootloader the TEE (Keymaster 3.0) honestly reports deviceLocked=false /
//! verifiedBootState=Unverified in the attestation extension. For LOCAL detector apps that only
//! READ those fields and do NOT verify the leaf signature / chain up to Google's hardware
//! attestation root, we flip them to deviceLocked=true / verifiedBootState=Verified.
//!
//! This deliberately leaves the leaf SIGNATURE unrecomputed (the edits are same-length, in
//! place), so it does NOT defeat a chain-verifying verifier or Play Integrity STRONG — that
//! would require a TEE batch key / valid keybox, which we do not have. Scope: "group 1" only.
//!
//! Safety: this code runs in the keystore2 binder path that every AndroidKeyStore consumer flows
//! through. It is panic-free, validates every offset/tag/length BEFORE writing a byte, and is a
//! no-op (returns false, buffer untouched) for non-attestation keys or any structural mismatch.
//! The caller clones the original bytes and only commits on success.

/// Attestation extension OID 1.3.6.1.4.1.11129.2.1.17, as the DER *contents* of the OID value
/// (the bytes that follow the `06 <len>` tag/length).
const ATTEST_OID_DER: [u8; 10] =
    [0x2b, 0x06, 0x01, 0x04, 0x01, 0xd6, 0x79, 0x02, 0x01, 0x11];

/// DER tag bytes of the EXPLICIT context tag [704] that wraps RootOfTrust inside the
/// teeEnforced AuthorizationList. 0xBF = context|constructed|high-tag-number escape; 0x85 0x40
/// is the base-128 encoding of 704.
const ROT_TAG: [u8; 3] = [0xBF, 0x85, 0x40];

const BOOLEAN_TRUE: u8 = 0xFF;
const VERIFIED_BOOT_STATE_VERIFIED: u8 = 0x00;
/// SecurityLevel::TrustedEnvironment (Software=0, TrustedEnvironment=1, StrongBox=2).
const SECURITY_LEVEL_TEE: u8 = 0x01;

/// Opt-in switch. Default **false** (OFF): TrickyStore now provides full
/// hardware-rooted key attestation (valid keybox), which supersedes this
/// software-rooted field-rewriter AND would have its keybox signature CORRUPTED
/// if this patch also rewrote the same attestation. Keep the code as a keybox-free
/// fallback for simple field-reading detectors, but leave it OFF so it never
/// conflicts with TrickyStore. Enable with `setprop persist.security.attest_spoof true`.
pub fn spoof_enabled() -> bool {
    rustutils::system_properties::read_bool("persist.security.attest_spoof", false).unwrap_or(false)
}

/// Only rewrite for third-party app UIDs (>= AID_APP_START). Never touch system/privileged
/// callers, whose keystore use must stay byte-identical to stock.
pub fn spoof_applies_to_uid(uid: u32) -> bool {
    uid >= 10000
}

/// Decode a DER length at `buf[pos]`. Returns `(value_len, header_len)` where `header_len` is
/// the number of bytes the length field itself occupies. Rejects the indefinite form and
/// absurdly large long forms. Never panics.
fn read_len(buf: &[u8], pos: usize) -> Option<(usize, usize)> {
    let first = *buf.get(pos)?;
    if first & 0x80 == 0 {
        return Some((first as usize, 1));
    }
    let n = (first & 0x7f) as usize;
    if n == 0 || n > 4 {
        return None;
    }
    let mut val: usize = 0;
    for i in 0..n {
        val = (val << 8) | (*buf.get(pos + 1 + i)? as usize);
    }
    Some((val, 1 + n))
}

/// First occurrence of `needle` in `hay`.
fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || hay.len() < needle.len() {
        return None;
    }
    hay.windows(needle.len()).position(|w| w == needle)
}

/// Locate the two SecurityLevel ENUMERATED value offsets (attestationSecurityLevel and
/// keymasterSecurityLevel) at the start of the KeyDescription, given the OID offset. The
/// extension layout is: `06 0A <oid>` then extnValue `04 <len>` wrapping the KeyDescription
/// SEQUENCE `30 <len> 02 <attVer> 0A 01 <attSec> 02 <kmVer> 0A 01 <kmSec> ...`.
fn find_security_level_offsets(leaf_der: &[u8], oid_at: usize) -> Option<(usize, usize)> {
    let mut p = oid_at + ATTEST_OID_DER.len(); // extnValue OCTET STRING tag

    if *leaf_der.get(p)? != 0x04 {
        return None;
    }
    p += 1;
    let (_v_len, v_hdr) = read_len(leaf_der, p)?;
    p += v_hdr;

    // KeyDescription SEQUENCE
    if *leaf_der.get(p)? != 0x30 {
        return None;
    }
    p += 1;
    let (_kd_len, kd_hdr) = read_len(leaf_der, p)?;
    p += kd_hdr;

    // attestationVersion INTEGER -> skip
    if *leaf_der.get(p)? != 0x02 {
        return None;
    }
    let (av_len, av_hdr) = read_len(leaf_der, p + 1)?;
    p = (p + 1 + av_hdr).checked_add(av_len)?;

    // attestationSecurityLevel ENUMERATED: 0A 01 <val>
    if *leaf_der.get(p)? != 0x0A {
        return None;
    }
    let (asl_len, asl_hdr) = read_len(leaf_der, p + 1)?;
    if asl_len != 1 {
        return None;
    }
    let att_sec_off = p + 1 + asl_hdr;
    if att_sec_off >= leaf_der.len() {
        return None;
    }
    p = att_sec_off + 1;

    // keymasterVersion INTEGER -> skip
    if *leaf_der.get(p)? != 0x02 {
        return None;
    }
    let (kv_len, kv_hdr) = read_len(leaf_der, p + 1)?;
    p = (p + 1 + kv_hdr).checked_add(kv_len)?;

    // keymasterSecurityLevel ENUMERATED: 0A 01 <val>
    if *leaf_der.get(p)? != 0x0A {
        return None;
    }
    let (ksl_len, ksl_hdr) = read_len(leaf_der, p + 1)?;
    if ksl_len != 1 {
        return None;
    }
    let km_sec_off = p + 1 + ksl_hdr;
    if km_sec_off >= leaf_der.len() {
        return None;
    }

    Some((att_sec_off, km_sec_off))
}

/// Locate the RootOfTrust (given the OID offset) and return the byte offsets of the
/// deviceLocked value and the verifiedBootState value. Returns None on any structural mismatch.
fn find_rot_targets(leaf_der: &[u8], oid_at: usize) -> Option<(usize, usize)> {
    // Locate [704] after the OID.
    let tag_at = oid_at + find_subslice(&leaf_der[oid_at..], &ROT_TAG)?;

    // [704] EXPLICIT -> SEQUENCE -> OCTET STRING(verifiedBootKey) -> BOOLEAN(deviceLocked)
    // -> ENUMERATED(verifiedBootState).
    let mut p = tag_at + ROT_TAG.len();

    let (_explicit_len, explicit_hdr) = read_len(leaf_der, p)?;
    p += explicit_hdr;

    if *leaf_der.get(p)? != 0x30 {
        return None;
    }
    p += 1;
    let (_seq_len, seq_hdr) = read_len(leaf_der, p)?;
    p += seq_hdr;

    if *leaf_der.get(p)? != 0x04 {
        return None;
    }
    p += 1;
    let (vbk_len, vbk_hdr) = read_len(leaf_der, p)?;
    p = (p + vbk_hdr).checked_add(vbk_len)?;

    // deviceLocked BOOLEAN: 0x01 0x01 <val>
    if *leaf_der.get(p)? != 0x01 {
        return None;
    }
    let (dl_len, dl_hdr) = read_len(leaf_der, p + 1)?;
    if dl_len != 1 {
        return None;
    }
    let device_locked_off = p + 1 + dl_hdr;
    if device_locked_off >= leaf_der.len() {
        return None;
    }
    p = device_locked_off + 1;

    // verifiedBootState ENUMERATED: 0x0A 0x01 <val>
    if *leaf_der.get(p)? != 0x0A {
        return None;
    }
    let (vbs_len, vbs_hdr) = read_len(leaf_der, p + 1)?;
    if vbs_len != 1 {
        return None;
    }
    let vbs_off = p + 1 + vbs_hdr;
    if vbs_off >= leaf_der.len() {
        return None;
    }

    Some((device_locked_off, vbs_off))
}

/// Rewrite the attestation extension in `leaf_der` to look like a TEE-backed, locked, Verified
/// device: attestationSecurityLevel/keymasterSecurityLevel -> TrustedEnvironment, and the
/// RootOfTrust deviceLocked -> TRUE / verifiedBootState -> Verified. Each part is best-effort
/// and independent; returns true iff at least one field was changed. NEVER panics; all targets
/// are validated before any write (the leaf signature is intentionally left unrecomputed).
pub fn rewrite_attestation(leaf_der: &mut [u8]) -> bool {
    if leaf_der.len() < 64 {
        return false;
    }
    let oid_at = match find_subslice(leaf_der, &ATTEST_OID_DER) {
        Some(i) => i,
        None => return false,
    };

    let mut changed = false;

    // attestation/keymaster security level -> TrustedEnvironment.
    if let Some((att_sec_off, km_sec_off)) = find_security_level_offsets(leaf_der, oid_at) {
        leaf_der[att_sec_off] = SECURITY_LEVEL_TEE;
        leaf_der[km_sec_off] = SECURITY_LEVEL_TEE;
        changed = true;
    }

    // RootOfTrust -> deviceLocked TRUE / verifiedBootState Verified.
    if let Some((device_locked_off, vbs_off)) = find_rot_targets(leaf_der, oid_at) {
        leaf_der[device_locked_off] = BOOLEAN_TRUE;
        leaf_der[vbs_off] = VERIFIED_BOOT_STATE_VERIFIED;
        changed = true;
    }

    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    // Build a synthetic blob: 40 bytes padding, the attestation OID, filler, then a RootOfTrust
    // under [704] with deviceLocked=FALSE (0x00) and verifiedBootState=Unverified (0x02),
    // followed by trailing padding. Exercises the full walker without a real cert.
    fn synthetic() -> (Vec<u8>, usize, usize) {
        let mut v = vec![0xAAu8; 40];
        v.extend_from_slice(&ATTEST_OID_DER);
        v.extend_from_slice(&[0xBB, 0xBB, 0xBB]); // filler between OID and the [704] tag
        v.extend_from_slice(&ROT_TAG); // BF 85 40
        v.push(0x0C); // [704] explicit length = 12
        v.push(0x30); // SEQUENCE
        v.push(0x0A); // seq len = 10
        v.extend_from_slice(&[0x04, 0x02, 0x11, 0x22]); // verifiedBootKey OCTET STRING (2 bytes)
        let dl_off = v.len() + 2; // value byte of deviceLocked
        v.extend_from_slice(&[0x01, 0x01, 0x00]); // deviceLocked BOOLEAN = FALSE
        let vbs_off = v.len() + 2; // value byte of verifiedBootState
        v.extend_from_slice(&[0x0A, 0x01, 0x02]); // verifiedBootState ENUMERATED = Unverified
        v.extend_from_slice(&[0xCCu8; 16]); // trailing padding -> len >= 64
        (v, dl_off, vbs_off)
    }

    #[test]
    fn patches_root_of_trust() {
        let (mut der, dl_off, vbs_off) = synthetic();
        let len_before = der.len();
        assert!(rewrite_attestation(&mut der));
        assert_eq!(der.len(), len_before, "must be same-length");
        assert_eq!(der[dl_off], 0xFF, "deviceLocked -> TRUE");
        assert_eq!(der[vbs_off], 0x00, "verifiedBootState -> Verified");
    }

    #[test]
    fn no_oid_is_noop() {
        let mut der = vec![0x12u8; 128];
        assert!(!rewrite_attestation(&mut der));
        assert!(der.iter().all(|&b| b == 0x12));
    }

    #[test]
    fn truncated_is_noop() {
        let (full, _, _) = synthetic();
        let mut der = full[..50].to_vec(); // cut off within RootOfTrust
        let copy = der.clone();
        let _ = rewrite_attestation(&mut der);
        assert_eq!(der, copy, "must not modify on truncation");
    }

    #[test]
    fn too_short_is_noop() {
        let mut der = vec![0u8; 10];
        assert!(!rewrite_attestation(&mut der));
    }
}
