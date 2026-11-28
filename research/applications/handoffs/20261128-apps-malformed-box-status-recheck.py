"""Coordinator's recheck of applications item A40 (the status codes and the assertion-hash check for a custom
assertion whose CBOR or JSON box does not parse, in the open Rust reader library at tag c2pa-v0.92.2), with a reading
of three files the handoff names as not read (error.rs, manifest.rs, jumbf/boxes.rs), which answers follow-up A44.

Usage: python3 -I <this file> DIR
DIR holds the coordinator's own downloads, made on 2026-11-28 with a generic User-Agent, each in a directory of its
own: DIR/<key>/file.txt for the keys below (the raw address of the pinned commit plus the path). The files are read as
data; nothing in them is executed. The handoff beside this script is read for its table of sizes and hashes. Every
check prints one line; the exit code is 0 only if all pass."""
import hashlib
import os
import re
import sys

D = sys.argv[1].rstrip('/') + '/'
COMMIT = 'd8d5e0ffb0adba8b163b8efdbd06993dbd8e0b6b'
PATHS = {'vstatus': 'sdk/src/validation_status.rs', 'vresults': 'sdk/src/validation_results.rs',
         'sverify': 'sdk/src/store/store_verify.rs', 'cverify': 'sdk/src/claim/claim_verify.rs',
         'ccore': 'sdk/src/claim/claim_core.rs', 'enc': 'sdk/src/jumbf/c2pa_encoding.rs', 'reader': 'sdk/src/reader.rs',
         'score': 'sdk/src/store/store_core.rs', 'sio': 'sdk/src/store/store_io.rs', 'assertion': 'sdk/src/assertion.rs',
         'settings': 'sdk/src/settings/mod.rs'}
EXTRA = {'error': ('sdk/src/error.rs', 12289, 'bd653b321ed67785d256adac07b1436e73f7b7b611cfc5486f661408611beec8'),
         'manifest': ('sdk/src/manifest.rs', 75828, 'c15ac6503bf8e1c9bbfef75cba1beac84bf20239d9fdab2fb225d7c15389e423'),
         'boxes': ('sdk/src/jumbf/boxes.rs', 113642, '20adc5232696678e8b6f26150c04d93f0adb07e0ae6a21a25058bdb7765c2fb1')}
HAND = open(os.path.dirname(os.path.abspath(__file__)) + '/20261128-apps-malformed-box-status.md', encoding='utf-8').read()
n = bad = 0


def ok(cond, what):
    global n, bad
    n += 1
    if not cond:
        bad += 1
    print(('ok   ' if cond else 'FAIL ') + what)


F = {}
same = True
for k, p in PATHS.items():
    raw = open(D + k + '/file.txt', 'rb').read()
    same = same and ('| `%s` | %d | %s |' % (p, len(raw), hashlib.sha256(raw).hexdigest())) in HAND
    F[k] = raw.decode('utf-8').split('\n')
ok(same and COMMIT in HAND, 'each of the eleven own copies has the byte length and SHA-256 the handoff lists for it, at the pinned commit')
same = True
for k, (p, size, h) in EXTRA.items():
    raw = open(D + k + '/file.txt', 'rb').read()
    same = same and len(raw) == size and hashlib.sha256(raw).hexdigest() == h
    PATHS[k] = p
    F[k] = raw.decode('utf-8').split('\n')
ok(same, 'the three further files (error.rs, manifest.rs, jumbf/boxes.rs) have the lengths and hashes written in this script')
ok('Not read: `boxes.rs`, `error.rs`, `manifest.rs` (this commit)' in ' '.join(HAND.split()), 'the handoff names those three files as not read')


def at(k, i, sub):
    line = F[k][i - 1] if 0 < i <= len(F[k]) else ''
    ok(sub in line, '%s:%d contains %r' % (PATHS[k][8:], i, sub) + ('' if sub in line else ' | found %r' % line.strip()[:110]))


print('-- 1. the strings and the mapping of an error to a code')
at('vstatus', 25, 'pub use crate::validation_results::validation_codes::*;')
at('vresults', 1208, 'pub const ASSERTION_REQUIRED_MISSING: &str = "assertion.required.missing";')
at('vresults', 1213, 'pub const ASSERTION_JSON_INVALID: &str = "assertion.json.invalid";')
at('vresults', 1218, 'pub const ASSERTION_CBOR_INVALID: &str = "assertion.cbor.invalid";')
at('vstatus', 168, 'pub(crate) fn code_from_error(error: &Error) -> &\'static str {')
at('vstatus', 172, 'Error::AssertionDecoding(_code) => ASSERTION_REQUIRED_MISSING, /* todo detect json/cbor errors */')
at('vstatus', 176, '_ => GENERAL_ERROR,')
at('reader', 932, 'let code = ValidationStatus::code_from_error(&e);')
at('reader', 934, '.validation_status(code)')

print('-- 2. at load: the box is tested, the code logged, the assertion built from the raw bytes and hashed')
at('score', 663, 'let assertion = Assertion::from_data_json(&raw_label, json_box.json())?;')
at('score', 666, 'if let Err(e) = serde_json::from_slice::<serde_json::Value>(json_box.json()) {')
at('score', 672, '.validation_status(ASSERTION_JSON_INVALID)')
at('score', 681, 'let hash = Claim::calc_assertion_box_hash(&label, &assertion, salt.clone(), &alg)?;')
at('score', 715, 'let assertion = Assertion::from_data_cbor(&raw_label, cbor_box.cbor());')
at('score', 718, 'if let Err(e) = c2pa_cbor::from_slice::<c2pa_cbor::Value>(cbor_box.cbor()) {')
at('score', 724, '.validation_status(ASSERTION_CBOR_INVALID)')
at('score', 733, 'let hash = Claim::calc_assertion_box_hash(&label, &assertion, salt.clone(), &alg)?;')
at('assertion', 429, 'AssertionData::Cbor(binary_data.to_vec()),')
at('assertion', 324, 'AssertionData::Json(x) => x.as_bytes(), // json encoded data')
at('assertion', 326, 'AssertionData::Cbor(x) => x,')

print('-- 3. the hash is of a rebuilt box; no decoding on the way')
at('ccore', 1145, 'c2pa_encoding::calc_assertion_box_hash(label, assertion, salt, alg)')
at('enc', 59, 'assertion_box.add_json(assertion.data().to_vec());')
at('enc', 75, 'assertion_box.add_cbor(assertion.data().to_vec());')
at('enc', 104, 'let assertion_box = build_assertion_box(label, assertion, salt)?;')
at('enc', 108, '.write_box_payload(&mut hash_bytes)?;')
at('enc', 109, 'Ok(hash_by_alg(alg, &hash_bytes, None))')

print('-- 4. at verification: the hash comparison, and no mention of the box codes')
at('sverify', 638, 'Claim::verify_claim(claim, &svi, true, &store.ctp, validation_log, context)?;')
at('cverify', 306, 'let result = Claim::verify_internal(claim, svi, verified, validation_log, context);')
at('cverify', 1873, 'for assertion in claim.assertions() {')
at('cverify', 1942, 'if !vec_compare(ca.hash(), &assertion.hash()) {')
at('cverify', 1948, '.validation_status(validation_status::ASSERTION_HASHEDURI_MISMATCH)')
at('cverify', 1962, '.validation_status(validation_status::ASSERTION_HASHEDURI_MATCH)')
for k in ('cverify', 'sverify'):
    t = '\n'.join(F[k])
    ok(not any(w in t for w in ('ASSERTION_CBOR_INVALID', 'ASSERTION_JSON_INVALID', 'as_json_object', 'AssertionDecoding')),
       '%s names none of ASSERTION_CBOR_INVALID, ASSERTION_JSON_INVALID, as_json_object, AssertionDecoding' % PATHS[k][8:])
at('sio', 1322, 'if context.settings().verify.verify_after_reading {')
at('sio', 1326, 'Store::verify_store(&store, Some(&mut asset_data), validation_log, context)')
at('settings', 762, 'verify_after_reading: true,')
at('settings', 763, 'verify_after_sign: true,')

print('-- 5. the state of the whole result')
at('vresults', 167, 'fn is_tolerated_manifest_failure_code(code: &str) -> bool {')
at('vresults', 168, 'code == validation_status::SIGNING_CREDENTIAL_UNTRUSTED')
at('vresults', 399, '&& (active_manifest.failure().is_empty()')
at('vresults', 403, '.all(|status| is_tolerated_manifest_failure_code(status.code())))')
at('vresults', 438, 'ValidationState::Invalid')
at('sverify', 687, 'if validation_results.validation_state() == ValidationState::Invalid {')
at('sverify', 688, 'return Err(Error::InvalidManifest(Box::new(validation_results)));')
at('sio', 575, 'self.verify_store_strict(asset_data.as_mut(), context)?;')

print('-- 6. added: the error type of the manifest conversion (the handoff: not determined)')
at('assertion', 333, 'pub(crate) fn as_json_object(&self) -> AssertionDecodeResult<Value> {')
at('assertion', 642, 'pub(crate) type AssertionDecodeResult<T> = std::result::Result<T, AssertionDecodeError>;')
for i in (634, 673, 681):
    at('manifest', i, 'let value = assertion.as_json_object()?;')
above = [j + 1 for j in range(672, -1, -1) if re.search(r'\bfn\s+[a-z_0-9]+', F['manifest'][j])][0]
ok(above == 443 and 'pub(crate) fn from_store(' in F['manifest'][442], 'manifest.rs 634, 673 and 681 are inside from_store, which opens at 443')
at('error', 54, 'AssertionDecoding(#[from] crate::assertion::AssertionDecodeError),')
ok([i + 1 for i, l in enumerate(F['error']) if 'AssertionDecodeError' in l] == [54],
   'error.rs names AssertionDecodeError on line 54 only, so the conversion behind those question marks is the derived one into AssertionDecoding')
ok(not any('Assertion' in l for l in F['error'] if l.startswith('impl')), 'no hand-written impl block of error.rs is about an assertion error')
print('     so the conversion failure is Error::AssertionDecoding, and code_from_error gives assertion.required.missing (not the general code)')

print('-- 7. added: the rebuilt content bytes are the stored bytes, whatever they hold (the handoff: derived, not shown)')
at('boxes', 607, 'json: Vec<u8>, // arbitrary bunch of bytes...')
at('boxes', 626, 'write_all!(writer, &self.json);')
at('boxes', 640, 'JUMBFJSONContentBox { json: json_in }')
at('boxes', 650, 'cbor: Vec<u8>, // arbitrary bunch of bytes...')
at('boxes', 669, 'write_all!(writer, &self.cbor);')
at('boxes', 683, 'JUMBFCBORContentBox { cbor: cbor_in }')
at('boxes', 1163, 'pub fn add_json(&mut self, json_in: Vec<u8>) {')
at('boxes', 1164, 'let assertion_content = JUMBFJSONContentBox::new(json_in);')
at('boxes', 1214, 'pub fn add_cbor(&mut self, cbor_in: Vec<u8>) {')
at('boxes', 1215, 'let assertion_content = JUMBFCBORContentBox::new(cbor_in);')
print('     the content box keeps the bytes it is given and writes them unchanged; nothing on this path parses them')

print('%d checks, %d failed' % (n, bad))
sys.exit(1 if bad else 0)
