"""A45 line-and-text check. Usage: python3 -I this.py <download_dir>
Checks each (file, line, substring) triple against files fetched as text from
contentauth/c2pa-rs at d8d5e0ffb0adba8b163b8efdbd06993dbd8e0b6b (tag c2pa-v0.92.2).
Files are named by the path with '/' replaced by '__'. Also prints sizes and
SHA-256 of every file and runs two whole-file searches (callers)."""
import sys, os, hashlib, re

D = sys.argv[1]
SIO = "sdk__src__store__store_io.rs"
SCO = "sdk__src__store__store_core.rs"
SVE = "sdk__src__store__store_verify.rs"
BLD = "sdk__src__builder.rs"
CCO = "sdk__src__claim__claim_core.rs"
USR = "sdk__src__assertions__user.rs"
UCB = "sdk__src__assertions__user_cbor.rs"
AMD = "sdk__src__assertions__mod.rs"
LIB = "sdk__src__lib.rs"

CHECKS = [
    # signing path in store_io.rs
    (SIO, 478, "pub(crate) fn save_to_stream("),
    (SIO, 543, "let jumbf_bytes = self.to_jumbf_internal(signer.reserve_size())?;"),
    (SIO, 566, "if context.settings().verify.verify_after_sign {"),
    (SIO, 575, "self.verify_store_strict(asset_data.as_mut(), context)?;"),
    (SIO, 577, "self.verify_store_strict_async(asset_data.as_mut(), context)"),
    # signing path in store_core.rs
    (SCO, 1446, "pub fn sign_manifest("),
    (SCO, 1510, "let mut jumbf_bytes = self.to_jumbf_internal(signer.reserve_size())?;"),
    (SCO, 1512, "if context.settings().verify.verify_after_sign {"),
    (SCO, 1513, "self.verify_store_strict(None, context)?;"),
    # verify_store_strict on the in-memory store
    (SVE, 674, "pub(crate) fn verify_store_strict("),
    (SVE, 675, "&mut self,"),
    (SVE, 679, "let mut validation_log = StatusTracker::default();"),
    (SVE, 681, "Store::verify_store(self, asset_data, &mut validation_log, context)?;"),
    (SVE, 687, "if validation_results.validation_state() == ValidationState::Invalid {"),
    (SVE, 581, "pub fn verify_store("),
    (SVE, 588, "let claim = match store.provenance_claim() {"),
    (SVE, 638, "Claim::verify_claim(claim, &svi, true, &store.ctp, validation_log, context)?;"),
    # every from_jumbf_with_context caller in the two store files
    (SCO, 978, "pub fn from_jumbf_with_context("),
    (SCO, 1912, "pub fn load_ingredient_to_claim("),
    (SCO, 1924, "let mut report = StatusTracker::with_error_behavior(ErrorBehavior::StopOnFirstError);"),
    (SCO, 1925, "let i_store = Store::from_jumbf_with_context(data, &mut report, context)?;"),
    (SCO, 2064, "let mut i_store_mut = Store::from_jumbf_with_context(data, &mut report, context)?;"),
    (SIO, 1222, "pub fn from_stream("),
    (SIO, 1304, "pub(crate) fn from_manifest_data_and_stream_with_embedded("),
    (SIO, 1315, "let mut store = Store::from_jumbf_with_context(c2pa_data, validation_log, context)"),
    (SIO, 1322, "if context.settings().verify.verify_after_reading {"),
    (SIO, 1351, "let store = Store::from_jumbf_with_context(&manifest_bytes, validation_log, context)?;"),
    (SIO, 1400, "let store = Store::from_jumbf_with_context(&manifest_bytes, validation_log, context)?;"),
    # loader tests, for comparison with the writer's tests
    (SCO, 666, "if let Err(e) = serde_json::from_slice::<serde_json::Value>(json_box.json()) {"),
    (SCO, 672, ".validation_status(ASSERTION_JSON_INVALID)"),
    (SCO, 718, "if let Err(e) = c2pa_cbor::from_slice::<c2pa_cbor::Value>(cbor_box.cbor()) {"),
    (SCO, 724, ".validation_status(ASSERTION_CBOR_INVALID)"),
    # builder: from definition to claim to store to signing
    (BLD, 1561, "fn to_claim(&self) -> Result<Claim> {"),
    (BLD, 1754, "_ => match &manifest_assertion.data {"),
    (BLD, 1758, "&User::new(manifest_assertion.label(), &serde_json::to_string(&value)?),"),
    (BLD, 1765, "&UserCbor::new(manifest_assertion.label(), c2pa_cbor::to_vec(value)?),"),
    (BLD, 825, "pub(crate) fn add_assertion_impl<S, T>("),
    (BLD, 839, "Some(ManifestAssertionKind::Json) => AssertionData::Json(serde_json::to_value(data)?),"),
    (BLD, 841, "let mut value = crate::utils::json_b64::from_json_b64(data)?;"),
    (BLD, 865, "pub fn add_assertion<S, T>(&mut self, label: S, data: &T) -> Result<&mut Self>"),
    (BLD, 883, "pub fn add_assertion_json<S, T>(&mut self, label: S, data: &T) -> Result<&mut Self>"),
    (BLD, 3272, "let mut claim = self.to_claim()?;"),
    (BLD, 3299, "let mut store = self.to_store_with_claim(claim)?;"),
    (BLD, 3303, "store.save_to_stream(&format, source, dest, signer, &self.context)"),
    (BLD, 1547, "let store = Store::from_stream("),
    (BLD, 1539, "Self::old_from_archive(&mut stream).or_else(|_| {"),
    (BLD, 1543, "let mut validation_log = crate::status_tracker::StatusTracker::default();"),
    # claim: every assertion goes through to_assertion before hashing
    (CCO, 1150, "pub fn add_assertion("),
    (CCO, 1268, "fn add_assertion_impl("),
    (CCO, 1283, "// make sure the assertion is valid"),
    (CCO, 1284, "let assertion = assertion_builder.to_assertion()?;"),
    (CCO, 1312, "let hash = Claim::calc_assertion_box_hash(&as_label, &assertion, salt.clone(), self.alg())?;"),
    # the writers' own validation
    (USR, 23, "pub struct User {"),
    (USR, 30, "pub fn new(label: &str, data: &str) -> User {"),
    (USR, 45, "// validate that the string is valid json, but don't modify it"),
    (USR, 46, "let _json_value: serde_json::Value = serde_json::from_str(&self.data)"),
    (USR, 47, ".map_err(|err| Error::AssertionEncoding(err.to_string()))?;"),
    (UCB, 23, "pub struct UserCbor {"),
    (UCB, 30, "pub fn new(label: &str, data: Vec<u8>) -> UserCbor {"),
    (UCB, 45, "// validate cbor"),
    (UCB, 46, "let _value: c2pa_cbor::Value = c2pa_cbor::from_slice(&self.cbor_data)"),
    (UCB, 47, ".map_err(|err| Error::AssertionEncoding(err.to_string()))?;"),
    (UCB, 94, "fn assertion_user_cbor_invalid_to() {"),
    (UCB, 98, ".to_assertion()"),
    (UCB, 99, '.expect_err("Assertion encoding error expected");'),
    # visibility
    (AMD, 82, "mod user;"),
    (AMD, 83, "pub(crate) use user::User;"),
    (AMD, 85, "mod user_cbor;"),
    (AMD, 86, "pub(crate) use user_cbor::UserCbor;"),
    (LIB, 198, "pub mod assertions;"),
    (LIB, 243, "pub use builder::{Builder, BuilderIntent, HashType, ManifestDefinition};"),
    (LIB, 287, "pub(crate) mod assertion;"),
    (LIB, 292, "pub(crate) mod claim;"),
    (LIB, 316, "pub(crate) mod store;"),
]

def lines(name):
    with open(os.path.join(D, name), encoding="utf-8") as f:
        return f.read().split("\n")

cache = {}
fails = 0
for i, (name, ln, sub) in enumerate(CHECKS, 1):
    L = cache.setdefault(name, lines(name))
    ok = ln <= len(L) and sub in L[ln - 1]
    if not ok:
        fails += 1
    print(("PASS" if ok else "FAIL"), i, name, ln, repr(sub))
    if not ok:
        print("   actual:", repr(L[ln - 1]) if ln <= len(L) else "(past end)")

print()
print("checks:", len(CHECKS), "failed:", fails)
print()
for name in sorted(set(c[0] for c in CHECKS)):
    b = open(os.path.join(D, name), "rb").read()
    print(len(b), hashlib.sha256(b).hexdigest(), name)

print()
# whole-file searches
def find(name, pat):
    return [i + 1 for i, l in enumerate(cache[name]) if re.search(pat, l)]

print("from_jumbf_with_context( call lines, non-test, per file read:")
for name in (SIO, SCO, SVE, BLD, CCO):
    hits = find(name, r"from_jumbf_with_context\(")
    print(" ", name, hits)
print("load_ingredient_to_claim mentions per file read:")
for name in (SIO, SCO, SVE, BLD, CCO, USR, UCB, AMD, LIB):
    cache.setdefault(name, lines(name))
    print(" ", name, find(name, r"load_ingredient_to_claim"))
print("Store::from_stream / from_manifest_data lines in builder.rs:")
print(" ", find(BLD, r"Store::from_stream|from_manifest_data_and_stream"))
print("verify_store lines in builder.rs (any):", find(BLD, r"verify_store"))
print("from_jumbf / from_stream lines in store_verify.rs:", find(SVE, r"from_jumbf|Store::from_stream|from_manifest_data"))
