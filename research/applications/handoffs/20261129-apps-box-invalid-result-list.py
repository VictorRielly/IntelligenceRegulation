"""A43 line-and-text check. Usage: python3 -I this.py <download_dir>
Checks that each (file, line, substring) triple holds in the files fetched from
contentauth/c2pa-rs at 0a29852b0546596972c7105a7a510b12e050dc67 and from
contentauth/c2pa-js-legacy at c8c2912e2855c857277c0e1a6535a6db18e13c8e.
Files are named by the path with '/' replaced by '__'."""
import sys, os

D = sys.argv[1]

CHECKS = [
    # validation_status.rs
    ("sdk__src__validation_status.rs", 29, "pub use crate::validation_results::validation_codes::*;"),
    ("sdk__src__validation_status.rs", 40, "#[derive(Clone, Debug, Deserialize, Serialize, Eq)]"),
    ("sdk__src__validation_status.rs", 43, "code: String,"),
    ("sdk__src__validation_status.rs", 55, "#[serde(skip)]"),
    ("sdk__src__validation_status.rs", 57, "kind: LogKind,"),
    ("sdk__src__validation_status.rs", 161, "Error::AssertionDecoding(_code) => ASSERTION_REQUIRED_MISSING"),
    ("sdk__src__validation_status.rs", 170, "pub(crate) fn from_error(error: &Error) -> Self {"),
    ("sdk__src__validation_status.rs", 174, "Self::new_failure(code.to_string()).set_explanation(error.to_string())"),
    ("sdk__src__validation_status.rs", 178, "pub(crate) fn from_log_item(item: &LogItem) -> Option<Self> {"),
    ("sdk__src__validation_status.rs", 181, "let mut vi = Self::new(status.to_string())"),
    ("sdk__src__validation_status.rs", 182, ".set_url(item.label.to_string())"),
    ("sdk__src__validation_status.rs", 183, ".set_kind(item.kind.clone())"),
    ("sdk__src__validation_status.rs", 184, ".set_explanation(item.description.to_string());"),
    # validation_results.rs
    ("sdk__src__validation_results.rs", 640, 'ASSERTION_JSON_INVALID: &str = "assertion.json.invalid"'),
    ("sdk__src__validation_results.rs", 645, 'ASSERTION_CBOR_INVALID: &str = "assertion.cbor.invalid"'),
    ("sdk__src__validation_results.rs", 635, 'ASSERTION_REQUIRED_MISSING: &str = "assertion.required.missing"'),
    ("sdk__src__validation_results.rs", 103, "pub(crate) fn from_store(store: &Store, validation_log: &StatusTracker) -> Self {"),
    ("sdk__src__validation_results.rs", 106, "let mut statuses: Vec<ValidationStatus> = validation_log"),
    ("sdk__src__validation_results.rs", 109, ".filter_map(ValidationStatus::from_log_item)"),
    ("sdk__src__validation_results.rs", 113, "if let Some(claim) = store.provenance_claim() {"),
    ("sdk__src__validation_results.rs", 118, "uri.is_some_and(|uri| manifest_label_from_uri(uri) == active_manifest)"),
    ("sdk__src__validation_results.rs", 158, "if statuses.iter().any(|s| !is_active_manifest(s.url())) {"),
    ("sdk__src__validation_results.rs", 171, "statuses.retain(|s| {"),
    ("sdk__src__validation_results.rs", 172, "is_active_manifest(s.url()) || !ingredient_statuses.iter().any(|i| i == s)"),
    ("sdk__src__validation_results.rs", 175, "for status in statuses {"),
    ("sdk__src__validation_results.rs", 176, "results.add_status(status);"),
    ("sdk__src__validation_results.rs", 187, "return ValidationState::Invalid;"),
    ("sdk__src__validation_results.rs", 209, "pub(crate) fn validation_errors(&self) -> Option<Vec<ValidationStatus>> {"),
    ("sdk__src__validation_results.rs", 212, "status_vec.extend(active_manifest.failure().to_vec());"),
    ("sdk__src__validation_results.rs", 245, "pub fn add_status(&mut self, status: ValidationStatus) -> &mut Self {"),
    ("sdk__src__validation_results.rs", 247, "None => {"),
    ("sdk__src__validation_results.rs", 251, "scm.add_status(status);"),
    ("sdk__src__validation_results.rs", 56, "LogKind::Failure => self.failure.push(status),"),
    # manifest_store.rs
    ("sdk__src__manifest_store.rs", 38, "#[derive(Debug, Serialize, Deserialize)]"),
    ("sdk__src__manifest_store.rs", 44, "active_manifest: Option<String>,"),
    ("sdk__src__manifest_store.rs", 47, "manifests: HashMap<String, Manifest>,"),
    ("sdk__src__manifest_store.rs", 50, "validation_status: Option<Vec<ValidationStatus>>,"),
    ("sdk__src__manifest_store.rs", 54, "validation_results: Option<ValidationResults>,"),
    ("sdk__src__manifest_store.rs", 203, "let mut validation_results = ValidationResults::from_store(&store, validation_log);"),
    ("sdk__src__manifest_store.rs", 206, "manifest_store.active_manifest = store.provenance_label();"),
    ("sdk__src__manifest_store.rs", 213, "Manifest::from_store_async(store, manifest_label, options).await;"),
    ("sdk__src__manifest_store.rs", 224, "validation_results.add_status(ValidationStatus::from_error(&e));"),
    ("sdk__src__manifest_store.rs", 229, "manifest_store.validation_status = validation_results.validation_errors();"),
    ("sdk__src__manifest_store.rs", 230, "manifest_store.validation_results = Some(validation_results);"),
    ("sdk__src__manifest_store.rs", 166, "let mut validation_results = ValidationResults::from_store(&store, validation_log);"),
    ("sdk__src__manifest_store.rs", 187, "validation_results.add_status(ValidationStatus::from_error(&e));"),
    ("sdk__src__manifest_store.rs", 259, "let mut validation_log = StatusTracker::default();"),
    ("sdk__src__manifest_store.rs", 272, "Ok(Self::from_store_async(store, &validation_log).await)"),
    ("sdk__src__manifest_store.rs", 275, "Err(e) => Err(e),"),
    ("sdk__src__manifest_store.rs", 454, "let store = Store::from_jumbf(manifest_bytes, &mut validation_log)?;"),
    ("sdk__src__manifest_store.rs", 456, "Store::verify_store_async("),
    ("sdk__src__manifest_store.rs", 463, "Ok(Self::from_store_async(store, &validation_log).await)"),
    # store.rs
    ("sdk__src__store.rs", 763, "let (raw_label, instance) = Claim::assertion_label_from_link(label);"),
    ("sdk__src__store.rs", 805, ".validation_status(ASSERTION_JSON_INVALID)"),
    ("sdk__src__store.rs", 811, ")?;"),
    ("sdk__src__store.rs", 857, ".validation_status(ASSERTION_CBOR_INVALID)"),
    ("sdk__src__store.rs", 863, ")?;"),
    ("sdk__src__store.rs", 814, "let hash = Claim::calc_assertion_box_hash(label, &assertion, salt.clone(), &alg)?;"),
    ("sdk__src__store.rs", 1369, "let label = assertion_desc_box.label();"),
    ("sdk__src__store.rs", 1377, "Ok(assertion) => {"),
    ("sdk__src__store.rs", 1378, "claim.put_assertion_store(assertion);"),
    ("sdk__src__store.rs", 1391, "return Err(e);"),
    ("sdk__src__store.rs", 1928, "pub fn verify_store("),
    ("sdk__src__store.rs", 1945, "let svi = store.get_store_validation_info(claim, asset_data, validation_log)?;"),
    ("sdk__src__store.rs", 1953, "Claim::verify_claim_async(claim, asset_data, &svi, true, &store.ctp, validation_log)"),
    ("sdk__src__store.rs", 1956, "Store::ingredient_checks_async(store, claim, &svi, asset_data, validation_log).await?;"),
    ("sdk__src__store.rs", 4355, "let store = Store::get_store_from_memory(asset_type, data, validation_log)?;"),
    ("sdk__src__store.rs", 4360, "Store::verify_store_async("),
    ("sdk__src__store.rs", 4365, ".await?;"),
    ("sdk__src__store.rs", 4368, "Ok(store)"),
    ("sdk__src__store.rs", 1505, ".push_ingredient_uri(jumbf::labels::to_assertion_uri(claim.label(), &i.label()));"),
    # status_tracker
    ("sdk__src__status_tracker__mod.rs", 84, "pub fn add_error<E>(&mut self, mut log_item: LogItem, err: E) -> Result<E, E> {"),
    ("sdk__src__status_tracker__mod.rs", 85, "if let Some(ingredient_uri) = self.ingredient_uris.last() {"),
    ("sdk__src__status_tracker__mod.rs", 94, "self.logged_items.push(log_item);"),
    ("sdk__src__status_tracker__mod.rs", 98, "ErrorBehavior::ContinueWhenPossible => Ok(err),"),
    ("sdk__src__status_tracker__mod.rs", 192, "Self::ContinueWhenPossible"),
    ("sdk__src__status_tracker__log_item.rs", 236, "self.kind = LogKind::Failure;"),
    ("sdk__src__status_tracker__log_item.rs", 238, "tracker.add_error(self, err)"),
    # jumbf labels
    ("sdk__src__jumbf__labels.rs", 28, 'pub const MANIFEST_STORE: &str = "c2pa";'),
    ("sdk__src__jumbf__labels.rs", 152, "pub(crate) fn manifest_label_from_uri(uri: &str) -> Option<String> {"),
    ("sdk__src__jumbf__labels.rs", 155, "if parts.len() > 2 && parts[1] == MANIFEST_STORE {"),
    ("sdk__src__jumbf__labels.rs", 108, "let uri_parts: Vec<&str> = uri.split('=').collect();"),
    # claim.rs
    ("sdk__src__claim.rs", 1239, "let d = assertion.decode_data();"),
    ("sdk__src__claim.rs", 1250, "json_data.super_box().write_box_payload(&mut hash_bytes)?;"),
    ("sdk__src__claim.rs", 1267, "cbor_data.super_box().write_box_payload(&mut hash_bytes)?;"),
    ("sdk__src__claim.rs", 1817, "pub(crate) async fn verify_claim_async("),
    ("sdk__src__claim.rs", 1876, "let result = Claim::verify_internal(claim, asset_data, svi, verified, validation_log);"),
    ("sdk__src__claim.rs", 3228, "if !vec_compare(ca.hash(), &assertion.hash()) {"),
    ("sdk__src__claim.rs", 3248, ".validation_status(validation_status::ASSERTION_HASHEDURI_MATCH)"),
    ("sdk__src__claim.rs", 3298, "if claim.version() >= 2 {"),
    ("sdk__src__claim.rs", 3300, "Claim::verify_metadata(claim, validation_log)?;"),
    ("sdk__src__claim.rs", 3309, "let metadata_assertion = Metadata::from_assertion(metadata_assertion.assertion())?;"),
    ("sdk__src__claim.rs", 3332, ".filter(|x| METADATA_LABEL_REGEX.is_match(&x.label_raw()))"),
    ("sdk__src__assertions__labels.rs", 222, "Must have a label that ends in '.metadata'"),
    ("sdk__src__assertions__labels.rs", 227, r'\.metadata$'),
    # legacy toolkit
    ("packages__toolkit__src__lib.rs", 82, "#[derive(Serialize)]"),
    ("packages__toolkit__src__lib.rs", 84, "manifest_store: c2pa::ManifestStore,"),
    ("packages__toolkit__src__lib.rs", 156, "let report = AssetReport {"),
    ("packages__toolkit__src__lib.rs", 157, "manifest_store,"),
    ("packages__toolkit__src__lib.rs", 163, ".serialize(&serializer)"),
    ("packages__toolkit__src__lib.rs", 66, 'js_err.set_name(&format!("{:?}", err));'),
]

bad = 0
cache = {}
for fn, line, sub in CHECKS:
    if fn not in cache:
        cache[fn] = open(os.path.join(D, fn), encoding="utf-8").read().split("\n")
    lines = cache[fn]
    ok = line <= len(lines) and sub in lines[line - 1]
    if not ok:
        bad += 1
    print(("PASS" if ok else "FAIL"), fn, line, sub[:70])
print(f"{len(CHECKS) - bad} pass, {bad} fail")
