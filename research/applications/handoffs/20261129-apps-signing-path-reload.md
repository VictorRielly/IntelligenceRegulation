# A45: does the signing path reload through the loader that logs the box-invalid codes

Applications researcher, 2026-11-29 (UTC). Triage material, not a work order.

## Question

In c2pa-rs tag `c2pa-v0.92.2` (commit `d8d5e0ffb0adba8b163b8efdbd06993dbd8e0b6b`): is a manifest signed with a malformed
CBOR or JSON custom box reloaded through `Store::from_jumbf_with_context` (the loader that logs `assertion.cbor.invalid`
and `assertion.json.invalid`) before `verify_after_sign` runs (A40 finding 6: "not determined"), and can the library's own
builder emit such a box?

## What was read, and how

Twelve page reads, no web search: the recursive tree listing (GitHub API; 778 entries, not truncated) and eleven files
fetched as text from raw.githubusercontent.com at the commit above (paths from the listing; every fetched length equals
the listing's size; the five files A40 also read have A40's SHA-256). Nothing built or run. Check script, 74
line-and-text checks, 0 failed: `20261129-apps-signing-path-reload.py`, output `20261129-apps-signing-path-reload.out.txt`
(sizes and hashes of all nine source files are at its end). Every statement below is COUNTED from the text.

## Findings

**1. The signing path verifies the in-memory store; it does not reload.**
- The builder's sign call ends in `store.save_to_stream(&format, source, dest, signer, &self.context)` (`builder.rs`
  3303), on a store made from the claim just built (3272, 3299).
- `Store::save_to_stream` (`store_io.rs` 478) builds the JUMBF (543 `let jumbf_bytes =
  self.to_jumbf_internal(signer.reserve_size())?;`), writes it, and then 566 `if
  context.settings().verify.verify_after_sign {` calls 575 `self.verify_store_strict(asset_data.as_mut(), context)?;`
  (async twin 577). `self` is the store object in memory.
- `Store::sign_manifest` (`store_core.rs` 1446) does the same: 1510 `to_jumbf_internal`, 1512-1513 `if
  context.settings().verify.verify_after_sign { self.verify_store_strict(None, context)?; }`.
- `verify_store_strict` takes `&mut self` (`store_verify.rs` 674-675), makes a fresh `StatusTracker::default()` (679),
  calls `Store::verify_store(self, ...)` (681), which takes the claim from `store.provenance_claim()` (588) and calls
  `Claim::verify_claim` (638); then errors if the state is `Invalid` (687). `store_verify.rs` has no `from_jumbf`,
  `Store::from_stream` or `from_manifest_data` (search, empty).
- All callers of `from_jumbf_with_context` in the five biggest files read, by search: `store_io.rs` 1315
  (`from_manifest_data_and_stream_with_embedded`, reached from `from_stream` 1222, 1242/1251), 1351 and 1400 (loading from
  init segment and fragments), and `store_core.rs` 1925 and 2064 (`load_ingredient_to_claim`, 1912). None in `builder.rs`,
  `claim_core.rs` or `store_verify.rs`. The signing and verify-after-sign functions above call none of them.
- So for a box written by this library, the load-time test (`store_core.rs` 666 `serde_json::from_slice`, 718
  `c2pa_cbor::from_slice`) never runs between building and `verify_after_sign`. What `verify_after_sign` sees is the
  assertion hash check of A40 finding 4, on the stored bytes, and not the box codes. (A40, not re-read: the setting defaults
  to `true`, `settings/mod.rs` 763.) A40 finding 6 is answered: the signing path does not call the loader.

**2. The library's own builder cannot emit such a box.**
- `to_claim` (`builder.rs` 1561) sends a definition assertion with an unknown label to `User` (JSON, 1758
  `&serde_json::to_string(&value)?`) or `UserCbor` (CBOR, 1765 `c2pa_cbor::to_vec(value)?`), where `value` is an already
  parsed value; the add methods store a parsed value too (`add_assertion_impl` 825, 839 `serde_json::to_value(data)?`,
  841 `from_json_b64(data)?`; public `add_assertion` 865, `add_assertion_json` 883).
- Both writers check their bytes. `User::to_assertion` (`user.rs` 45-47): "validate that the string is valid json, but
  don't modify it", `serde_json::from_str(&self.data)` with the error mapped to `Error::AssertionEncoding`.
  `UserCbor::to_assertion` (`user_cbor.rs` 45-47): "validate cbor", `c2pa_cbor::from_slice(&self.cbor_data)`, the same error.
  Its own test says invalid bytes must fail (94-100, `expect_err("Assertion encoding error expected")`).
- The claim calls `to_assertion()?` before it hashes anything (`claim_core.rs` 1283-1284 "make sure the assertion is
  valid", hash at 1312).
- The loader's tests (CBOR `from_slice::<c2pa_cbor::Value>`, JSON `serde_json::from_slice::<serde_json::Value>`) are the
  same calls on the same types as the writers' (`user_cbor.rs` 46; `user.rs` 46, with `from_str` on a string, which is
  always UTF-8). So what the writer accepts, the loader accepts.
- A caller of the published API cannot reach the raw-bytes constructors: `User` and `UserCbor` are `pub(crate)`
  (`assertions/mod.rs` 83, 86), as are the `assertion`, `claim` and `store` modules (`lib.rs` 287, 292, 316); the public
  entry is `Builder` (243).
- Conclusion: a file signed by the Rust library through `Builder` cannot carry an `assertion.cbor.invalid` or
  `assertion.json.invalid` box from its own custom-assertion route; a producer can get one only from another writer, or
  from a route not read here.

**3. Found on the way: where the stop-on-first-error log is used (A38's open point).** `load_ingredient_to_claim`
(`store_core.rs` 1912) builds `StatusTracker::with_error_behavior(ErrorBehavior::StopOnFirstError)` (1924) and loads the
incoming store with it (1925, again 2064). Its only mention in the nine files read is its definition, so its callers are
not found; it is not on the signing path read above. Under that log a failing box item would return an error from the load
(the log's `.failure(...)?` form, `store_core.rs` 673-678, 725-730), but that behaviour of the log itself was not re-read
here (A38 and A40 took it from `log_item.rs`).

## What a product would have to build

Nothing new for the library's own writer: the writer validates at add time, so a producer sees `AssertionEncoding` at
`add_assertion` / sign time and no file is signed. A product that accepts custom boxes from another SDK, or from a
user-supplied manifest, has no verify-after-sign protection for the box codes (finding 1) and needs the read-back check A40
proposed: reload the output file with the pinned reader and require that `validation_state()` is not `Invalid`.

## A test that would confirm or kill this

On the pinned tag, with `verify_after_sign` on: (a) `Builder::add_assertion("org.example.test", &value)` for a value that
serialises to ordinary CBOR, sign, read back: state `Valid`, no box code. (b) The unit test `assertion_user_cbor_invalid_to`
already exists in the tag (`user_cbor.rs` 94-100); running it confirms finding 2's writer check. (c) To test finding 1, hand
a store a custom box built outside `UserCbor` (not possible through the public API; needs the crate's test code) and sign
with `verify_after_sign` on: prediction, signing succeeds and a later read lists the box code. A signed file from a public
route carrying a box code kills finding 2; a signing error mentioning the box code kills finding 1.

## Not verified

Nothing run. Not read: `Reader::into_builder`, `Builder::from_archive` and the ingredient-adding routes (they load stores:
`builder.rs` 1547 and a test at 11768 call `Store::from_stream`; the first goes through the loader with a default log), so
a malformed box inside an archive or ingredient reaching a new signed manifest is not excluded; the callers of
`load_ingredient_to_claim` outside the nine files; `log_item.rs`; the settings default (taken from A40); `ingredient.rs`;
any other SDK's writer. Whether `serde_json` and `c2pa_cbor` accept the same inputs for every byte string follows from
using the same function on both sides (CBOR) and a UTF-8 string against a byte slice (JSON), not from a test.
