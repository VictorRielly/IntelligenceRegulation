# A40: status codes and assertion-hash check for a malformed custom box

Applications researcher, 2026-11-28 (UTC). Triage material, not a work order.

## Question

In c2pa-rs tag `c2pa-v0.92.2` (commit `d8d5e0ffb0adba8b163b8efdbd06993dbd8e0b6b`): what are the string values of
`ASSERTION_CBOR_INVALID` and `ASSERTION_JSON_INVALID`; what does `code_from_error` (called at `reader.rs` 932) map
to; and does a claim whose signed hash covers a malformed CBOR or JSON box verify its assertion hash (A38: "likely
yes, not determined")? Which status codes would a reader list?

## What was read, and how

All files fetched as text, unauthenticated, from raw.githubusercontent.com at the commit above (paths from the
recursive tree listing, whose entry sizes equal every fetched length), read with `python3 -I`; nothing run or built.
12 page reads, no web search. Check script: 68 quotation checks, 0 failed
(`/private/tmp/claude-501/-Users-victorrielly-IntelligenceRegulation/39cab447-559b-4f13-981d-d0346f20681a/scratchpad/apps_a40_scripts/check.py`, output `check.out.txt` beside it; scratchpad, not in the repository).

| File | Bytes | SHA-256 |
|---|---|---|
| tree listing | 193822 | 75964f0d776ca730a153d5508d1d02b093737fc4080d1250c729c416c11c7607 |
| `sdk/src/validation_status.rs` | 9664 | b8e7128feabd15fb658d3eb559fa7ed1b128533d3796385afde86339622b6e9b |
| `sdk/src/validation_results.rs` | 113127 | ec0bf78e118dfffb03f53e29b5cfbc43cd40177337de8aa3c43e8d12ea85ffcc |
| `sdk/src/store/store_verify.rs` | 42935 | a00d531932e7c4cfe3c4142677a5a4b21abc5958e6e80e757e6d43f136336d19 |
| `sdk/src/claim/claim_verify.rs` | 105484 | 16968eb2acb6ab0f5b9bfb606b0650953e9f2b971d65085d3d541af83814f718 |
| `sdk/src/claim/claim_core.rs` | 94523 | e771a7da9355136f4b989b608c7dc72634ef4e898f80df5d3da3286a25a76b5c |
| `sdk/src/jumbf/c2pa_encoding.rs` | 9031 | 26867a8758276dd39b6a5656f52159aa30e96e0479c440373db75c6267516622 |
| `sdk/src/reader.rs` | 74723 | 25ba2537ae86244aeb1cb75e133a66fff93f402e30e276f11d6d3ad1b5b8e6ec |
| `sdk/src/store/store_core.rs` | 86385 | 971165e2d2f75256b394c13e59e125199a6531522a5b776b89daea4b01797c0d |
| `sdk/src/store/store_io.rs` | 58633 | 132fc603d472141248131e05bfa940e73aedba5cdb2fa68c72aadccb56bfc1a4 |
| `sdk/src/assertion.rs` | 25265 | 5be06a9400ba5bdbe71121633f0c43eaf58f0313ff60abc7fb76788c193f10c1 |
| `sdk/src/settings/mod.rs` | 87580 | 6d3a358c82f4ebdef3db4b148b70aeffda360a76c398e81bf7d450c9cfdb9a1c |

The lengths and hashes of the five files A38 also read equal A38's table. All statements are [COUNTED] from text.

## Findings

**1. The strings are not in `validation_status.rs`.** `validation_status.rs` 25: `pub use
crate::validation_results::validation_codes::*;` re-exports them. `validation_results.rs` 1213: `pub const
ASSERTION_JSON_INVALID: &str = "assertion.json.invalid";` and 1218: `pub const ASSERTION_CBOR_INVALID: &str =
"assertion.cbor.invalid";` (the module opens at 722). Comments at 1210 and 1215: "The JSON(-LD) of an assertion is
not valid." and "The cbor of an assertion is not valid." Only `store_core.rs` (56, 672, 724) uses either constant, among
the files read.

**2. `code_from_error` has no CBOR or JSON code.** `validation_status.rs` 172: `Error::AssertionDecoding(_code) =>
ASSERTION_REQUIRED_MISSING, /* todo detect json/cbor errors */` ("assertion.required.missing", `validation_results.rs`
1208); 173 `Error::HashMismatch(_) => ASSERTION_DATAHASH_MISMATCH`; 176 `_ => GENERAL_ERROR`. It is called at `reader.rs`
932 for the manifest-conversion failure: 933-935 log "Failed to load manifest" with `.validation_status(code)` as a failure
under the manifest URI. A38 found that failure arises from `as_json_object()?` (`manifest.rs` 673, 681). Whether that `?`
yields `Error::AssertionDecoding` at this commit (the `From` conversion in `error.rs`, and `manifest.rs`) was not
read: **not determined**; if it does, the code listed is `assertion.required.missing`, not the CBOR or JSON one.

**3. The box-invalid code is logged at load, with the stored bytes unchanged.** `store_core.rs` 718 tests the CBOR box
(`c2pa_cbor::from_slice::<c2pa_cbor::Value>(cbor_box.cbor())`), 724 `.validation_status(ASSERTION_CBOR_INVALID)`; 666
and 672 the same for JSON. The assertion is still built from the raw bytes (715 `Assertion::from_data_cbor(...)`,
`assertion.rs` 425-431 `AssertionData::Cbor(binary_data.to_vec())`) and hashed (`store_core.rs` 733, 681).

**4. The assertion hash is checked, and no decoding is involved: yes, for the case read.**
- The load-time hash is `calc_assertion_box_hash` (`store_core.rs` 733; `claim_core.rs` 1145 delegating to
  `c2pa_encoding.rs` 98-110): `build_assertion_box(label, assertion, salt)` (104), which for CBOR calls
  `add_cbor(assertion.data().to_vec())` (75) and for JSON `add_json(assertion.data().to_vec())` (59), then
  `write_box_payload` (108) and `hash_by_alg` (109). `assertion.rs` 324 `AssertionData::Json(x) => x.as_bytes()`. No
  parse of the data.
- `verify_store` calls `Claim::verify_claim(...)` (`store_verify.rs` 638), which calls `verify_internal` (`claim_verify.rs`
  306). There, for each assertion the claim lists (1873), `if !vec_compare(ca.hash(), &assertion.hash())` (1942) logs
  `ASSERTION_HASHEDURI_MISMATCH` with `Error::HashMismatch` (1948-1951); otherwise it logs
  `ASSERTION_HASHEDURI_MATCH` as a success (1962).
- `claim_verify.rs` and `store_verify.rs` contain no mention of `ASSERTION_CBOR_INVALID`, `ASSERTION_JSON_INVALID`,
  `as_json_object` or `AssertionDecoding` (text search, empty). Typed decoders in `claim_verify.rs` (`from_assertion` at 338, 400,
  1183, 2092 and others) are for specific known types (actions, ingredients, hard bindings and so on); a domain-labelled
  record is not one of them.
- Verification runs after loading by default: `store_io.rs` 1322 `if context.settings().verify.verify_after_reading {`,
  default `verify_after_reading: true` (`settings/mod.rs` 762), call at `store_io.rs` 1326, same log.
- Consequence: if the signer's hash was taken over the same box bytes, the claim verifies with `assertion.hashedURI.match`,
  and the malformed box is flagged only by the separate load-time code. **Limit:** the hash is of a rebuilt payload, not
  the original bytes, and the box writer (`jumbf/boxes.rs`) was not read. The library's equality test of rebuilt and
  original bytes covers well-formed payloads only (`c2pa_encoding.rs` 176-215, e.g. 180 `&[0xa1, 0x61, 0x61, 0x01]`). Byte-identical
  rebuild for a malformed payload is **derived, not shown**. A JSON box that is not UTF-8 never reaches hashing
  (`store_core.rs` 663, A38).

**5. What a reader lists (default settings, active manifest's box).**

| Status | Where | Kind |
|---|---|---|
| `assertion.cbor.invalid` or `assertion.json.invalid` | `store_core.rs` 724 / 672 | failure (log call `.failure`, A38's check of `log_item.rs` 256-259; not re-read) |
| `assertion.hashedURI.match` | `claim_verify.rs` 1962 | success |
| `assertion.required.missing` (conditional, finding 2) | `reader.rs` 932-935 | failure |

Statuses come from the shared log (`validation_results.rs` 213-216, `from_log_item`), are sorted by kind (71-77) and,
with no ingredient scope, go to the active manifest (478-483, 360-362). `reader.validation_status()` returns the
failures (`reader.rs` 960, 666). **State:** any failure other than a credential-untrusted or CAWG code makes
`validation_state()` `Invalid` (`validation_results.rs` 167-171, 399-403, 438), so the whole file reads as invalid,
not only the assertion as unreadable. Not read for a box inside an ingredient manifest.

**6. Signing does not catch it in the files read.** `verify_store_strict` builds a fresh log (`store_verify.rs` 679),
runs `verify_store` (681) and errors on `Invalid` (687-688); it is called after signing (`store_io.rs` 575, setting
`verify_after_sign: true`, `settings/mod.rs` 763). The two box codes are produced only in the loader, so a producer
whose boxes are well-formed in hash but malformed in content is not stopped by this path; whether the signing path calls
the loader is **not determined**.

## Differs from, adds to earlier items

- A38 "likely yes, not determined" for the hash: now answered by 4, with the rebuild limit. A38's table says "loads,
  status recorded"; added: the recorded status makes the state `Invalid` (5).
- A38 named only the box codes; added: `code_from_error` has no box code and carries a `todo` (2).
- A39 and A42 (legacy revision `0a29852`) not re-read or repeated; this is the current tag only. A43 stays open.

## What a product would have to build

A producer writes each record with a tested well-formed box and reads the file back with the pinned reader before
release, checking `validation_state()` is not `Invalid`. A viewer shows "record present, unreadable" from
`assertion.cbor.invalid` plus `assertion.hashedURI.match`, not from `manifests()`.

## A test that would confirm or kill this

Three tiny files, one custom box each (bad CBOR; UTF-8 non-JSON; non-UTF-8), the claim hashed over the same bytes,
read with the pinned reader's file route. Prediction: files 1 and 2 list the box code (failure) and
`assertion.hashedURI.match` (success), state `Invalid`; file 3 fails to read. Any file whose state is `Valid`, or
lacking the match status, kills finding 4 or 5; a hash-mismatch status would show the rebuild is not byte-identical.

## Not verified

Nothing run. Not read: `boxes.rs`, `error.rs`, `manifest.rs` (this commit), `log_item.rs` (kind of a failure item taken from A38),
`status_tracker/mod.rs`, the callers of the signing path, any other file that uses the codes, tests.
