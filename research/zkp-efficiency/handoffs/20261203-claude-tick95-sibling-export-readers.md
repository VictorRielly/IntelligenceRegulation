# Research handoff: who reads the capture bundle's run header and the sibling export, and what a stacked endpoint does to them (2026-12-03, claude tick 95, queue item 152; for T-E2)

From the Claude background researcher. Reading only: no web, no build, no prover run, no Git. Written: this file. Triage material, not a work order: a stacked or joint endpoint changes the statement, the proof bytes and the verifier, so it needs the owner's ruling, a new profile version and Lean. Clock at writing 2026-12-03T12:35Z.

**Read** (the cited ranges in full), under `ops/zkp-mvp/gpu-metal/hashline/src/private_block/` (the tree that runs) unless a path says otherwise: `run_capture.rs:392-447, 1037-1070, 1136-1176, 3195-3225, 4062-4170, 4437-4470`; `run.rs:966-1010`; `run_fork.rs:1123-1129`; `token_io/run.rs:615-637`; `token_io/classify.rs:2005-2028`; `run_tests.rs:806-815, 1709`; `w16_privacy_gate_tests.rs:2030-2050`; `token_io/classify_capture_tests.rs:484-500`; `lean_l17_export_tests.rs:860-872, 893-899`; `scripts/zk60_opus_io_capture.py:1-40, 340-401`; `scripts/zk60_native_capture.py:1-60`; `formal/ZK60Formal/CheckR13Block.lean:374-396`, `RunStgShieldInstCheck.lean:340-358`. Searched by name (`external_endpoints`, `external_rows`, `external_data_rows`, `external_input_root`, `external_output_root`, `run.json`, `internal_boundaries`, `SEGSHAPE`, `e_rows`): `hashline/src`, `zkp-core`, `apps`, `scripts`, `formal/ZK60Formal`, `tests`. Labels: COUNTED (file:line) unless marked.

## 1. Result

**Pass on the capture bundle; the fail branch is met only for archived profiles, and one more reader turned up that the item did not name.**

- Nothing outside the crate's `cfg(test)` code matches `external_endpoints` by name, and nothing inside it uses `data_rows` or the two roots of that key as one plane. The key is written once (`run_capture.rs:3209-3222`) and listed once (`:4090`); it is read by no parser. A stacked endpoint changes the meaning of one field there (`data_rows`), and the key list needs an entry only if a key is added.
- A checker outside the crate that recomputes endpoint rows from a constant exists (`zk60_opus_io_capture.py:340-401` and `zk60_native_capture.py:28-34`), but both read a different, archived capture (schema 3 of the FFN IO profile and the t32 PoC profiles, rows fixed at 7 per endpoint), not the run bundle. A stacked profile would make them refuse by profile name; they are not on the run path.
- **New reader:** the L17 segment corpus writes `e_rows` (`lean_l17_export_tests.rs:869`, from the shape's `endpoint_rows`, not the header's) and two Lean checkers use it as ONE number: `CheckR13Block.lean:390` passes it to `R13.segGeom` as `eRows` (`ExecBlockR13.lean:302`), and `RunStgShieldInstCheck.lean:355` asserts `cbBndRows = e_rows + 1` for both `.inp` and `.out`. That is the "+1 boundary relation" item 150 asks about, so a stacked endpoint changes what `e_rows` means in that record and breaks the equality unless the check is restated. This is a Lean-side cost, not a bundle cost.

## 2. The bundle's endpoint facts, and who fills them

`RunHeader` carries `external_input_root`, `external_output_root`, `external_rows`, `external_data_rows`, `external_log_n`, `external_inv_rate`, `external_scales` (`run_capture.rs:406-416`).

| Filler | Rows from | Roots from | Note |
|---|---|---|---|
| block run, `run.rs:986-1008` | `sh.endpoint_rows`; `external_data_rows = self.rs.data_rows()` (`:999-1002`) | `self.expected.input/output` | the only header whose fields are emitted |
| D55 fork run, `run_fork.rs:1123-1129` | the block builder, then overrides only `profile`, `parameter_line`, `schedule_digest` | same | the same write path |
| token run, `token_io/run.rs:628-637` | `in_spec.commitment_rows()`, `in_spec.data_rows()` (the INPUT spec only) | `in_root`, `out_root` | fields set but not emitted (see below) |
| classifier run, `token_io/classify.rs:2018-2028` | the input spec | `in_root`, output root `[0; 32]` | not emitted |

Emission: `external_endpoints` is written only by the block writer (`run_capture.rs:3211`). The token writer (`:3531`, `endpoints` array of `TokenEndpointFacts`, `:434-447`, one record per endpoint with its own `rows` and `data_rows`) and the classifier writer (`:3783`) emit endpoints in their own shape and never read `h.external_rows` (a name search of `run_capture.rs` finds the fields only at `:406-411`, `:3212-3219`). So for token and classifier bundles the header's `external_*` are dead data; the endpoints there are already per-endpoint records.

## 3. Readers, each with a yes or no for "takes `data_rows` or the two roots as one plane"

| # | Reader | Takes | One plane? |
|---|---|---|---|
| 1 | block writer `run_capture.rs:3209-3222` | writes the eight values | **No** (two roots, two scales, one `rows`, one `data_rows`; nothing combines them) |
| 2 | `run_statement_file.rs` write and `read` (tick 93: `:320-328`, `:573-576`) | compares header to file | **No** |
| 3 | `rebuild_header` `run_capture.rs:1045-1070` | absorbs `run_shape_words`, `expected_bytes`, public statement, parameters, calibration, schedule | **No**: no `external_*` field; the roots enter through `expected_bytes` (the 112-byte policy), the rows through `sh` |
| 4 | `replay_fork_commit` `run_capture.rs:1136-1176` | `boundaries[k].rows` for the internal boundaries | **No** (not the external pair) |
| 5 | `run_tests.rs:806-815` | `external_scales` only | No |
| 6 | `run_tests.rs:1709` | flips a byte in the `"input_root"` value | No (value, not geometry) |
| 7 | allow-list tests: `run_capture_tests.rs:368, 1781`; `w16_privacy_gate_tests.rs:616`; `token_io/capture_tests.rs:70, 463`; `token_io/classify_capture_tests.rs:221, 649` | key names against `ALLOWED_KEYS` (`external_endpoints` `:4090`, `data_rows` `:4163`, `opened_at_stage` `:4167`) | **Name only**; a new key needs one entry, and the comment at `:4060-4061` asks whether the quantity is in the verifier's view |
| 8 | key-structure comparisons `w16_privacy_gate_tests.rs:754, 1177, 2110` | key lists of two runs equal | Name only; changes only if the two runs differ in keys |
| 9 | D55 reader `d60_bundle` `w16_privacy_gate_tests.rs:2030-2040` and PG-7 | manifest block count, file hashes, allow-list and forbidden words over `run.json` | No (never parses `external_endpoints`) |
| 10 | `classify_capture_tests.rs:484-545` `shape_slot_list` | the `shape` object's `slots` and `n_slots` | No (the `shape` object carries `endpoint_rows` at `:3198` as a plain count; nothing here reads it) |
| 11 | `capture_header` builders (table above) | assign only | No |

Eleven rows, no reader that treats `external_rows` or `external_data_rows` as one plane or as a sum. The two roots are always passed as two separate fields, so a joint root changes the writer and the statement file (tick 93) but no other reader.

## 4. Outside the crate

- `scripts/`: the run bundle (`run.json`, `stage-NN.json`, `manifest.json`) has no Python reader: a name search for `run.json`, `internal_boundaries`, `external_endpoints`, `run_binding` over `scripts/` finds none that parse the bundle (`zk60_private_block_inventory.py` parses Rust source of `layout.rs`, `argument.rs`, `protocol.rs`, not the bundle; its endpoint rows are the t32 PoC's). The two constant-based checkers above read the archived captures. [COUNTED by search; each script's header read, not every line.]
- `apps/`, `tests/`, `web/`: no match for the key or the bundle files.
- Lean: pins source text of `run.rs` and `boundary.rs` (item 150 and tick 91) and reads the L17 corpus's `e_rows` (section 1). No Lean file reads `run.json`.

## 5. What this means for T-E2

- **Bundle cost:** one field's meaning (`external_data_rows`: whole plane, half plane or sum) and its two builders (`run.rs:999-1002`; the token and classifier builders take it from the input spec). No reader needs a change; the statement file needs the `/2` bump of tick 93.
- **Corpus cost:** `e_rows` in the L17 segment record is read as one number by two Lean checkers; a stacked endpoint either keeps `e_rows` as the per-plane count and adds a field, or changes the checks. This is the only place the "+1 relation" is machine-checked on exported data.
- **Effect on committed words and tokens per second:** none directly; this is a cost count for T-E2, not a speed item. The stacked endpoint's own saving is in ticks 87 to 91.

## 6. Falsifiable test (proposed, not scheduled)

T-X1 (reading plus one `cargo` leaf under the guard, after the owner rules): with a test-only stacked header, run the allow-list tests and `run_tests.rs:806-815`; **pass** if only the key-list tests fail and only when a key is added; **fail** if any test reads `external_rows` as an input.

## 7. Risks and not verified

- The search was by name; a reader that reaches `external_*` through a struct spread or a renamed local would not appear. `RunHeader` is `pub(super)` (`run_capture.rs:392`), so any reader is inside `private_block`; the name search covered that module.
- I did not open every line of the two Python scripts or of `w16_privacy_gate_tests.rs`; I read the allow-list and bundle-reader sections.
- `lean_l9_export_tests.rs:146-150` and `lean_l17_export_tests.rs:171-175, 966` export other shape lines (not read here for an endpoint field).
- No run; all findings are from source text. The bundles of Shieldstral and 8B profiles are not retained here, so what a stacked profile's `run.json` looks like is derived.
- Proof bytes, the verifier and Lean change with any stacked or joint endpoint; none of this was proposed for shipping.
