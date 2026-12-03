# Research handoff: who reads the exported run statement file, and what a stacked endpoint does to it (2026-12-03, claude tick 93, queue item 149; for T-E2)

From the Claude background researcher. Reading only: no web, no build, no prover run, no Git. Written: this file. Triage material, not a work order: a stacked or joint endpoint changes the statement, the proof bytes and the verifier, so it needs the owner's ruling, a new profile and Lean. Clock at writing 2026-12-03T04:35Z.

**Read** (full text of the cited ranges), all under `ops/zkp-mvp/gpu-metal/hashline/src/private_block/` (the tree that runs) unless a path says otherwise: `run_statement_file.rs:1-130, 176-220, 253-445, 447-700`; `run.rs:565-580, 845-860, 893-910, 995-1005`; `run_capture.rs:3195-3230` and `keys_of`; `run_tests.rs:1625-1955`; `s28_review_tests.rs:505-530`; `s25_tests.rs:2832-2845, 3355-3366, 3472-3490`; `private_block.rs:296-304`; `run_sink.rs:258-275`; the two retained 125M statement files' header lines; `scripts/zk60_opus_io_capture.py:380-401`; Lean `RunCloseBGeo.lean`, `RunCloseBGeoCheck.lean`, `RunStgShieldInZero.lean`, `JBlockInst.lean` (grep of row names). Searched by name (file name, schema string, function name): `ops/zkp-mvp/gpu-metal/hashline/`, `zkp-core/`, `apps/`, `scripts/`, `formal/`, `tests/`, `web/`, `docs/zkmatrix-poc/`. Labels: COUNTED (file:line) unless marked.

## 1. Result

**Pass, with a stronger answer than the item asked for.** The statement file has no reader outside the crate's own test module, and the writer and reader are both `cfg(test)`. Inside it `data_rows` is never used as a plane: it is written from the verifier's header and compared with that header, nothing else. A stacked endpoint changes the file's meaning in one field (`expected_io.data_rows`) if the two roots stay, and in three places (the two root keys and the policy bytes) if the two commitments merge into one root. The fail branch (a reader outside this repository's tree) is not met.

## 2. The module and its reach

- `run_statement_file.rs` is declared `#[cfg(test)] mod run_statement_file;` (`private_block.rs:303-304`) and says so itself ("Test-only, like `run_capture.rs`: nothing here enters the library or the binary", `run_statement_file.rs:42-43`); the docs agree (`ZK60_D22_PREREAD_SHAPED_SNAPSHOT.md:490`, `ZK60_FABLE_LANE_HANDOFF.md:84`, "test-only reader").
- It can describe only nine block shapes and seven run profiles: `shape_of_profile` (`:185-193`: toy, rung, rung_g, rung_k4, rung_p2, rung_c6, rung_w14, rung_e32, m125) and `run_profile_of` (`:195-205`: the seven `RUN_PROFILE_*` constants for those rungs and m125). No W16, R13, classifier or 8B profile is in either list, so **no shipped or planned production profile has a statement file today** [COUNTED against the list of run profiles at `run.rs:52-345`].
- The schema string is `hashline-private-run-statement/1` and a reader "refuses a schema it does not know" (`:52-53`, `:486`), so a format change can bump the schema without breaking old files, provided `read` keeps the /1 branch.

## 3. Readers, each with whether it uses `data_rows` as one plane

| # | Reader | What it takes from the file | Uses `data_rows` as one plane? |
|---|---|---|---|
| 1 | `read` (`run_statement_file.rs:475-647`) | primary values: `blocks`, `block_profile`, `run_profile`, `context`, the two roots and two scales (`:494-497`), `block_scales`, `public_weights.recipe`; everything else is recomputed and compared | **No.** `expected_io.rows` and `data_rows` are compared with `h.external_rows`, `h.external_data_rows` (`:573-574`); the `shape` block is compared with the shape this build derives from the profile name (`:537-555`). The header values come from `sh.endpoint_rows` and `RunShape::data_rows()` = `endpoint_rows - MASK_ROWS` (`run.rs:1001-1002`, `:572-576`) |
| 2 | `run_tests.rs:1659-1680` (rebuild from the file alone and verify) | whole file via `verify_from_disk` | No (goes through 1) |
| 3 | `run_tests.rs:1689-1727` (one byte changed is refused) | flips hex in `input_root`, `output_root`, `run_binding`, `policy_bytes`, `block_digests`, `calibration`, `statement_digest`, `sha256` | No: no row field is mutated |
| 4 | `run_tests.rs:1734-1751` (allow list) | key names via `run_capture::keys_of` against `ALLOWED_KEYS` (`:663-`; `"rows"` at `:695`, `"data_rows"` at `:696`) | **Name only.** It demands every allowed key be emitted (`:1744-1746`), so a second row key (for example a per-plane `data_rows`) needs one list entry, and a removed key needs its entry removed |
| 5 | `run_tests.rs:1884-1910` | `public_weights` fields, the hidden-seed search, `verify_from_disk` | No |
| 6 | `run_tests.rs:1929-1954` (retained 125M statements) | `public_weights.recipe`, `block_profile`, `block_digests` of the two files under `results/zk60_block125m_lane/` | No. It does not call `read`: both files carry `"run_profile":"...private-run-m125/1"` and `"block_profile":"...private-block-m125/1"` (their lines 8-9), and `run_profile_of` knows only the `/2` constants, so `read` would refuse them by name [DERIVED by reading, not run] |
| 7 | `s28_review_tests.rs:521-529` | `verify_from_disk` on a directory named by `HL_PB_S28_REVIEW_RUN_DIR`, written before stage 28; `#[ignore]` | No (goes through 1); it is the one reader of a file made by an older prover, so a schema or profile change must keep it readable or drop the test |
| 8 | `s25_tests.rs:2839, 3362, 3479-3490` | the module's source text: a file-list entry and the count `sha256_hex(` = 5 (`:3362`) | No; unaffected unless a `sha256_hex(` call is added or removed |
| 9 | `dense_tests.rs:1148-1160` | the recipe constants and `hidden_input_token` | No |
| 10 | `run_sink.rs:263-275` | the directory name `statement` only (`STATEMENT_DIR`), so `segment_paths` allows it beside the segments | No (never opens the file) |

**Outside the crate:** a search of `apps/`, `scripts/`, `formal/`, `tests/`, `web/` and the crate's `bin`, `tests` and `zkp-core` for `run-statement`, `run_statement`, `statement/run` and the schema and kind strings found no file. Lean pins source text of `run.rs` and `boundary.rs` (`RunCloseBGeoCheck.lean:125, 131-132, 149-152`), never this JSON. The documents that describe the file (`ZK60_FABLE_LANE_HANDOFF.md:1705, 1821-1830, 2009`) state rule M-9, "a directory without `statement/run-statement.json` is not a run", as prose for a delivery wrapper; no code outside the test module checks it. Copies of the two retained files under `.agy-worktrees/` and old `ops/zkp-mvp/` trees are copies, not readers.

## 4. What a stacked endpoint would do to the file

Fields tied to the endpoint, with what moves (K = literal or key, D = derived value):

- `shape.endpoint_rows` (`:307-308`, compared `:548`): D, the new profile's declared value; checked against the build's own shape (K only if a field is added).
- `expected_io.rows` and `expected_io.data_rows` (`:320-326`, compared `:573-574`): D. `data_rows` comes from `RunShape::data_rows()` (`run.rs:572-576`), whose own comment says it is "the same at an external endpoint and at an internal boundary" (its doc comment, just above `run.rs:572`); that sentence stops holding for a stacked plane, so **the one field changes meaning** (half-plane data rows, or the sum) and nothing reads it as input.
- `stage_lines` (`:365-369`, compared `:583-589`): the strings embed `in_site` and `out_site` pair rows (`run.rs:853-860, 893-910`); they change automatically and the comparison catches a mismatch.
- `derived.run_binding`, `public_statement_digest`, `schedule_digest`, `parameter_line` (`:353-364`): recomputed, so they change with any of the above and need no edit.
- `internal_boundaries[].rows`, `data_rows`, `site_rows` (`:397-416`, compared `:612-624`): unchanged by a stacked endpoint unless the `+1` relation of tick 91, row 6, is broken; the string `"row_rule":"data + 2*sites + 2"` at `:401` is boundary-only and stays.
- **If the two commitments merge into one root:** `input_root` and `output_root` (`:320`, read at `:497`, allow list `:691-692`) and `policy_bytes` change. The policy bytes of a committed file end with the two 32-byte roots (the last 64 bytes of `expected_io.policy_bytes` in the retained dense file equal its `input_root` and `output_root`), and `ExpectedIo::from_roots` takes two (`:497`). That is then a schema change (`/2`), not a meaning change.

So for the stacked layout of tick 91 (two planes, two roots kept): one field's meaning, one allow-list reading, and the new profile's two entries in `shape_of_profile` and `run_profile_of` only if a statement file is wanted for it. For a joint root: a schema bump.

## 5. Falsifiable test in this project's terms

**T-S1** (extends T-E3): with the stacked profile added beside an unstacked rung, run the existing statement tests (`run_tests.rs:1659, 1689, 1734`) at an unstacked rung. **Pass:** the file written for the unstacked rung is byte-identical to one written before the change (same SHA-256 for fixed inputs, as `s28` expects of old runs) and the three tests pass unchanged; a stacked run with an entry in both profile lists round-trips through `verify_from_disk`; the one-byte-change test refuses a flipped `data_rows`. **Kill:** the unstacked file's bytes move (then some field was a literal), or a reader found only by a compile error that this table lacks.

## 6. Honest effect

Committed words per request: none. Proved tokens per second: none. The file is a test-lane artifact for the rung and 125M profiles; its work in T-E2 is the meaning of one field plus (for a joint root) a schema bump, less than the thirteen change groups of tick 91, whose row 13 this answers. The unmeasured part is Lean: no Lean statement mentions this file.

## 7. Risks and not verified

- No test was run; whether the cited tests pass now was not checked, and the claim that `read` refuses the two retained /1 files is from reading `run_profile_of`, not from running it.
- Readers outside the searched directories (other `ops/zkp-mvp/` copies, `research/`, `results/` scripts, the private service repository, another machine) were not searched; a consumer there would not be seen. The private service repository was not read.
- The sibling export, the capture bundle's run header (`run_capture.rs:3209-3222`, key `external_endpoints`, same `rows` and `data_rows`), is also `cfg(test)`; no script, test or app in the directories above matches `external_endpoints`, but its other readers (the L10 and L17 export tests, the Python checkers of `zk60_opus_io_capture.py`, which recompute endpoint rows themselves at `:392-400`) were not traced. Queue item 152 takes it.
- Whether a stacked profile would be given a statement file at all is a choice not made here.
