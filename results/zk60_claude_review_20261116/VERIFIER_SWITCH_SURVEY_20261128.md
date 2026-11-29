# Verifier switch survey (HL_ environment switches), 2026-11-28

A reading survey; nothing was built or run except the two scripts named at the end. Paths are relative to
`ops/zkp-mvp/gpu-metal/` for Rust (`hashline/src/...`, `zkp-core/src/...`) and to `formal/ZK60Formal/` for Lean.

## What was done, and the counts

A script (`list_switches.py`, below) collected every string literal `"HL_..."` in `zkp-core/src` and `hashline/src`
and dropped those that occur only in test code: files declared under `#[cfg(test)] mod x;`, files named `*_tests.rs`
or `tests.rs`, and brace-matched items marked `#[cfg(test)]` (including a `#[cfg(test)]` statement, which is how
`HL_PB_ORACLE` at `argument.rs:2056` is test-only). It finds **137 distinct names in non-test code** (256 in all).
The first count of 120 is not reproduced; the difference is not determined (a likely part: 27 names live only in
`gpu/cuda.rs`, compiled only with feature `gpu-cuda`, and 8 `HL_TEST_*` names in diagnostic modules, all counted
here). For each name I read the line, its enclosing function, and the callers of its accessor; for class V I traced
a verifier entry to the read. **Counts: V 13, P 95, T 21, U 8** (the check script recomputes them).

## Class V: switches that change code a verifier runs

Type: (a) scheduling only, (b) other operations claimed to give the same value, (c) a different check or refusal.
"Lean follows" says which path the Lean model of that code takes.

| Switch | Read at, default | Verifier path (hops) | The two paths | Type | Lean model | Lean follows | Equality known by |
|---|---|---|---|---|---|---|---|
| HL_A26_MLE | `argument.rs:1842`; on unless the value is `0` | `verify_core` `protocol.rs:4363` -> `argument.rs:4031` -> `4207` `run_slot_with`, Verify arm `2249` -> `2262`, used `2268` | on: one `SplitEq` (two half eq tables) per slot; off: `eval_mle_ext` per public table | b | `tabVal` `ExecBlockVerify.lean:243-254` (`evalMleExt`, line 251) | off path | Lean theorems `splitEq_evalExt` (`ExecMleSplit.lean:249`), `tabValSplit_mapError` (285), `blockSlotsSplit_mapError` (`ExecBlockVerifySplit.lean:190`); Rust test `zkp-core mle.rs:440` |
| HL_A26_PCS_SPARSE | `pcs.rs:1177`; on unless `0` | `protocol.rs:4383` (also `classify_run.rs:981`) `verify_zk_tagged` -> `pcs.rs:1305` `a26_supports` -> `1183`; `1322` `a26_combine` | on: sum over the nonzero rows of each `rho_g` (when at most half are nonzero); off: every row | b | `dotB` `ExecOpening.lean:86`, `firstBad` `:550-551` | off path | Lean theorems `a26Combine_support` (`ExecOpeningSparse.lean:139`), `firstBadA26_eq` (199), `colsCheckA26_eq` (220), `pcsVerifyA26_eq` (263); Rust test `pcs.rs:1719` |
| HL_A26_VERIFY_ONCE | `classify_run.rs:148`; off unless the value is exactly `1` | `verify_classify_run_with` `classify_run.rs:877` -> `903`, used `952` | off: every block checked (CS-1/CS-4/CS-6) before the header and again in the stage loop; on, resident source only: the loop skips the repeat on the same object | c | `preB` `ProtocolClassify.lean:405` and the per-block `check` field `:270` (doc `:262`) | default (off: both checks) | Rust test `classify_r14_tests.rs:384` (toggles it, line 446); no Lean statement of the on path |
| HL_FSP_ROW_FOLD | `zkp-core mle.rs:231`; on unless `0` | `classify_run.rs:970` -> `verify_core` (`Side::Verify` `protocol.rs:4361`) -> `argument.rs:4156` `define` -> `3249` `fold_checked` (R13; `prove_side` false, `4111`) -> `accuracy_fold.rs:1150` `fold_with_mode(..,false)` -> `1082` `fold_rows_i8` (via `hashline mle.rs:2`) -> `mle.rs:160`; Legacy stack: `argument.rs:3244` -> `mle.rs:160` | on: exact signed i128 sums of the coefficient words times int8 weights, reduced once per output (`fold_rows_deferred`, 245-280; falls back when the bound fails); off: per-element field multiply-add with a zero skip | b | `foldTab` `BlockHostPub.lean:113` (per entry, a field-word sum of `eqTableMsb(r)[j]·W`), used in `pubsR13` `BlockR13HostPub.lean:62-75`, specified by `PubR.wq..wd` `BlockR13HostBase.lean:664-702` | neither (a field-word sum; closest to the off path, no zero skip) | Rust tests `mle.rs:514`, `540`, `548`; Lean by-value check of exported tables `BlockR13HostExportCheck.lean` (corpora, not a theorem); no Lean theorem for the integer path |
| HL_FSP_COL_FOLD | `zkp-core mle.rs:286`; on unless `0` | as above to `argument.rs:3390` (R13) or `3385` (Legacy) -> `accuracy_fold.rs:1083` `fold_cols_i8` -> `mle.rs:185` | on: `fold_cols_deferred` (295-319), the same integer form per output row; off: per-element field fold | b | `foldTab` (as above) for `W_g`, `W_u`, `W_d` (`BlockR13HostPub.lean:74-75`, `PubR.wg/wu/wd` 692-702) | neither (as above) | Rust test `mle.rs:380`; the same export check; no Lean theorem |
| HL_A26_EMB | `token_io/classify.rs:488`; on unless `0` | `classify_run.rs:935` `stage_in_c::verify` -> `stage_in_c.rs:449` `challenges` -> `260` `emb_fold` -> `classify.rs:905` | on: eq words split in 32-bit limbs, exact i64 sums per row, reduced once (906-928); off: per-word field fold with zero skip (930-933) | b | stage IN-C takes `embFold` as a parameter (`StageVerifyExecInC.lean:43`); concrete `embFoldL` (`RunStgShieldEmbFold.lean:7`, `mleSumBase`, a field-word sum) | neither in the executable model; the concrete one is the off form | Rust test `classify_serve_tests.rs:318`; comment `classify.rs:899-904`; no Lean theorem |
| HL_A21_B3PAR | `private_block.rs:1071` via `a20_switch` (`trained_statement.rs:531`): on unless the value parses as the integer `0` | `classify_run.rs:908`/`953` -> `82` `blk.digest()` -> `private_block.rs:975` | on: BLAKE3 tree of the same input bytes, subtrees on rayon; off: one sequential pass | b | not modelled: digests are given values (`shdPreB`/`shdCheck0` `HonestShieldHooks.lean:82-93`) | neither (hash outside the model) | Rust test `run_fork_tests.rs:5559` (plus 5633-6026); BLAKE3's own tree definition |
| HL_A30_B3PAR | `private_block.rs:1077`; as HL_A21_B3PAR | `classify_run.rs:889` `check_tables` -> `classify.rs:1594` -> `emb_digest` `854`, `w_digest` `874` | as HL_A21_B3PAR, for the classifier tables' digests | b | not modelled: `embDigest`, `wDigest` compared as values (`HonestShieldHooks.lean:77`) | neither | Rust test `classify_w16r2_tests.rs:381` (and 344) |
| HL_A21_SHA | `run_sink.rs:102`; default 1 (`97`), on unless parses as `0` | `mvp_driver.rs:1111` `verify_inner` -> `1117` `digest_hex`; `run.rs:1686` `verify_run_from_dir_hashed_with`; -> `run_sink.rs:55` | on: the crate's own SHA-256 (`run_sink::a21_sha`); off: the `sha2` crate | b | none found (searched `digest_hex`, `sha256`, `SHA-256`, `a21_sha`) | neither | Rust test `run_fork_tests.rs:5437` (NIST vectors, random lengths) |
| HL_TRANSCRIPT_PAR | `transcript.rs:219`; off unless exactly `1` | any verifier absorb, e.g. `argument.rs:2254` -> `transcript.rs:103` -> `63` | on, long messages: BLAKE3 tree of the same input on rayon (`par_absorb`), bytes written in parallel; off: one serial hash | b | Lean `Tr` absorbs through an abstract hash `H : HIn → Dig` of the input | default (serial input, abstract hash) | Rust test `transcript.rs:358` |
| HL_FOLD | `attention.rs:3103`; unset or unknown value: collapse the whole A range | `verify_attn_open_a` `attention.rs:3297` -> `3305` `collapse_a` -> `3139` `collapse_plan`; and `verify_public_receipt` `public_block_receipt.rs:286` -> `291` -> `167` | `small`/`nos`: other claim ranges collapsed (other sumchecks expected); public receipt: any non-empty value is refused | c | none found (searched `collapse_a`, `collapse_range`, `verify_attn`, `public_receipt`, `runtime_policy`) | none | nothing found |
| HL_NO_FOLD | `attention.rs:3134`; off unless exactly `1` | `attention.rs:3305` -> `3134`; `public_block_receipt.rs:291` -> `167` | `1`: the verifier runs no claim collapse; public receipt refuses any non-empty value | c | none found | none | nothing found |
| HL_GPU | `gpu/metal.rs:324` (on only for `1`); `public_block_receipt.rs:167` (any non-empty value) | `public_block_receipt.rs:286` -> `291` -> `167` | set: the public receipt verifier refuses; unset: it proceeds. (The block verifier's device use is gated by `prove_side`, `argument.rs:4129`.) | c | none found | none | nothing found |

Callers of `verify_attn_open_a` were not traced; it is treated as a verifier entry because it is the public
verification function of the attention opening.

## Rows where the Lean model does not follow the default path and the equality is not a Lean theorem

Most important first.

1. **HL_FSP_ROW_FOLD and HL_FSP_COL_FOLD (the verifier's weight folds of W_q, W_k, W_v, W_o rows; W_g, W_u, W_d
   columns).** The verifier always runs `fold_with_mode(.., fast = false)` (`accuracy_fold.rs:1147-1150`), so the
   `HL_HOST_FAST*` switches cannot reach it, but inside it `fold_rows_i8`/`fold_cols_i8` take the deferred integer
   form by default (`mle.rs:160`, `185`). The Lean tables are `foldTab` (`BlockHostPub.lean:113`), a field-word sum;
   `PubR` (`BlockR13HostBase.lean:664-702`) states the folded values in the field. That the integer form gives the
   same words is known from comments (`mle.rs:226-244`, `289-294`) and Rust tests (`mle.rs:380`, `514`, `540`, `548`),
   and on two corpora by value (`BlockR13HostExportCheck.lean`). Not determined: whether the folding multipliers
   (`coefficients`, premultiplied into the eq weights at `accuracy_fold.rs:1076-1080`) are inside `B.Wq..B.Wd`; a
   reading of `pubsR13`'s callers and `ofBR` in `BlockR13HostExportCheck.lean` would settle it.
2. **HL_A26_EMB (stage IN-C's embedding fold).** Default: the split-limb integer form (`classify.rs:905-928`). The
   Lean verifier takes `embFold` as a parameter (`StageVerifyExecInC.lean:43`); its concrete instance `embFoldL`
   (`RunStgShieldEmbFold.lean`) is the per-word field form. Equality: Rust test `classify_serve_tests.rs:318` and
   the comment at `classify.rs:899-904` (which assumes canonical eq words).
3. **HL_A21_SHA (receipt file and policy digests in `verify_inner` and the run-directory verifier).** Default: the
   crate's own SHA-256. The Lean model has no SHA-256 of files. Equality: Rust test `run_fork_tests.rs:5437`.
4. **HL_A21_B3PAR, HL_A30_B3PAR (block and classifier-table BLAKE3 digests, CS-6 and N-r13-1).** Default: the
   parallel tree. Lean treats digests as given values, so the switch is outside the model; equality rests on BLAKE3
   being defined as that tree and on Rust tests (`run_fork_tests.rs:5559`, `classify_w16r2_tests.rs:381`).
5. **HL_FOLD, HL_NO_FOLD, HL_GPU (the legacy attention opening and the public receipt verifier).** Type (c); the
   default path is the one the public receipt accepts. No Lean model of these verifiers was found.

HL_A26_MLE and HL_A26_PCS_SPARSE: the Lean model follows the off path, and Lean theorems give the equality.
HL_A26_VERIFY_ONCE and HL_TRANSCRIPT_PAR: default off, and the Lean follows the default.

## Class T (timing, logging, diagnostics or output location only): 21

HL_A27_GPU_TRACE, HL_ATTN_CLAIMS, HL_BENCH_CLAIMS, HL_BENCH_LOGN, HL_BENCH_Q, HL_BENCH_RATE, HL_BENCH_REPS,
HL_BENCH_ROWS, HL_CONV_VERBOSE, HL_EXPORT_DIR, HL_FSP4_TIMING, HL_GPU_BENCH_H2D, HL_GPU_BENCH_REENC, HL_GPU_VERBOSE,
HL_METAL_DUMP, HL_METAL_TIMING, HL_OWNER_PRIVATE_DIR, HL_PB_TIMING, HL_TABLE_KIND_TIMING, HL_TIMING,
HL_WCACHE_VERBOSE. Limits: the `gpu/cuda.rs` bench names were placed by name and enclosing function only;
HL_METAL_TIMING has 18 read sites and I read one (`argument.rs:4131`); HL_TIMING's read in `verify_layer_zk`
(`zk.rs:2362`) sets a verbose flag only.

## Class P (prover only): 95

Not listed by brief. Main reasons: the read sits in `run_slot_with`'s Prove arm (`argument.rs:1896-2248`:
HL_METAL_DEVICE_TABLES 1941, HL_METAL_SMALL_SLOT_US 2119, HL_PB_BASEFIELD's census 1929/1993); behind `prove_side`
(`argument.rs:4113`, `4117`, `4129`; `accuracy_fold.rs:1149`: HL_HOST_FAST, HL_HOST_FAST_W2 and all `HL_METAL_*`
device paths); in prover hints and sealing (HL_A17_*, HL_A18_*, `protocol.rs:3233`, `3893`, `4229`); in prover
masks (HL_RNG_XOF: `fill_fp`/`fp_vec` only from commits and `prove_*`); in Merkle building (HL_MERKLE_MIN_PAIRS:
`build`/`build_keyed`, commit and owner rebuild only); in the classifier prover (HL_A26_KEPT 440/626,
HL_A26_RUN_RECORD 563/776, HL_CLASSIFY_HOST_FAST); in witnesses, layer provers, serving, D55 and A19-A35 pipeline
knobs. HL_ARG_LAZY is P because `mask_eval_eq` reads prover data (`argument.rs:1693`, `pd.data`). HL_A20_RECPAR
is P on its one caller `LayerRecord::of_block` (layer loading and controls, `trained_block.rs:1431`, `2041`, `2087`).
Weakest placements: HL_CLASSIFY_HOST_FAST's read in `classify.rs:1035` (`new_bound`) and HL_A20_RECPAR, whose
callers I did not follow to every entry; a trace of `ClassifierProfile::new_bound` and `LayerRecord::of_block`
callers would settle them.

## Class U (not placed): 8

HL_TEST_FFN_IO_OBSERVATIONS, HL_TEST_FFN_OBSERVATIONS, HL_TEST_FFN_REPAIRED_OBSERVATIONS, HL_TEST_NATIVE_CAPTURES,
HL_TEST_NATIVE_COMPARE, HL_TEST_NATIVE_EXPECTED, HL_TEST_NATIVE_RECEIPT, HL_TEST_SOURCE_COMMIT. They are read in
`zk_ffn_io_diagnostic.rs`, `zk_ffn_observation_json.rs` and `native_capture.rs`, which my script did not find under a
`#[cfg(test)]` declaration (I did not find where those modules are declared). I did not read their bodies. Their
names suggest test-harness inputs; reading the declarations of those three modules would settle it.

## What was not read

The copies at the repository root; `gpu/cuda.rs` and `gpu/metal.rs` beyond the read lines; the bodies of the
pipeline knobs (D55, A19-A35, witnesses, serving); `verify_run_with_forks` (`run_fork.rs:2807`) and
`verify_token_run_with` (`token_io/run.rs:993`) beyond the `verify_zk_tagged` call lines (they share `verify_core`
and `verify_zk_tagged`, so the rows above apply to them by the same hops, not separately traced); the stage OUT
verifiers' own reads (none of the 137 names is read in `stage_out*.rs`; checked by the name list); the private
attention pipeline (`private_attention/argument.rs:581` also calls `fold_rows_i8`); every Lean proof body (I checked
statements and that the three switch files contain no `sorry`; nothing was compiled).

## Check scripts

Two scripts lie beside this report (standard library only; they read the repository and run nothing of the project):
`VERIFIER_SWITCH_SURVEY_20261128_list_switches.py` (collects the switch names outside test code) and
`VERIFIER_SWITCH_SURVEY_20261128_check_cites.py` (asserts every file and line cited in a class-V row, and that the
class lists partition the names). Output of the second:

    names 137: V 13, P 95, T 21, U 8
    101 checks, 0 failed

## Coordinator's check (2026-11-28)

- **Re-run.** I saved the survey's two scripts beside the report with their paths made relative to the repository
  (no other change) and re-ran the second: the two output lines above.
- **The count.** My first count of 120 matched only reads of the form `env::var("HL_...")` in files not named
  `*tests.rs`; the survey's script takes every `"HL_..."` literal outside test code (accessor helpers, the CUDA
  file). The two were not reconciled name by name.
- **Read by me.** The weight-fold rows: `mle.rs` 160, 185, 231, 286 and `accuracy_fold.rs` 1149-1150 (from my
  cross-check of research tick 73), and the Lean table `foldTab` (`BlockHostPub.lean` 113-116), which is the
  per-entry field sum. The embedding-fold row: `token_io/classify.rs` 488 and 905-933 (the limb form by default,
  the per-word fold otherwise) and the header of `RunStgShieldEmbFold.lean` (`embFoldL` is `mleSumBase` of
  the row). Both rows are as the survey says. The other rows are carried as the survey's, with its line checks.
- **What was already on record.** Research tick 73 (27 November) recorded that the verifier's seven weight folds
  take the integer loops by default. New here is the Lean side: the model's table is the field form and no theorem
  links the two.
- **Not checked by me.** The placement of the 95 prover-only names (the survey names its two weakest); whether the
  legacy attention opening and the public-receipt verifier of the three type (c) rows are on any path a product
  uses today.
- **What follows from it.** Two differences of type (b) on the path of the installed profile's verifier have no
  Lean theorem: the embedding fold (`HL_A26_EMB`) and the weight folds (`HL_FSP_ROW_FOLD`,
  `HL_FSP_COL_FOLD`). Each needs a model of the integer sums, a proof that they do not overflow, and a proof that
  one reduction gives the field sum. They are my next Lean items, the embedding fold first.

## Update, later on 2026-11-28: the two differences now have Lean theorems

Rows 1 and 2 of "Rows where the Lean model does not follow the default path" each have a Lean file now, merged after
a reading by an agent that did not write it.

- **HL_A26_EMB:** `formal/ZK60Formal/ExecEmbFoldLimb.lean`. A model of the limb form (`embLimbRow`, `embFoldLimb`;
  the switch is a `Bool` argument, the length test and its fallback are modelled), bounds showing that no `i64`
  partial sum and no `i128` step leaves its range (`embLimbSums_partial_bound`, `embLimbReduce_arg_bound`), and
  `embFoldLimb_eq`: for both settings of the switch and every point the list equals `embFoldL` as `Fp2` words, from
  `P.Valid` alone. Reading: `EMB_LIMB_READ_20261128.md` (six verdicts, all "stands", two with a limit).
- **HL_FSP_ROW_FOLD, HL_FSP_COL_FOLD:** `formal/ZK60Formal/ExecWeightFoldDeferred.lean`. Models of `fold_rows_i8`
  and `fold_cols_i8` in both forms, bounds for every product and every partial sum in `i128` for any 64-bit
  coefficient words (`wf_term_bound`, `wf_partial_bound`), `wf_out_eq` (one output, word equality),
  `wf_foldRows_eq` and `wf_foldCols_eq` (the switch changes no word, for every shape), and a lemma
  `wf_fieldOut_wsumF` toward the form of `foldTab`'s entries. Reading: `WFOLD_DEFERRED_READ_20261128.md` (six
  verdicts, all "stands", three with a limit).

Limits, from the two readings:

- The Rust's `i64` and `i128` arithmetic is not modelled as wrapping arithmetic. The files prove that every
  intermediate value stays inside the type's range; that a wrapping sum then equals the integer sum is said in
  comments, not proved.
  Closed the same day: `formal/ZK60Formal/ExecIntWrap.lean` defines two's-complement wrapping (`iwWrap`), runs both
  loops with a wrap after every product and every sum, and proves from the bounds above that the wrapping loops give
  the same integers (`iwEmbSums_eq`, `iwEmbRecomb_eq`, `iwWfSums_eq`) and hence the same tables (`iwEmbFold_eq`,
  `iwWfFoldRows_eq`, `iwWfFoldCols_eq`). It was read whole by the co-coordinator, who did not write it; there is no
  separate reading report. Still assumed, as its header says: that the machine's `+`, `*` and `<<` are this wrapping
  function, and that the integer casts and `unsigned_abs` are what the model takes them to be.
- The embedding model fixes the row width at 3072 (the installed classifier's). The chunked walk and the parallel
  iterators of the weight folds are argued in comments.
- Nothing in the tree is restated on the new definitions; the run-level theorems still name `embFoldL` and
  `foldTab`. For the weight folds one step is missing between `wf_fieldOut_wsumF` and `foldTab`: the public
  multipliers, the index maps and the transposed axis. The code multiplies the multipliers into the eq words
  (`accuracy_fold.rs` 1076-1079); the Lean weights at the export check's embedding hold them inside each weight value
  (`BlockR13HostExportCheck.lean` 520-530). That answers the point left "not determined" in row 1 above.
  Closed the same day for the fold itself: `formal/ZK60Formal/ExecWeightFoldTab.lean` models `fold_with_mode` on the
  verifier's path (its shape and coefficient checks, the refusal of `-128`, the multipliers multiplied into the eq
  words) and proves, for both axes and both settings of the switch, that its result is `foldTab` for the weight
  "matrix entry times multiplier" in the natural row-major index order (`wt_foldWithMode_columns`,
  `wt_foldWithMode_rows`; the same on the machine's wrapping folds; `wt_foldWithMode_refuses` for the refusals). It
  was read whole by the co-coordinator, who did not write it, and twelve evaluations of the model (four folds on a
  2 by 2 matrix on each path, a boundary case, four refusals) agree with values worked out by hand from the Rust
  text; there is no separate reading report. What is left is the placement of the model's own weights `B.Wq` to
  `B.Wd` (the head-slot index conventions of the export check's `natF`) into that natural order, a statement at the
  run level.
  Done on 2026-11-29: `formal/ZK60Formal/ExecWeightFoldPubs.lean` proves for each of the seven slots that
  `wtFoldWithMode` returns table 0 of `pubsR13`, under the interface "the record's weight is `wtWRows` / `wtWCols` of
  stored arrays", and discharges that interface for the installed profile's record `shdP_w16Pub` with arrays defined
  from the block's public data, leaving `Pb.Valid` as the only hypothesis. Reading: `FOLD_PUBS_READ_20261129.md`
  (six verdicts, two with a limit, no error). Limits: the gate's multipliers in the code are derived by a
  per-channel shift (`accuracy_groups.rs` 48-61) and nothing ties `Pb.mg` to them; that `Pb` holds the export's
  numbers is supported by reading the loader, not proved; the verifier's route to the fold is not modelled.
- A finding about the code: the comment at `accuracy_fold.rs` 1147-1148 says the verifier side never reads speed
  switches, but its call at 1150 reaches `mle.rs` 160 and 185, which read these two. By the theorems above they
  change no word; the sentence itself is inaccurate.
- Not covered: the `i32` folds (`fold_rows_i32`, called from `hashline/src/zk.rs` and `layer.rs`). Whether those
  call sites are on the installed profile's verifier path is not determined.
  Settled the same day by a search of `ops/zkp-mvp/gpu-metal` (the co-coordinator's): outside `zkp-core` (the
  definition and a benchmark example) the `i32` folds are named in two files only, and all four calls
  (`zk.rs` 2119, 3995; `layer.rs` 718, 1685) are inside prover functions that take the witness (`prove_layer_zk`,
  `prepare_layer_zk_v3_inner`, `prove_layer`, `prove_layer_v3`), folding the private activation planes. No verifier
  calls them, so they need no theorem of this kind.
