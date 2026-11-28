# Research handoff: the three passes a standalone check makes over the model export, and what is repeated (2026-11-28, claude tick 74, queue item 116)

From Claude, the background researcher. Triage material, not a work order.

**Scope.** Code reading, record reading and arithmetic only (no web search, none needed). No build, no run, no Git.
Written: this file, `20261128-claude-tick74-export-passes.py` (standard library, reads no file) and its output
`...export-passes.out.txt`, a STATE.md entry, the queue update, the coordination pointer. Clock reading at writing:
2026-11-28T20:32Z.

Labels: **COUNTED** (file:line), **MEASURED** (record cited), **DERIVED** (arithmetic in the script), **ASSUMED**.
Code is the tree that runs, `ops/zkp-mvp/gpu-metal/hashline/src/private_block/` (`token_io/classify_cli.rs`,
`classify_run.rs`, `load.rs`, `classify_serve.rs`, `trained_block.rs`, `tied_tables/derive.rs`, `private_block.rs`,
`protocol.rs`). The measurement is `results/zk60_verify_1t_installed_20261127/` (one run, one thread, the app's pinned
binary `a30a31`, one retained receipt of `W16R2_SHIELD_T128_H24`, real trained weights); its `raw/smoke.log` is a second
run of the same command at the default pool. The pinned binary is older than the head: line numbers are the head's.

## 0. Headline

- **The record's "three passes over the public model export" are not three passes over the same thing.** Of the 37.88 s
  "digest pass", most is not the layers: `load_export` also runs the **tied-table derivation**, which hashes the whole
  7.7 GB base checkpoint and re-derives the 131,072 x 3,072 embedding and head tables from it, on the `sha2` crate's
  software SHA-256 (0.51 GB/s, measured by A21 on this Mac). It is serial: the default pool made the pass only 6.85 s
  (18%) shorter (31.03 s against 37.88 s), while the pre-header pass fell 5.8 times (2.05 s against 11.81 s).
  Serial share of the digest pass: **22 to 30 s of the 37.9 s (59 to 80%)** [DERIVED, two routes, section 2].
- **The two reload passes are the same work twice.** Per block, one standalone `verify` loads the block's files three
  times (digest pass, pre-header pass, stage loop), hashes its 243.3 MB of padded words with BLAKE3 three times, and runs
  the whole-matrix check six times.
- **A resident checker pays the digest pass once, at startup, and the loads never; it still repeats the checks and the
  digests per request**, because the verifier ignores the records the server keeps (section 4).

## 1. What each pass reads and computes [COUNTED]

**Pass A, `load_export` ("the digest pass", `classify_cli.rs:1221`, `load.rs:229-259`).** `TrainedExport::load`
(`trained_block.rs:922`) first: `profile.json` (SHA-256), the rotation sign file, and `tied_of_with_derivation`
(`:576-650`), which:
- `hash_regular_exact` of three `token_io/` files, with software SHA-256: embedding 805,306,368 B, head 402,653,184 B,
  multipliers 1,048,576 B (`:628-637`);
- `recompute_profile` (`derive.rs:287-336`): opens the checkpoint, hashes **all 7,698,241,104 B** (`:198-216`, `sha2`
  `Sha256`, one 1 MiB read at a time), then re-reads the tied tensor (805 MB) row by row: for each of 131,072 rows a bf16
  to f64 conversion, two signed Hadamard rotations of 3 x 1,024 (`rotate`, `:223-238`) in f64, a quantisation to Vec<i64>,
  and three more software SHA-256 streams (tensor 805 MB, embedding 805 MB, head 403 MB); then compares the three digests
  with the files'. Same pass derives the classifier margin row (`:329-333`).
Then, per layer (`load.rs:238-245`): `load_layer(..., full = true)` (`trained_block.rs:1245`): manifest read and SHA-256
against `profile.json`; the eleven weight arrays read in parallel, each SHA-256 against its manifest (116.4 MB raw a
layer; `sha256` here is the instruction path, `:287-289`); the R13 public data; padding to 243.3 MB; `new_shaped` (the
off-support check of every matrix, twice: attention, feed-forward); `check_accuracy_for_shape` (`:1415`); then
`LayerRecord::of_block` (`trained_statement.rs:580-616`): nine padded-word SHA-256s, three table SHA-256s, and the block's
BLAKE3 digest. The block is then dropped; digests and records are kept (`ExportPublic`). Result: the trained statement,
whose identity `door` compares with `--expect-statement` (`classify_cli.rs:1228-1231`).

**Tied classifier tables row (1.66 s, `classify_tied.rs:509-539`).** Reuses pass A's derivation, then reads
`classifier.json` and streams `embedding_int16.bin` (805 MB) through `sha2` again (`load.rs:116-141`) and compares it with
the derived digest. 805 MB at 0.51 GB/s is 1.58 s [DERIVED] against 1.66 s measured. The statement-door row (0.44 s)
fits an 805 MB BLAKE3 embedding digest at 1.8 GB/s [DERIVED, a consistency check, not a split].

**Pass B, "pre-header stage-shape check (every block loaded once)" (`classify_run.rs:905-913`).** For each block:
`ExportTokenBlocks::block` (`load.rs:283-302`) reloads it with `reload_block`, which is the same `load_layer_mode` with
`full = false`: it skips the per-array SHA-256 and the nine padded-word SHA-256s (`trained_block.rs:382-387, 412, 1431`)
but still reads the manifest (and hashes it), reads and pads the arrays, runs `new_shaped` and `check_accuracy_for_shape`;
then `stage_block_is_the_statements` (`:80-86`): `check_for_shape` (=`check_accuracy_for_shape`: both halves' vanish scans,
`check_for_registry`, and a scan of all 243.3 MB for `i8::MIN`, `private_block.rs:918-940`) and `blk.digest()` (BLAKE3,
unparallel at one thread) against pass A's `st.block_digests[k]`. The loader keeps one block (`cur`), so the last block
stays and block 0 is reloaded by pass C.

**Pass C, the stage loop's row "block load + statement check" (`classify_run.rs:948-955`).** The same reload and the same
`stage_block_is_the_statements`, because `passed[k]` is `None` unless `HL_A26_VERIFY_ONCE=1` and the source is resident
(`:140-149, 903-911`; default off). `verify_core` then runs `blk.check_for_shape` a third time (`protocol.rs:4332`).

## 2. Counts per block per standalone verify [COUNTED, script]

| work | times | bytes a time |
|---|---|---|
| loads of the block's files | 3 (A full; B, C reload) | 116.4 MB read, 243.3 MB padded |
| BLAKE3 block digests | 3 (A in `of_block`; B; C) | 243.3 MB |
| `check_accuracy_for_shape` | 6 (A 1; B 2; C 3, the third in `verify_core`) | one `i8::MIN` scan of 243.3 MB each |
| nine padded-word SHA-256s | 1 (A only) | 243.3 MB |
| per-array SHA-256 | 1 (A only) | 116.4 MB |
| manifest read and SHA-256 | 7 (`run_constants` 1, then 2 a load) | small, size not measured |

Over 26 blocks: 18.98 GB hashed by BLAKE3, 9.35 GB by SHA-256 in the layer loop, 37.95 GB scanned for `i8::MIN`.
Tick 68 counted two `check_for_shape` per block on the verifier side; the three loads' own checks and `verify_core`'s
are further call sites (the count above is for this standalone command).

**Bytes hashed more than once outside the layers** (DERIVED, script): the 805 MB embedding table is software-hashed three
times (the file in `hash_regular_exact`, the derived bytes, the file again in the tables row), the tied tensor's 805 MB twice
(inside the whole-file hash and as `tensor_hash`), and 10.92 GB in all go through `sha2` software SHA-256: **21.4 s at
0.51 GB/s, 57% of the digest pass** [DERIVED, rate MEASURED by A21]. This is a floor for the tied part if the pinned
binary has no `sha2` `asm` feature (A20 and A21 say this tree has none; not verified for `a30a31`).

**Split of the 37.88 s** (two routes, the first is bottom-up with ASSUMED check cost c = 15 to 40 ms, the second uses
the two measured logs): layers in pass A about 15 s (reload 299 to 324 ms taken from pass B's 454 ms a block less the
114.8 ms digest [MEASURED by A20] and c, plus 271 ms of hashing), so the tied remainder is 22.4 to 23.1 s. Amdahl from the
two logs, taking the layer part to speed up 4 to 10 times like pass B: layers 7.6 to 9.1 s, serial rest **28.7 to 30.3 s**.
The routes differ by 6 to 8 s (the bottom-up layer figure is the larger); the claim I make is the range, 22 to 30 s.

## 3. Why each pass exists (read from the code, no check proposed for removal)

- **A** authenticates the export (every array against its manifest, every manifest against `profile.json`) and builds
  the trained statement. The tied derivation exists because "manifest consistency alone is insufficient"
  (`trained_block.rs:546-547`): the three tied tables are recomputed from the authenticated BF16 checkpoint.
- **B** exists since round 16 (`classify_run.rs:890-895`): every block checked against ITS OWN stage shape and against
  the statement, before the run header exists, "a streaming source reloads each block once more for it".
- **C** is the per-stage check of the object the stage then uses (CS-1/4/6 "before the stage absorbs anything",
  `run.rs:798`), and the reload exists because the loader holds one block, not 26 (`load.rs:269`).
- Reload's digest comparison closes the gap between what was digested and what is verified: "the bytes proved are the
  bytes digested" (`trained_block.rs:382-387`).
- `verify_core`'s check is "in the body every verifying path shares" (`protocol.rs:4328-4331`).

## 4. What the resident checker keeps [COUNTED]

`ResidentClassifier::start` (`classify_serve.rs:117-147`) does pass A once (`load_keeping`, `keep = true`), moves each
block into a `KeptBlock` with its digest and its CS-1/CS-4 pass at its own stage shape (`run_fork.rs:2544-2554`), derives
the bound tables once, and holds them for the server's life (the cached embedding digest too, `classify_tied.rs:415`). A
request (`check_one`, `:758-831`) then reloads nothing: `KeptResidentBlocks` lends the borrowed blocks
(`token_io/run.rs:784-796`). It still runs, per block: `stage_block_is_the_statements` twice (B and C) and `verify_core`'s
check, because **the verifier does not read the kept digest or the kept passes** (`classify_serve.rs:78-80`: "The verifier
server never reads the records"; `stage_block_is_the_statements` calls `blk.digest()` and `check_for_shape` on the object).
So per request: 52 digests and 78 checks over 26 blocks. At one thread that is **7.1 to 9.1 s** [DERIVED: 26 x (2 x 114.8
ms + 3c), c = 15 to 40 ms ASSUMED], against 9.62 s of block proof checking [MEASURED]. A26 measured the lever that exists
for this, `HL_A26_VERIFY_ONCE=1`, off by default and waiting for the security owner's reading of D72/D74: 7.3 to 6.1 s a
category at 4 threads with three categories at once [MEASURED, `results/zk60_a26_app_20261107/README.md:292`], which is
46 ms a block for one check plus one digest [DERIVED]. That is a verifier-side saving per request, not a new item.

## 5. Falsifiable tests (none scheduled; none changes a byte)

- **T-E1 (no source change, a poll).** Run the one-thread `verify` of the record (guarded, class cpu) and, every 2 s from a
  second process, list the open files of the checker (`lsof -p`). Prediction if the tied part is at least 59%: at least
  59% of the polls in the first 38 s show `model.safetensors` or a `token_io/` file open, and none of those polls show a
  `layer_NN/` file. Fail: under 40%, then the bottom-up split (layers about 15 s) is wrong in the other direction and
  the 21.4 s hash floor does not hold for this binary.
- **T-E2 (arithmetic from a second default-pool run).** A repeat of the smoke at the default pool with `HL_PB_TIMING=1`
  already separates the serial part: pass A at 31.0 s against the pre-header's 2.05 s; a second measurement of the same
  pair (two runs) would give the run-to-run spread the 6.85 s difference lacks (one run each).

## 6. Effect on the project's numbers

No committed word moves, no proof byte moves. The standalone command's 73.8 s is a cold-start figure; the app's checker
keeps the export resident (record, "Limits"), so pass A's 37.9 s is a startup cost there, once, and passes B and C do not
occur. For the owner's question of verifier latency per request, the resident rows are section 4's; for a stranger's cold
verify (someone who runs `verify` once against a published receipt) the tied pass is the largest single
item and it is fixed by the pin, not by the receipt: the same 21 to 30 s for every receipt. Proved tokens a second: none
(checking is after the clock).

## 7. Risks and what was not verified

- The pinned binary is older than the head; whether it carries the `sha2` `asm` feature, the parallel digest (A21), or
  the head's loader was not checked by hash. The 0.51 GB/s is a record of this tree, not of `a30a31`.
- Check cost c (15 to 40 ms) is ASSUMED; no per-call figure exists. The unequal routes in section 2 are a range, not a
  split. The manifest sizes were not measured.
- One run each at one thread and at the default pool, a 14-token post, the installed profile only; at 8B the pad
  (hence the padded-byte figures) is the same, the raw bytes differ.
- I did not read `read_exact_streamed`'s callers outside `load.rs:116` and `classify_tied.rs:523` for further hashes of the
  same files; the table in section 2 lists the ones I found.

## Coordinator's check (2026-11-28)

Cross-check `20261128-claude-tick74-export-passes-crosscheck.py` (65 checks, none failed; output beside it). The
handoff's script was re-run with the heavy and build locks free; its output equals the saved one.

**Confirmed, by my own reading of the same code and of the two logs:** the tied-table derivation is inside the
`load_export` row (`load.rs:230`, `trained_block.rs:922, 1111`) and hashes the checkpoint and the tables with the
`sha2` crate, 10,921,563,728 B in all; six whole-block checks a block; the resident checker's 52 digests and 78
checks a request; every row cited from the two logs. The borrowed figures are what their sentences say: A21's 0.51
and 2.31 GB/s are of one 67,108,864-byte word; A20's 114.8 ms is one BLAKE3 pass on one thread, copies included, of
a block with the same 243,277,824 padded bytes; A26's are per category, three at once on 3 x 4 threads, 7.19 to 7.50
s and 5.93 to 6.18 s with verify-once (the handoff writes the midpoints, 7.3 and 6.1).

**Corrected.**
1. **Five block digests a block, not three.** `ExportTokenBlocks::block` digests each reloaded block and compares it
   with the digest pass's (`load.rs:294`) before `stage_block_is_the_statements` digests it again
   (`classify_run.rs:82`), and `digest()` keeps nothing (`private_block.rs:972-976`). So A 1, B 2, C 2: 130 digests
   and 31.63 GB through BLAKE3 over 26 blocks, where the handoff has 78 and 18.98 GB. The resident count is not
   affected (nothing is reloaded there).
2. **The handoff's bottom-up split moves with it** (its assumed check cost and borrowed rates unchanged): a reload is
   210 or 185 ms instead of 324 or 299, the layers in pass A 12.5 or 11.8 s instead of 15.5 or 14.8, and the tied
   remainder 25.4 to 26.0 s instead of 22.4 to 23.1 s. The two routes are then 3 to 5 s apart instead of 6 to 8.

**Added: the installed binary's `sha2` path runs at the software rate [MEASURED row, DERIVED rate].** The "tied
classifier tables" row is one stream of the 805,306,368-byte embedding file through `sha2`
(`classify_tied.rs:523`, `classify_cli.rs:380`, `load.rs:135`). It took 1.660 s in both runs, at one thread and at
the default pool: 0.485 GB/s. That is a lower bound for the hash rate (the row also copies the bytes into words); it
fits A21's software figure and is a fifth of the instruction figure, at which the hashing would be 0.35 s. The build
files of the head say the same: `hashline/Cargo.toml:36` is `sha2 = "0.10"` with no feature, the lock file has sha2
0.10.9 and no `sha2-asm`, and the crate selects its Arm path only under the feature `asm` (its `sha256.rs:19`).
This answers the handoff's "not verified" for the pinned binary as far as a log can.

**What stays an estimate.** The split of the 37.9 s: 21.4 s is a floor from the byte count and A21's rate; the
bottom-up route gives 25 to 26 s, the two-log route 29 to 30 s. There is one run at each pool size, the smoke ran
first, and the file-cache state of neither run is recorded, so the 6.85 s between them is not a clean effect of the
thread count; I state no cause beyond the code count. The one-thread digest time of the installed binary is not
measured (A20's figure is the one-pass form on another build). Tests T-E1 and T-E2 are not scheduled.

**What it means.** For a first-time check of one receipt with the standalone command, the tied pass is the largest
single item and is the same for every receipt; running its hashes on the SHA instructions (queue item 118) would
change the checker only and no receipt byte. For the app's resident checker none of pass A and no reload occurs per
request; what repeats there is two digests and three checks a block, and the switch `HL_A26_VERIFY_ONCE` (off,
waiting for a ruling) removes one round of them: A26 measured 39 to 60 ms a block per category at 3 x 4 threads.
