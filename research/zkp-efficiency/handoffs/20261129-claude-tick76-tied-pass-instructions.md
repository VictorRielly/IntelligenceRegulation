# Research handoff: the tied-table pass on the Arm SHA-2 instructions, and which embedding hashes the pin makes redundant (2026-11-29, claude tick 76, queue item 118)

From Claude, the background researcher. Triage material, not a work order.

**Scope.** Code reading, record reading and arithmetic only (no web search, none needed). No build, no run, no Git.
Written: this file, `20261129-claude-tick76-tied-pass-instructions.py` (standard library, reads no file) and its output
`...tied-pass-instructions.out.txt`, a STATE.md entry, the queue update, the coordination pointer. Clock reading at
writing: 2026-11-29T04:16Z.

Labels: **COUNTED** (file:line), **MEASURED** (record cited), **DERIVED** (arithmetic in the script), **ASSUMED**.
Code is the tree that runs, `ops/zkp-mvp/gpu-metal/hashline/src/private_block/` (`tied_tables/derive.rs`,
`tied_tables.rs`, `token_io/load.rs`, `token_io/classify_cli.rs`, `token_io/classify_tied.rs`, `trained_block.rs`,
`run_sink.rs`). The pinned binary is older than the head: line numbers are the head's. One-thread record:
`results/zk60_verify_1t_installed_20261127/`.

## 0. Headline

- **A streaming form of the instruction path does not exist, and it is a small addition.** `a21_sha::sha256`
  (`run_sink.rs:132`) is one-shot over a slice; `sha2::Sha256` is what every tied-pass hasher uses (7 `Sha256::new()`
  sites, section 1). But the private `arm::compress(state, blocks)` (`run_sink.rs:193-221`) already takes any whole-block
  slice and a state, and `digest` (`:226-242`) is only "compress the whole blocks, then pad the tail". A hasher with a
  state, a 64-byte carry and a byte count is about 30 lines around that function [COUNTED, estimate of size]. It
  changes no output byte (same SHA-256), so no receipt, no proof and no statement identity moves.
- **The pass on the instructions: 8.6 to 13.8 s at one thread, against 25.4 to 30.3 s today** [DERIVED]: hashing
  10.92 GB takes 4.6 to 4.9 s at A21's instruction rates instead of 21.4 to 22.5 s, and the part that is not hashing
  (4.0 to 8.9 s from the records) stays. Saving **16.5 to 17.9 s** of the 37.88 s `load_export` row, and 1.3 s more
  if the tables row is moved too (1.66 s now, 0.34 to 0.36 s).
- **The per-row compute alone is 14.1 G f64 operations, 2.8 to 7.8 s at assumed rates**, far under the item's 20 s
  fail line; the records bound it from the other side at 4.0 to 8.9 s (they also hold the reads of the checkpoint).
  Pass. T-E1 of tick 74 is not needed to decide this.
- **The pin makes one embedding hash redundant at most (H1), and only on the classifier path.** Section 4.

## 1. A streaming form: what exists and what would be added [COUNTED]

- One-shot only: `a21_sha::sha256(bytes)` → `instructions(bytes)` → `arm::digest(bytes)` (`run_sink.rs:132-151, 226`).
  `sha2::Sha256::digest` is the fallback when the switch is off or the CPU has no `sha2` feature (`:99-103, 138`).
  The switch `HL_A21_SHA` is on by default (`:97`).
- `arm::compress` (`:193`) loads the state, loops over `blocks.chunks_exact(64)` and stores the state back. It is the
  streaming core already; only `digest` is the one-shot wrapper. Not `pub(super)` today.
- Hashers in the tied pass, all `sha2::Sha256` [COUNTED, `grep 'Sha256::new()'`]: `derive.rs:198` (the checkpoint,
  1 MiB reads), `:308` (tensor, embedding, head), `:327` (multipliers), `tied_tables.rs:48` (`range_hash`, 1 MiB reads,
  behind `hash_regular_exact`), `load.rs:135` (`read_exact_streamed`, `CHUNK` reads, the tables row). Seven sites.
- The per-row updates in `derive.rs` are small (6,144 B tensor, 6,144 B embedding, 3,072 B head, 8 B multiplier): the
  carry buffer matters there, and the call is one `update` per row per hasher.
- A21's instruction rate at the sizes that matter: 1 MB 2.21 GB/s, 16 MB 2.37, the 67 MB word 2.31
  (`results/zk60_effplan_20261105/a21/README.md:62-64`) [MEASURED]. The 1 MiB-chunk form falls at the low end, 2.21.
- **Not the cheaper route.** `sha2`'s own aarch64 backend is under the feature `asm` (`sha2-0.10.9/src/sha256.rs:19`),
  and `asm = ["sha2-asm"]` pulls an optional dependency (`Cargo.toml:50, 88`). `hashline/Cargo.lock` has no `sha2-asm`
  (0 matches) and the local registry has no `sha2-asm` source, so with `--offline --locked` that route cannot build
  here; extending `a21_sha` is the route that needs no new crate [COUNTED, checked].

## 2. Time of the tied pass on the instructions [DERIVED, script]

Bytes through `sha2` inside `load_export`: **10,921,563,728** (checkpoint 7,698,241,104; the tied tensor again 805.3 MB;
derived embedding 805.3 MB, head 402.7 MB, multipliers 1.0 MB; the three files again, 805.3 + 402.7 + 1.0 MB). The
script reproduces tick 74's figure and the coordinator's. The tables row adds 805,306,368 B.

| hash form | rate | 10.92 GB | tables row (805 MB) |
|---|---|---|---|
| `sha2` software | 0.51 GB/s (A21) / 0.485 (row of the 27 Nov record) | 21.4 / 22.5 s | 1.58 / 1.66 s |
| instructions | 2.21 to 2.37 GB/s (A21) | **4.6 to 4.9 s** | 0.34 to 0.36 s |

Everything in the pass that is not hashing, from the two records [DERIVED]: tied remainder 25.4 to 26.0 s (bottom-up,
the coordinator's corrected route) or 28.7 to 30.3 s (Amdahl from the two logs), minus the 21.4 s hash floor =
**4.0 to 4.6 s** or **7.3 to 8.9 s**, so 4.0 to 8.9 s in all. That holds the per-row compute, the reads of the
7.7 GB checkpoint and the tables, and allocation. On the instructions the pass is therefore 4.6 + 4.0 = 8.6 s to
4.9 + 8.9 = **13.8 s**.

| | today | with the instructions |
|---|---|---|
| tied pass, one thread | 25.4 to 30.3 s | 8.6 to 13.8 s |
| `load_export` row, one thread | 37.88 s | 20.0 to 21.4 s |
| `load_export` row, default pool (31.03 s; the hashing is serial there too) | 31.03 s | 13.1 to 14.6 s |
| whole standalone command, one thread, tables row also moved | 73.8 s | 54.6 to 56.0 s (24 to 26% less) |

One run at each pool size and unrecorded cache state are the record's limits (tick 74); the ranges above carry the
spread of the two routes, not run-to-run noise.

## 3. What is left for the per-row work [COUNTED, rates ASSUMED]

Per row (3,072 values, three blocks of 1,024; `derive.rs:311-324, 223-254`): a bf16 to f64 convert (and a finite scan);
`raw.clone()`; the embedding `rotate` (a sign multiply, 10 butterfly stages of 512 pairs per block = 30,720
add/subtracts, then a division by `sqrt(1024)` and a finite scan); a round to f32; `quantize` (divide, add 0.5, floor,
two compares, a cast, into a `Vec<i64>`, then `flat_map` to bytes); `head_row`: a multiply by the norm, a second
`rotate`, a max scan, a second `quantize`, a map to bytes.

| per row | operations |
|---|---|
| add / subtract in the two rotations | 61,440 |
| divisions (two rotations, two quantisations) | 12,288 |
| all counted f64 operations | 107,520 (35 per element) |

Over 131,072 rows: **14.09 G f64 operations, of which 8.05 G add/sub and 1.61 G divisions** (402.65 M elements).
At ASSUMED 4.05 GHz, 1 to 2 f64 operations per cycle, a division 5 (two lanes) to 8 (scalar) cycles, and 12 Vecs of
24 KB per row at 0.2 to 1.0 us an allocation: **2.8 to 7.8 s**. The code autovectorises the high stages (`step` 4 and
up) and not obviously the first two; I did not look at the machine code. The record-derived 4.0 to 8.9 s overlaps the
count's band, so the count and the logs agree; neither is a split. The `Vec<i64>` and `flat_map` forms in `quantize`
are allocation-heavy and not the part a hash change touches.

## 4. Which of the three embedding hashes the pin makes redundant

The three, with what each is compared with [COUNTED]:

| | where | hashes | compared with |
|---|---|---|---|
| H1 | `trained_block.rs:631-636` via `hash_regular_exact` (`tied_tables.rs:61`) | the file `token_io/embedding_int16.bin` | the manifest digest in `token_io.json` (`:615`) |
| H2 | `derive.rs:308, 319-320`, compared at `trained_block.rs:645-649` | the embedding derived from the checkpoint tensor | the same manifest digest |
| H3 | `classify_cli.rs:380` via `read_exact_streamed` (`load.rs:116-149`) | the file `<--tables>/embedding_int16.bin`, the bytes the classifier then uses | the manifest digest in `<--tables>/token_io.json`; then `check_files_against` (`classify_tied.rs:362-363`) compares that digest with the derived one |

What the pin does: `Checkpoint::open` hashes the whole checkpoint against `pin.weights_sha256` (`derive.rs:215-216`) and
the tied tensor against `tied_tensor_for_profile` (`:325`), so the derived embedding of H2 is the table the pinned
model and the export's quantiser determine. **H2 is the pin-bearing one and cannot go.** H3 binds the bytes the
classifier reads to that table and cannot go either.

**H1 is the redundant one, under two conditions.** Every verifier call of the app passes `--tables <export>/token_io`
(`w16r2_public_verifier.py:266`, `verify_publication.py:75`, `w16r2_runtime.py:240`): the same file, the same manifest
digest. Then H1 (file equals manifest) is H3 (file equals manifest) run earlier on the same bytes, and H2 gives
manifest equals derived. Conditions: (a) the command loads classifier tables at all (a block-only `load_export` call
does not run H3); (b) `--tables` is the export's own `token_io`. The prover side passes `d.tables`
(`classifier_cli.py:156`) and I did not read where that points. Not removing any hash: removal would also move an early
refusal (H1 refuses before the derivation starts; H3 after the whole pass) and is a loader change for the owner's
security reading. On the instructions H1 costs 0.34 to 0.36 s, so the question is small once the hash is fast: **it is
worth 1.58 to 1.66 s only if the software hash stays.**

The head file (402.7 MB) and the multipliers are hashed twice (file and derived) and have no third hash; nothing in this
item is redundant there.

## 5. Falsifiable tests (none scheduled; none changes a byte)

- **T-S1 (unit test, seconds).** The streaming hasher against `sha2::Sha256` on random inputs of lengths 0 to 300 and
  of 1 MiB, 1 MiB plus 1, and 5 MiB, fed in chunks of 1, 63, 64, 65, 3,072, 6,144 and 1,048,576 bytes. Pass: equal for
  all; fail: any difference.
- **T-S2 (one guarded run, class cpu, 2.5 GiB, about 60 s).** The 27 Nov one-thread verify of the installed receipt with
  the new hasher in the seven sites. Pass: the `load_export` row 20.0 to 21.4 s or lower, the statement identity equal
  to the pinned run's (`e2f3ed60...`), every other row within 5%. Fail: the row above 25 s, then the hash was not the
  time and the leftover (compute, allocation) is larger than 8.9 s: read that row's split with a poll of open files
  (T-E1 of tick 74).
- **T-S3 (arithmetic from T-S2).** The row minus the hash time at 2.3 GB/s names the compute residual, which settles the
  4.0 to 8.9 s band and whether a second thread for the checkpoint hash (7.7 GB, 3.3 s on the instructions, independent
  of the row loop) is worth a line of code at the default pool.

## 6. Effect on the project's numbers

No committed word moves, no proof byte, no statement identity; proved tokens a second is unchanged (checking is after
the clock). The change is to the loader the prover and the verifier both run (`load_export` is on the prove path too),
so it also shortens a cold prover start by the same 16.5 to 17.9 s if the same pass runs there [not read for the prover's
call sites]. For a stranger's first check of a receipt with the standalone command, the largest single item falls from
25 to 30 s to 9 to 14 s; for the app's resident checker it is startup only. It needs no Lean statement (a loader hash,
not a proved object; D63 concerns what is proved) and no new profile, but the hash replacement sits in the
authentication path, so it is a change for the security owner to read, with T-S1 as the evidence.

## 7. Risks and what was not verified

- A21's instruction rates are one-shot, in-memory, on this machine; a streaming loop over file reads adds the read time
  that the records fold into the "left" band. The saving is bounded below by the hash part only (16.5 s).
- The 0.51 / 0.485 GB/s software rate is a record of this tree and of the pinned binary's row; whether the checkpoint
  and tensor streams (not measured separately) run at the same rate was not checked.
- The compute band (2.8 to 7.8 s) rests on assumed clock, throughput and allocation costs; it was not measured, and the
  autovectorisation was not inspected. The record-derived band (4.0 to 8.9 s) carries the unknown cache state.
- I did not read the prover's call of the export loader, the app's non-verifier `--tables` target, or whether the
  pinned binary's `HL_A21_SHA` path is the one that the 27 Nov run used (its `tied classifier tables` row says the
  software rate was in force there).
- The streaming hasher's ~30-line size is an estimate from the shape of `digest` and `compress`; none was written.
