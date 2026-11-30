# Research handoff: which corpus the by-value check of the public tables covers, and whether the installed block has one (2026-11-30, claude tick 81, queue item 122)

From the Claude background researcher. Reading only: no build, no run (Lean or prover), no web search, no Git write. Clock at writing 2026-11-30T12:15Z.
Triage material, not a work order: a table-free verifier needs the owner's ruling, the security reading and Lean.

**Question.** `BlockHostExportCheck.lean` (W16R2 rung receipt) and `BlockR13HostExportCheck.lean` compare host tables with `pubsW16` / `pubsR13` on exports of
2026-11-10. For the installed block (`W16R2_SHIELD_T128_H24`, export_u1): does a corpus exist, which tables does it carry (pad entries of gamma, mask, rope, group
column, F support), and was the check re-run after the Rust tables last changed? Pass: a yes or no per class for the installed profile with the date of the last run.
Fail: no corpus at the installed profile, then a table-free verifier needs a new export before any equation.

**Read** (full text of the parts named): `ZK60_LEAN_L47_BLOCK_LOOKUP_R13_20261110.md`, `ZK60_LEAN_L49_BLOCK_R13_20261110.md`, `results/zk60_lean_l49_20261110/`
(`pub_iter5_note.txt`, `pub_iter5.log` tail, `pub_shield_short.txt` by a small script, the artifact directory listing), `results/zk60_lean_l63_20261116/INST_CONSTANTS_20261121.md`
(rows 16, 25) and the `BlockR13HostExportCheck` lines of `check_merge42.log`, `results/zk60_claude_review_20261116/W16R2_PUBLIC_TABLES_READ_20261127.md` (all), the headers of
`BlockDefineW16Shield.lean`, `lean_l13/l17/l47/l49_export_tests.rs` (profile lists by `grep`), and `git log` / `git log -L` on `argument.rs`, `argument_accuracy.rs`,
`accuracy_act.rs`, `pad.rs`. Not read: the Lean checkers' bodies, `restU1`, the 2026-11-24 to 11-29 diffs of `argument.rs` beyond the function ranges named.

## 1. Result

**Fail on the letter: no corpus of table values exists at the installed profile.** Every export test that writes table values runs at another profile, COUNTED:
`lean_l47_export_tests.rs:284, 296, 307` (W16R2 rung, R13 rung), `lean_l49_export_tests.rs:265, 274, 314` (R13 rung; R13 Shieldstral shape for `supp(Dom::L)` only; one block of the R13
Shieldstral export). `W16R2_SHIELD_T128_H24` appears only in `lean_l13_export_tests.rs:120` (layout facts: zero-rule planes, widths, families) and `lean_l17_export_tests.rs:954` (shape line, slot schedule,
counts, lookups per position). Those two exports fix shape facts, not a table entry.

What exists, by profile (the by-value check; CHECKED in the lanes' wording):

| corpus | profile | checks | negative controls | status |
|---|---|---|---|---|
| L47 host tables, full / short | `W16R2_RUNG_H24` | 156 / 94, 0 failed | 37 of 37 / 20 of 20 | 2026-11-10 |
| L49 host tables, full / short | `R13_RUNG_H24` | 170 / 106, 0 failed | 43 of 43 / 25 of 25 | 2026-11-10 |
| L49 host tables, short | `R13_SHIELD_T128_H24`, layer 0 (`native_low_h24_t128`) | 210, 0 failed (14 fold tables skipped: weights not in the short corpus) | 27 of 27 (606 s) | 2026-11-10 (`pub_iter5.log`); replayed by L63's merge check on the same file, `check_merge42.log:442-443`, 2026-11-22 |
| L49 host tables, full | `R13_SHIELD_T128_H24`, layer 0 | none: the run was stopped by SIGTERM after about 25 min, no result printed (`pub_iter5_note.txt`) | | the 68,006,506 B corpus is outside the repository |

So **the closest by-value evidence for the installed shape is the R13 Shieldstral layer 0 short corpus, a different profile and a different export** (`native_low_h24_t128`; the installed
app uses `export_u1`, A29-uniform). The L63 replay of 2026-11-22 re-ran the Lean side on the 2026-11-10 file; it is not a new export from the current Rust.

**What links the installed block's tables to Lean is a source read, not a run:** `W16R2_PUBLIC_TABLES_READ_20261127.md` (independent, read-only). Part 1: 31 laws of `W16Pub`, 31 MATCH (six vacuous);
Part 2: 23 rows of how `Tab.pubsU1` hands tables to slots, 19 MATCH, 3 CARRIED (TAB value columns, TAB gates, tuple packing), 1 NOT DETERMINED (whether the code pins the activation-group count to the layer's
registered value); Part 3: 24 of 25 laws ENFORCED by a refusal in the code, 1 NOT DETERMINED (same count). Slots 21 and 22 not read. The statement `block_knowledge_w16r2_shieldU1` is generic in `B : W16Pub`
with those laws (read finding 3); `pubsU1 = pubsR13 c0 Pb Lay B (restU1 Pb nG)` (`BlockW16U1TabBase.lean:90-92`), so the host-table half of the installed model is the same function the R13 corpus checks, and
only `restU1` (slots 3, 19, 20) is installed-specific.

## 2. Per class, installed profile (pad entries; DERIVED from the shape and the read, COUNTED where cited)

Installed shape: tokens 128 = `t_pad`, head slots 32 = `h_pad` (all true heads), width 3,072 in 4,096, hidden 9,216 in 16,384 (read section 1.0; `SHAPE` line of `pub_shield_short.txt`).

| class | pad entries at the installed shape | by-value corpus at the installed profile | nearest evidence |
|---|---|---|---|
| causal mask (4, 17) | none: tokens and slots are onto, cube 2^19 = 128 x 128 x 32 | no | read row 16 (MATCH); `causal_mask_at` unchanged since 2026-10-31 (`git log -L`) |
| rope cos, sin (15, 16) | none: Q cube 2^19 and Kv cube 2^17 are all live | no | read rows 12 to 15; `rope_tables_at` unchanged since 2026-10-31 |
| gamma_a, gamma_m (14) | 1,024 of every 4,096 (index 3,072 to 4,095) | no | read rows 10, 11 (value `gamma[x % d_pad]`); the R13 layer 0 short corpus holds 4,096 entries with the 1,024 tail all zero (script over `GAMA`, `GAMM` lines: 0 nonzero past 3,072) |
| support of D (0, 1, 14) | 1,024 of every 4,096 | no | read row 2 (closed form `NotAllOne` bits 10, 11, 1 iff `x % 4096 < 3072`) |
| group column (18) | 7,168 of every 16,384 (zero past 9,216) | no | read row 17 (`accuracy_act.rs:33-41`); the Lean pad theorem `shdP_w16Pub_grpCol_pad` is on the concrete record only |
| support of F (18) | 7,168 of every 16,384 | no | read row 7 (`support_indicator`, 1 at `j < 9216`); R13 corpus by fingerprint |
| L support, Tab supports (3, 19, 20) | the gate tables (`x / 128 < 9`, `x < nG x 4096`, 7 narrow supports) | no | read rows 4, 19 to 22, three of them CARRIED, the group-count link NOT DETERMINED |

So: **yes (a corpus) for no class at the installed profile**; **no pad entry exists for mask and rope** at this shape, so for them the by-value question is moot; for the other five classes the pad entries
are seen by value only in the R13 layer 0 short corpus (fingerprint over all entries plus first and last 64, `l47` convention), never in the installed block's own export.

## 3. Re-run after the Rust tables last changed?

No export has been re-run since 2026-11-10; the Lean side was replayed on the old file on 2026-11-22. What the Rust side did since, COUNTED from `git log`:
- `pad.rs`: last change 2026-11-04 (`7670cbb10`), before the corpus. Unchanged since.
- `argument.rs`: 2026-11-23 (`4d84705d9`, `67facf460`, opt-in `HL_HOST_FAST` / `_W2`), 2026-11-24 (`9f70ff137`), 2026-11-25 (two commits, Metal recovery and a test guard), 2026-11-29 (`806a0d641`, `a865af8d4`, `26575600d`, candidate profiles).
- `argument_accuracy.rs`: 2026-11-23 (`67facf460`: table slots take `pts`, gamma through `repeat_vals`, the group column through `group_col`, the mask through `causal_mask`).
- `accuracy_act.rs`: 2026-11-23 (a prover helper `write_helpers_from_inv`, lookup helpers, not a public table).

The installed app sets `HL_HOST_FAST=1` (`apps/proven-media/deploy.json:248`), so the **prover** now builds mask, gamma, group column and the supports from compact `PubGen` descriptors that the GPU expands
(`argument.rs:80-90`, `pub_gen_prove = prove_side && host_fast_on()`, `:4219`). On the verifier path the code keeps the materialized vectors: `repeat_vals` and `group_col` take the old branch when `pub_gen_on` is false
(`argument.rs:2530-2560`), the gamma vector is the same `vals[x % len]` read as before (the slice `[..d_pad]` equals the old `i % d_pad` when the vector has `d_pad` entries, not checked for export_u1), and the
mask and rope generators have no change in their history since 2026-10-31. **Nothing compares the `PubGen` descriptors with the vectors** (the 2026-11-27 read did not read them either, finding 7), so no check at any
profile covers the tables the prover now actually commits to against the model; byte-identity gates of the speed lanes cover that by receipt bytes, not by table.

## 4. Honest effect, test, risks

Committed words per request: 0. Proved tokens a second: 0. This prices tick 77's verifier lever (about 46 to 50 ms a block, one thread, [DERIVED, tick 77]) in evidence terms: a formula-evaluating verifier
would be checked against the model by one equation per class (tick 79) and by a table corpus, and the second does not exist at the installed profile.

Falsifiable test, CPU only, not scheduled: **T-X1.** Run a new test beside `lean_l49_export_a_shieldstral_block` at `W16R2_SHIELD_T128_H24` on one layer of `export_u1`, writing the tables of slots 0 to 4 and 14 to 20 in the
short and full formats; the L49 section 5.3 estimate for the R13 equivalent is 64 GiB and 2 hours through the guard, and the full check with controls was estimated 45 to 90 minutes, 7.7 GiB (`pub_iter5_note.txt`). Pass: the
`BlockR13HostExportCheck` host half and a new `restU1` comparator report 0 failed, including the pad tails of gamma, D, group column and F, and the activation-group count equals the layer's `nG`; fail: any mismatch, or the
export cannot be produced at the installed profile (the queue's note after tick 28 says the W16R2 Shieldstral block has no test run identity in `W16_TEST_RUN_PROFILES`, which blocked a stream test, not necessarily this export; not checked).

Risks and not verified: whether `export_u1` pads gamma with zero as the R13 export does (the loader's padding was not traced); the 2026-11-24 to 11-29 diffs beyond the functions named; whether the full R13 Shieldstral corpus
would pass (never completed); whether a layer other than layer 0 differs; that the per-class "no pad entry" at mask and rope rests on tokens and slots being onto, read from the shape line and the 2026-11-27 read, not
from a run. The replay of 2026-11-22 shows the checker still elaborates and passes on the old file, not that the code still produces it.
