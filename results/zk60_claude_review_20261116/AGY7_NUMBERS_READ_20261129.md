# AGY7 independent reading, scope A: the numbers against the code (2026-11-29)

Branch agy/lean-w16r2-shield-honest at 3618e81dd, files read as text; Rust read only under ops/zkp-mvp/gpu-metal/hashline/src. No Lean compile was run. Line numbers are those of the branch's files and of the current Rust.

## Verdicts

1. Zero-knowledge accounting (112 trees, L, N, tr, pts, Q, the final inequality): **stands with a limit.**
2. Refusal-cover counts, run totals, bad-challenge set: **stands with a limit.**
3. Concrete constants of the top theorem (34, 32, 32, 34, 38, 14, 768, 26, 28): **stands.**
4. Hooks: **stands with a limit.**
5. Literals that could be R13's carried over: **stands** (none found wrong on the sample).

## Findings, most serious first

F1 (limit, item 1). The per-segment transcript point counts (the branch's HonestShieldU1ZKBase.lean 79, 130-131: header 7, IN-C 605, block 6,954, OUT-C 803) and the segment lengths (HonestShieldU1ZKFixedSegs.lean 48-53) are typed literals. They are checked against the Lean fixed-schedule program (HonestShieldU1ZKFixedProg.lean 1319-1337, 1394-1421, 1588-1600: PtLE, QLE, KCount), not against the Rust transcript. I checked two of them against the code's structure only: OUT-C rises from R13's 797 (main tree HonestShieldZKProg.lean 1419) to 803, which equals the extra column-sampling squeezes of one opening at Q = 280 instead of 256 ((280+3)/4 - (256+3)/4 = 70 - 64 = 6, HonestShieldU1ZKFixedProg.lean 1653-1654), and OUT-C does open the last boundary at the block geometry (stage_out_c.rs 721-725); IN-C stays at 605, and IN-C opens no Q = 280 commitment (stage_in_c.rs 467-482: A, H, the token endpoint). No count of the Rust transcript's squeezes was compared. What would settle it: a capture of one W16R2 classifier run's squeeze count per segment.

F2 (limit, item 4). The boundary hook passed to the verifier, shdP_bndCheckPure (main tree HonestShieldBlockArith.lean 2146-2150), runs the claim audit (rows 38, site rows 32-35, proximity row 36) and the group count (2), but not the challenge refusals that Rust's boundary::check_opening runs (boundary.rs 287-288 calls protocol::check_opening, protocol.rs 327-337, whose check_opening_challenges at 312-322 refuses a zero group coefficient or dependent proximity coefficients). The branch puts that check on the honest prover's side instead (HonestShieldU1Hooks.lean 137-155, checkOpeningExec with shdP_bndOpenGeom inside shdU1_blkSegP_zkGuarded). The Lean verifier therefore accepts a little more than Rust's on boundary openings; this does not weaken soundness of the Lean verifier, but the hook is not a full model of the Rust check.

F3 (limit, item 4). shdPreA (main tree HonestShieldHooks.lean 66-76) reads tierOk, nttOk, wholeRunBits and nBlocks as fields of the header; Rust computes them (classify_run.rs 880 tier.check, 881-883 floor from st.whole_run(), 884-886 block and segment counts, 887 fits_the_ntt_tables, 889 check_tables). In the top theorem wholeRunBits is a free argument with only policy.minWholeRunBits <= wholeRunBits assumed (HonestShieldU1ZKProgInst.lean 109). The hook comments cite classify_run.rs 340-350 and 366-374; in the current file the checks are at 879-889 and 902-910. All these hooks are R13's, reused unchanged.

F4 (limit, item 2). A site family indexed by a count larger than the true one still proves (unused indices are padded with shdP_emptySite), so blkU1SegCount = (3, 828, 23, 25, 16, 1, 0) is shown to be enough, not shown exact. The completeness bound is derived over R13's envelope shdP_siteCount (main tree RunShieldOpenShell.lean 537-545, 583-604), so an over-count costs nothing and an under-count would fail the build.

F5 (item 1, the counts agree). The 112 trees are typed as 1 + 4 + 79 + 28 (HonestShieldU1ZKBase.lean 61-65); L = 2,770,944 and N = 2,770,832 are then computed by norm_num inside shdU1_zkProg_counts (90-111), as are tr = 182,277 <= 2^20, pts = 5,724,053 <= 6,590,352 and Q = 8,494,999. My recount from the Rust agrees with every tree and depth:
- the classifier's whole-run counter lists, per run, stage IN-C and OUT-C (A, H, M), one token endpoint, the 26 blocks (A, H, M) and the 27 boundaries: 6 + 1 + 78 + 27 = 112 openings, one per tree (classify.rs 1380-1392, run.rs 120-134);
- token endpoint 2^8 at rate 1/8, depth 11; stage 2^12 at rate 1/4, depth 14, Q = 256 (token_io.rs 190, tier R1_MVP); block and boundary 2^14 at rate 1/2, depth 15, Q = 280 (w16r2_tests.rs 208, 227-228; classify.rs 1691 builds the boundary at the block profile's endpoint geometry); mask M 4096 positions, depth 12, Q = 256 (zk.rs 690-692).
- The 84 opening instances of the author are the non-mask openings: 79 at Q = 280 (26 A + 26 H + 27 boundaries, which is Rust's 3L + 1 at L = 26, run.rs 146) and 5 at Q = 256 (endpoint, IN-C A/H, OUT-C A/H). The 28 mask openings use Q = 256. The Lean split (HonestShieldU1ZKBase.lean 314-346: boundary and block A/H at Q 280, R13's stage and endpoint specs at 256) agrees.
- Row counts agree with the Rust's list of the seven installed W16R2 classifier commitment shapes (w16r2_tests.rs 4038-4045: A 2504, H 2606, B 38 at 2^14 Q 280; 76, 41, 38 at 2^12 Q 256; 6 at 2^8 Q 256) and HonestShieldU1ZKBase.lean 350-363.

F6 (item 1, the final inequality). shdU1RunErrRes q R' <= εzkTarget q R' for q, R' <= 2^64 is proved (HonestShieldU1ZKBase.lean 289-291) through shdU1RunErrRes_le_r13 (261-282, term by term, the U1 L, N, pts below R13's 5,359,616, 5,359,504, 11,767,696) and R13's proved shdRunErrRes_hzk (main tree HonestShieldZKBase.lean 150-152). The target is εzkTarget q R = q * 2^-128 + R * 2^-120 (main tree Statements.lean 288-289). The rate definitions type L, N, T and 6,590,352 as literals (HonestShieldU1ZKBase.lean 235-253), but shdU1_hrδp and its four siblings (899-977) rewrite with shdU1_num_T/L/N (894-896), so a mismatch would not build. It is used, not assumed, at HonestShieldU1Top.lean 1076 and 1248.

F7 (item 2). Arithmetic: inc (3, 20, 4, 4, 8, 13, 0) and outc (3, 175, 8, 8, 23, 1, 0) are R13's (main tree HonestShieldSegRefusal.lean 60-69); inc + 26 * blk + outc gives 84, 21,723, 610, 662, 447, 40, 0, which I recomputed; proved by decide (the branch's HonestShieldU1SegRefusal.lean 85-95). Components: kind 0, dependent proximity pairs of the A, H and boundary openings; kind 1, zero opening draws plus collision pairs, 828 = (111 + 1 + 630) + (45 + 1 + 36) + (2 + 1 + 1); kind 2, 23 slots; kind 3, 25 extension rounds; kind 4, 16 nonzero checks; kind 5, one LogUp alpha; kind 6, none. 630, 36 and 1 are C(36,2), C(9,2), C(2,2), derived by strictPairs_length (HonestShieldU1RunRefusal.lean 296-307) from the group counts 36, 9, 2, which equal Rust's a_groups (tzc + 27, shape.rs 2806-2828), h_groups (9, shape.rs 2832-2835) and the boundary's 2 sites (boundary.rs 288). 111 A claims and 45 H claims (44 sites plus the LogUp sum claim) are proved in the main tree (RunBlkU1Spec.lean 829-838). 23 slots agree with layout.rs 976. The bad-alpha set bound 127,736 is proved from the table lengths (HonestShieldU1SegRefusal.lean 621-626) and <= 2^17 by norm_num (1390).

F8 (item 3). Each constant found in the code:
- 34 and 32 (ioIn, ioOut of shdU1_Pk0): block k's incoming claim takes boundary site 1 and its outgoing claim site 0 (classify.rs 1776-1778, boundary.rs 202-207: data rows + 2 * site); boundary data rows are t_pad * d_pad / 2^14 = 128 * 4096 / 16384 = 32 (shape.rs 301 width 3072, 1036; boundary.rs 181-183). So 34 and 32.
- 32 to shdP_incV: IN-C writes B_0 at site 0 (classify.rs 1752; stage_in_c.rs 453).
- 34 to shdU1_outcV: OUT-C reads the last boundary at site 1 (classify.rs 1789).
- 38 and 14 passed as fun _ => 38 and fun _ => 14 are the boundary's rows (32 + 2 * 2 + 2, boundary.rs 186-188) and row log size (endpoint_log_n 14, w16r2_tests.rs 208); the brief's "block profile's row count" is a misreading, they are boundary values. shdU1_bndOpen uses pcsAt tag 14 1 280 (main tree RunBlkU1Spec.lean 1072-1074), the W16R2 rate and Q.
- 768 is the input commitment's opening radius e (main tree RunShapeProtocol.lean 82-92): the token endpoint code of length 2048 with message 256 + 256 has unique-decoding radius (2048 - 512) / 2 = 768; the endpoint is unchanged between R13 and W16R2.
- 26 is the block count, 28 the segment count (26 + 2).
All of these equal R13's values (main tree HonestShieldHooks.lean 213-235), and for each the W16R2 code gives the same number, so none is a wrong carry-over.

F9 (item 4, per hook).
- shdPreA: tier, NTT fit, floor, block count, table binding; Rust classify_run.rs 879-889 (see F3).
- shdPreB: every block digest equals the registered one before the header; Rust 902-910.
- shdCheck0: block index < 26 and its digest; Rust stage_block_is_the_statements (classify_run.rs 80, called at 945).
- shdDigest: a projection, no check.
- shdU1_segPaths: path depths A 15, H 15, M 12, B 15 (HonestShieldU1BlockBase.lean 170-174); Rust segment_paths_are_the_tree_depth (hash_domain.rs 735-746, called at classify_run.rs 952), which also checks an out_open when present; the Lean does not, and a classifier block has none (not checked further).
- shdP_bndCheckPure: see F2.
- checkField shdU1_blkOpenGeom: audit, group count and challenge refusals for A (2504 rows, 36 groups) and H (2606 rows, 9 groups, U pair 2514/2515); Rust protocol::check_opening (protocol.rs 327-337, called at 4243 and 4258).
- ShdPolicy: Rust VerifierPolicy.min_whole_run_bits.
- ShdRegTables: Rust st.check_tables (classify_run.rs 889).
None accepts everything. The block record's preChecks := .ok () (main tree BlockW16U1Cover.lean 100) is untouched: shdU1_Pk0 still builds every block from covParamsW16. The run-level hooks sit beside it in classifyRunV; they do not replace it.

F10 (item 5). A script listed every number above 9 in the definitions and theorem statements of the five files (189 lines of output, kept in my scratch directory). The profile-like values (2504, 2606, 2280, 2514, 2516, 2502, 2604, 111, 44, 45, 280, 15, 12, 38, 36, 630, 127,736, 131,072, 6,954, 803) agree with the main tree's RunBlkU1Spec.lean (258-271, 829-838, 940, 1072-1074) or with the Rust as above. R13's 4577, 4390, 4283, 4280 and depth 16 do not occur in the five files.

## Not covered

- Whether the Lean fixed program equals the honest prover's run (hprog), and the visibility and coin arguments: other scopes.
- The Rust transcript's squeeze and point counts per segment (F1).
- The Rust layout's exact placement of H's U pair and site rows (2514-2603) and of A's site rows (2280-2501): only the totals were compared.
- The proofs of shdU1_runUsedCount_le, blkU1SegSite_k_delta and the cover theorems were read at the statement level and sampled, not read whole.
