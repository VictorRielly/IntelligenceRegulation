# One joint commitment for the 27 classifier boundaries: proposal and count, 2026-11-29

**Recommendation.** The joint design holds up, and it is the boundary to build for the sub-50 MB request. All 27
boundary planes (B_0 to B_26) go into one commitment J. Each row of J is 2^19 entries, so one row holds one
boundary. J's root is absorbed before stage IN-C draws its first challenge. Each segment's two site claims become
claims on J, and each claim carries a compact mask pair. J is opened once after OUT-C, with one fold-and-switch tower.
By the B6 design's own rules it costs **602,328 B** with full Merkle paths and **431,237 B** with shared siblings.
That is against 27,825,984 B today and Astra's 17,706,816 B fallback, and it leaves about **14.2 MB** of headroom
under 50,000,000 B. The fallback goes about 2.9 MB over the limit.

Nothing new is needed in soundness, and no new kind of hiding argument. J is one more instance of the tower Sol is
building for the blocks. The work is in two places:
- the IO slots (slots 21 and 22, IN-C and OUT-C) must read compact mask pairs in J instead of full boundary mask rows;
- the run's transcript changes shape: one root at the start, one opening at the end.

Keep W16B1 as the fallback, but with t = 139 queries (the delta/2 rule at rate 1/8) instead of 280. That costs
11,463,336 B and leaves about 3.3 MB of headroom.

| Boundary option (27 boundaries) | Boundary bytes | Request bytes [MODEL] | Under 50,000,000 by |
|---|---:|---:|---:|
| today: 27 openings, rate 1/2, Q 280 [CODE = MEASURED] | 27,825,984 | 63,023,696 | -13,023,697 |
| W16B1 as built: rate 1/8, Q 280 | 17,706,816 | 52,904,528 | -2,904,529 |
| W16B1 at rate 1/8 with the delta/2 t = 139 | 11,463,336 | 46,661,048 | 3,338,951 |
| the same, siblings sent once | 10,502,865 | 45,700,577 | 4,299,422 |
| **joint J, rows 2^19 (recommended)** | **602,328** | **35,799,176** | **14,200,823** |
| joint J, rows 2^19, siblings sent once | 431,237 | 35,628,085 | 14,371,914 |
| joint J, rows 2^20 | 614,888 | 35,811,736 | 14,188,263 |

The request column is Astra's measured retained sections (10,743,360 B) + Sol's first A/H opening model
(14,471,600 B) + the block towers (26 x (383,712 + 240) B) + the boundary option; for J only, minus the 27 boundary
roots no longer framed in the segments. Everything except the first row and the retained sections is a model. Script
and output:
`results/zk60_claude_size_20261129/joint_boundary_count.py`, `joint_boundary_count.out.txt` (python3 -I, standard
library only).

## 1. Today's order [CODE]

**One transcript, no forks.** The classifier run keeps one transcript from its header to OUT-C (`tr`,
`token_io/classify_run.rs:488`, passed through the fast loop at `:619`; parameter line `one-run-one-transcript`,
`token_io/classify.rs:1726`). D55's forks belong to the token run, not to this run.

**Boundary geometry.** All 27 boundaries have the same geometry (`classify.rs:1686-1691`): plane 128 x 4096 = 2^19
words; log_n 14, rate 1/2, Q 280; 38 rows = 32 data rows + one reserved pair per site (2 sites) + the proximity pair
(`boundary.rs:186-188`). Site 0 is the outgoing claim (the writer's slot 22) and site 1 the incoming claim (the reader's slot 21)
(`boundary.rs:198-207`; stage lines at `classify.rs:1750-1790`).

| Boundary | Committed, root absorbed | Site 0 claimed by | Site 1 claimed by, and opened in |
|---|---|---|---|
| B_0 (B_in) | IN-C, `stage_in_c.rs:320-325`, before IN-C's A root (`:338`) | IN-C (`pending_b`, `:416`) | block 0's segment (`classify_run.rs:779-782`) |
| B_{k+1}, k = 0..24 | segment k+1, after `pb-run-stage` and the block digest, before `prove_core` draws (`classify_run.rs:759-771`, 777) | block k's `oc` (`:778`, kept as `pending`, `:784`) | block k+1's `ic`; opened in segment k+2 with both claims (`:779-782`) |
| B_26 (B_out) | segment 26 (block 25), as above | block 25 | OUT-C; opened there (`stage_out_c.rs:649-651`) |

**The verifier, per segment** (`classify_run.rs:963-1008`): absorbs the segment's B root, runs `verify_core`
(yielding `[ic, oc]`), then `boundary::check_opening` and `pcs::verify_zk_tagged` on the previous boundary with the
pending site-0 claim plus `ic`. Every boundary is fully checked one segment after it is committed.

**Every plane exists before the header.** The sealing pass (`classify_run.rs:461-480`) runs the whole forward pass
first: the honest pipeline keeps `planes: Vec<Vec<i16>>` (`:1083-1128`); the CLI's fast source keeps `verified_outs`
(`classify_cli.rs:721-764`); the slow CLI source reloads a plane from the stored sequence on demand (`:569-571`);
`B_in` comes from `stage_in` (`classify_run.rs:463`). Holding all 27 padded planes costs 27 x 2^19 x 2 B = **28.3 MB** [MODEL]. That is small next to the witnesses the
fast path already keeps.

**The IO slots read the boundary's mask rows:** each masked terminal evaluates them (`boundary.rs:256-269`;
`argument.rs:1644-1700`), which is why the block prover gets `[prev.1.data(), cur.data()]` (`classify_run.rs:777`).

## 2. The joint design

**Layout: rows of 2^19, chosen over 2^20.** J has 30 committed rows of 2^19 message entries plus 275 per-row RS pads.
At rate 1/2, N = 2^20:
- **rows 0 to 26:** row j is boundary B_j, unchanged (zero-padded columns included);
- **row 27:** the 54 compact mask pairs (108 Fp cells, cell pair 2(2j+s), 2(2j+s)+1 for site s of B_j). Its other
  cells are uniform fill;
- **rows 28 and 29:** the real and imaginary parts of the fold's hiding polynomial U (11 Fp2 coefficients at five fold
  rounds). These rows sit outside the fold's row domain.

The fold runs over 28 rows, padded to 32, in five rounds.

Why 2^19: **one boundary is one row**, so a claim's row factor is eq(row bits, j) and its column point is the
block's own 19-variable point, unchanged; **the NTT fits**, N = 2^20 being within `NTT_LOG_MAX = 20`
(`protocol.rs:47`), whereas rows of 2^20 need 2^21, two boundaries per row and a fixed high column bit in every
claim; and **it is smaller**, 602,328 B against 614,888 B.

**The Fiat-Shamir order:**
1. The header and binding, as today (`classify_run.rs:488-491`).
2. **J's root**, absorbed with a joint statement digest as the first prover message of segment 0, before IN-C's start.
   The digest covers the 27 boundary indices, the scale, the row-to-boundary map, the 54-site mask-cell schedule,
   30 rows, log_n 19 and t 275.
3. IN-C, minus its B_0 commit. Its outgoing claim is claim (0, 0) on J.
4. Each block segment, minus the B root and the boundary opening. `prove_core` yields `ic` = claim (k, 1) and
   `oc` = claim (k+1, 0); both are recorded. Each claim value is published masked: MLE(B_j)(r) + cm·m_a + u·cm·m_b,
   with u² = 7 and cm ≠ 0, as in Sol's adapter.
5. OUT-C, minus the B_26 opening: claim (26, 1).
6. **J's opening**, appended to segment L+1. In order:
   - the 54 batching weights, drawn after every claim and value is absorbed;
   - ε, drawn after U, which is bound since step 2;
   - five fold rounds;
   - W2's commit and root (the switched folded row, plus a rest row holding the old pads, U's words and U's pads: 561
     of 16,384 cells);
   - the 275 stage-1 positions, drawn after W2's root, with J's columns opened there;
   - W2's batch coefficients, drawn after the positions;
   - W2's fold, W3 and BASE.

The segment count stays L + 2.

**Why every point is drawn after its root.** J's root is the first prover message. Every claim point is drawn later
in the same transcript, and each later stage's positions are drawn after that stage's root.

**What changes in binding:**
- **Gained.** All 27 planes are fixed before any challenge. Today B_{k+1} may depend on blocks 0 to k-1's challenges;
  that freedom is allowed but no longer needed.
- **To restore explicitly.** Each `BoundarySpec.digest` names its index (`boundary.rs:216-235`); one joint digest now
  carries all 27. The type rule "opened once" (`PreparedBoundary::into_opening` consumes its owner, `boundary.rs:244-281`)
  needs a joint owner consumed by the final opening. The audit `check_opening` (`boundary.rs:287-289`) becomes one
  audit at the end: the 54 sites form a bijection onto (row, site), each mask pair is used once, and cm is nonzero.
- **Lost.** Early rejection: a bad boundary is now refused at the end of the run, not one segment later. Acceptance
  still happens only at the end (`classify_run.rs:1025-1038`), so the accepted set is the same.

**Error terms** [MODEL, B6 design §4.1 per-round formulas; script]:
- J's fold: 5 x (2^20/p² + 2/p²) = 2^-105.68.
- Stage-1 column test at t = 275: 2^-114.07. The U rows' generator check at the same positions adds the same again.
- Tower (W2 at N 2^19 with 6 rounds; W3 and BASE at N 2^15): 2^-106.32.
- BAT, ε and BASE λ: 3/p².
- Added in all: **2^-104.96**.
- Removed: the 27 regular openings' terms, 27 x (2^-113 + 2^-113.93) = 2^-107.64 (`token_io/run.rs:108, 120-137`).
- Net: +2^-105.21, which moves a 97-bit whole-run figure by **0.005 bit**.

`push_block_openings` must count one J entry for the new profile instead of l + 1 edge openings.

The eq-weighted fold's delta/2 conditions are the same written check the block towers need (B6 §4.3: coset domain,
pads, interleaving, Fp rows under Fp2 weights). J is one more instance of it, not a new obligation.

**Forks, streaming, per-segment acceptance.** D55's forks are not affected: this run has none, and in the token run's
D55 every boundary root is already bound in phase 1, so J is the fork-compatible form (B6 §8: `FSTreeD55`'s trunk goes
from 31 roots to 1). Blocks still stream on both sides; the prover needs the planes up front and already has them; the
verifier carries 54 claims, a few KB. Each segment's trailer check is unchanged (`classify_run.rs:1009-1011`); only
the boundary check moves to the end.

## 3. The variant: each boundary inside the tree of the block that writes it

The variant puts B_{k+1}'s rows in block k's tree and carries block k+1's incoming claim to the end. Block k's output
is already a plane of its own witness (`A_X2`, `classify_run.rs:1116`). Taken to its end, the variant needs no
boundary commitment at all.

It is not simpler. Block k's tree is opened by block k's own tower, inside segment k+1, before block k+1 draws its
incoming point. The carried claim therefore needs one of two things:
- **a second opening of every block tree.** That is about 26 x 0.5 MB more stage-1 columns [MODEL, Sol's 556,600 B per
  block], and the hiding of two openings needs q_pad ≥ 2t;
- **a delayed tower.** Block k's tower waits for block k+1. The two segments' towers are then tied, and block k's wide
  matrix stays resident across the next segment.

Either way it rebuilds the cross-segment carry that B6 §1.2 and §8 rule out for D55. At best it saves J's ~0.6 MB, about
1.7% of the request. **The joint J is simpler:** one new commitment and one instance of a tower that already has to
exist; block towers stay closed inside their segments; no tree is opened twice.

## 4. Hiding

**What the verifier newly sees:** J's root once instead of 27 roots; the 54 claim values as today, but masked by
compact pairs instead of mask rows; J's fold messages; 275 opened columns of J (30 Fp entries each, with salt and
path); W2's and W3's roots and columns, and BASE's values. **No longer seen:** the 81 clear vectors and the 27 x 280
boundary columns.

**B6 §5.3, items 1 to 5, applied to J. All five are load-bearing:**
1. **Pads and fill.**
   - J's 30 rows each carry q_pad = 275 ≥ t1 = 275 pads, so the opened columns are uniform (PG-R2's Vandermonde
     argument, as today).
   - Row 27's unused cells are uniform fill. The cells of rows 28 and 29 after U's words are zero by rule; their pads
     hide them.
   - W2's rest row must carry fresh pads and uniform fill, not zeros: Antigravity's note on the `tower.rs` resize trap.
2. **U.** U is bound in J before ε. U at the fold point is never published and stays in the carried target; opening
   it separately leaked in Antigravity's exact rank test. U's words and pads enter W2's rest row, and W2's batch
   includes the U rows' 2 x 275 generator claims.
3. **BASE's masking oracle** (M*, R*).
4. **Stage 1's q_pad ≥ t1** (item 1).
5. **One distinct compact pair per site.** The 54 pairs are fixed by the statement's schedule. Two sites sharing a
   pair would publish a difference of private evaluations.

**What differs from the block towers:**
- **One tree spans 27 segments,** and its positions are drawn after all of them. Published values are masked either
  way, so this adds nothing to the view.
- **U is bound at the run start,** not at H's commit. U is private randomness, and binding it earlier is harmless.
- **The joint-rank obligation.** Each interior plane is held in three places: A_k's output, J's row, and A_{k+1}'s
  input. This joint rank "has no tool yet and has not been run" (`boundary.rs:32-38`). It was open before J and is
  still open with J. With compact masks it becomes load-bearing, so the rank toy (step J1 below) must include it.

## 5. Bytes [MODEL; script]

**J at 2^19:**

| Part | Bytes | Composition |
|---|---:|---|
| stage 1 | 253,000 | 275 x (8 index + 32 salt + 30 x 8 + 20 x 32 path) |
| fold messages | 176 | (2·5 + 1) x 16 |
| tower | 349,120 | W2 33 x 2^14 at rate 1/32, t 120; W3 17 x 2^10 at rate 1/32, t 120; last row t 120; BASE 36,624 |
| root | 32 | |
| **total** | **602,328** | |

With shared siblings it is 431,237: stage 1 173,885 and tower 257,144, with the planner choosing rate 1/16 for the
later stages.

**W16B1 against the delta/2 rule.** At Q 280 (as built) the column term is 229.39 bits, far beyond 2^-113.93. At
t = 139 (q_pad = t, K = 2^12 + 139, N 2^15) it is 114.63 bits, 424,568 B each, 11,463,336 B in all; Antigravity's 144
and an earlier estimate of 138 bracket it. **A caution:** the 137.68-bit D15-style figure Astra quotes would fall with t. D59's delta/2 term is the one the
  code counts (`run.rs:120-137`).

## 6. Prover, verifier, Lean

**Prover** [MODEL]:
- **The commit.** J's commit is 30 NTTs of 2^20 points (31.5 M) and 285 MB of hashed leaves. Today's 27 commits are
  33.6 M points and 297 MB, so the commit work is about equal. It moves to before IN-C, and the 27 per-segment commits
  disappear.
- **The opening.** J's fold and switch are about 30 to 60 M Fp2 x Fp products. Today's 27 openings form 81 vectors
  over 38 x 16,664 entries, about 51 M. So this is about equal too [ESTIMATE ±50%; to be measured].
- **Memory:** +0.44 GB held through the run (data 126 MB, encoded 252 MB, Merkle 67 MB), against about 30 MB for
  today's two live boundaries. Re-encoding at the end from the 28 MB of i16 planes would drop the 252 MB, at the cost
  of a second NTT pass.

**Verifier** [MODEL / ESTIMATE]: 27 Ligero checks (each re-encoding 3 vectors of 2^15 Fp2 points) are removed. Added:
a claim accumulator, the end audit, 275 columns of 30 entries with depth-20 paths, and the batched coefficient at the
fold point, which with B1's coefficient form is a sum of 54 products of eq factors, O(54 x 19); the generator claims
cost O(t log n). Milliseconds.

**Lean.** Today the run model opens one boundary per segment: `d12aBlockProf ... bndCheck (shdU1_bndOpen tag 38)`, with
`shdU1_bndOpen` = `pcsAt tag 14 1 280` on 38 rows (`RunBlkU1Spec.lean:1070-1088`). `shdP_bndCheckPure` audits 38 rows,
sites 32 to 35, proximity row 36 and two groups (`HonestShieldBlockArith.lean:2145-2150`). The new profile needs:
1. a block profile without the boundary hook;
2. a run verifier with J's root in segment 0's prefix, a claim accumulator, and a final step that is the B6b tower
   verifier, the same Lean object the block towers need, instantiated at 30 rows, ℓ 19 and t 275;
3. a 54-site audit;
4. extraction of J's 27 rows as the planes, for the chaining statement;
5. the compact-mask lemma, the tower's HVZK and the run-level joint rank, all shared with B6b;
6. updated counts: 27 boundary trees become one tree plus its stages, which changes the 112-tree and 79 + 5-opening
   figures of the installed model.

## 7. Build order, tests, owners

| Step | Owner | Test | Pass | Kill |
|---|---|---|---|---|
| J0 this proposal | Claude; read by Antigravity | review of §2 order and §4 | no blocking finding | a binding or hiding gap with no fix inside the five masks |
| J1 rank toy with J | Claude (toy beside this script) | 2 boundaries, 3 blocks' IO sites, J fold, W2 and BASE, exact field rank | honest: 0 leaked dims; controls (pair removed, pair shared by two sites, U pads < t, zero fill, U opened alone) leak | honest configuration leaks |
| J2 joint claim adapter | Sol (reuses `b6b/wide_claim.rs` at width 2^19) | (j, s, point, cm) mapped to J's mixed-key claim; 54-site audit; dense comparison at small sizes | all pass | none expected |
| J3 J's tower | Sol (second instance of the block tower) | prove and verify on a synthetic 27-plane J at full size; tampers: one cell, swapped rows, wrong site, moved mask, fold message, short path | honest accepted, all tampers refused; ≤ 650 KB with full paths | > 2 MB, or > +1 s prover, or > +2 GB, under the guard |
| J4 IO slots on compact pairs | Sol (slot code), new profile only | IN-C, slots 21 and 22, OUT-C terminals read J's pairs | W16R2 and W16B1 receipts byte-identical, frozen digests unchanged | any existing-profile byte moves |
| J5 run, wire, guest | Astra | J root in segment 0, opening at the end of segment L+1, claim accumulator, `push_block_openings` branch, guest verifier, census | installed T128 fixture proved, native and guest accept, J ≤ 650 KB, request < 50,000,000 with Sol's towers | J4 or J5 not ready when the block towers are: ship W16B1 at t = 139 |
| J6 native controls, then Lean | Antigravity | N1 to N8 on J's native code; Lean items of §6 | controls leak, honest does not | |

**The largest risk** is J4 together with the joint rank: the IO slots' masking moves from full boundary mask rows to
two cells in J, in code shared with every profile, and the never-tested three-place joint rank of an interior plane
becomes load-bearing with compact masks. The byte figures are model figures. The headroom (about 14 MB) absorbs a model error of several times J's size, but
not a large error in the block towers, which dominate.
