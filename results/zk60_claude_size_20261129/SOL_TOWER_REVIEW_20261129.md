# Review of Sol's native B6b tower and source bridge (2026-11-29)

Independent read-only review. Paths below are relative to `results/zk60_sol_20261105_w16r3/b6b/` unless they start
with `ops/`. Nothing was built, run or edited. Requirements read: `FIRST_FOLD_SOUNDNESS_CHECK.md` sections 2 and 4,
B6 design sections 5.3 and 6, this folder's README (rank-test configurations), the three coordination entries named.

## Verdicts

1. **Transcript order: holds, with a limit.** Every root and published value is absorbed before the draws that depend
   on it, each fold's mask is bound before its epsilon, every stage's positions follow the next root, BASE binds its
   mask target before lambda and its responses before its positions, and the verifier derives every draw from
   verifier-owned geometry and claims. Limit: that A precedes LogUp and H precedes the slot challenges in the outer
   transcript is the caller's obligation and is not wired yet (only the fixture in `row_fold/native/source/tests.rs:139-144` does it).
2. **Pads and fill: holds, with a limit.** Every tree is read at t <= its per-row pads (`row_fold/native.rs:163-164`,
   enforced for every Shape); installed t = q exactly on every tree (no slack). U, U2 and U3 rows are zero after their
   2k+1 words, which the rank tests allow at t <= q but which the toy ran for U2 only with uniform fill.
3. **BASE and the slots, joint view: holds, with a limit.** The constant scratch rows give each slot terminal the same
   law as a random mask row (one uniform Fp2 value per site, read once); BASE publishes only M' = dm + lambda m and
   R' = dp + lambda p; only site claims (with their pair) and the zero H balance are admitted. Limit: the equivalence
   rests on two invariants nothing in code enforces yet (finding 1).
4. **Soundness checks: holds, with a limit.** K + 2 <= N on every Shape and in `generator_at`; t <= pads; positions
   drawn with replacement; no accept-all path; no panic reachable from receipt bytes in the verifier paths read.
   Limits: the code refuses zero challenges, which D66 allows but B6 design section 6 says B6 must not do (finding 3);
   one caller-state assert can abort the process (finding 4).
5. **Anything else: no false accept and no leak found.** Two fragilities and two documentation gaps below.

## Findings, most serious first

1. **[Medium, hiding, integration] The constant legacy scratch rows are safe only under two unenforced invariants.**
   `prepare_prover` (`row_fold/native/source.rs:57-81`) fills each site's two legacy mask rows with one constant
   (re, im) and packs the same pair as the compact cells. The installed slot evaluator reads each private table's pair
   once, as an MLE at its claim tail (`ops/zkp-mvp/gpu-metal/hashline/src/private_block/argument.rs:2204-2239`,
   `build_claim` 1725-1738); eq weights sum to one, so the read is the constant and the published terminal
   cd T(pt) + cm (m0 + u m1) has the law it had with a full random row. That is right only if (a) no pair is read at
   a second point and (b) no legacy path commits, opens or combines the prepared scratch (the old A/H PCS commit, its
   proximity rows, any debug opening): a constant row opened at any one column reveals the mask exactly and unmasks
   that site's published value. (a) holds through the site bijection (`row_fold.rs:216-240`, `wide_claim.rs:147-157`);
   (b) is a comment (`source.rs:53-56`) and the scratch is the caller's mutable buffer.
   *Fix:* return the scratch as a type the legacy commit cannot accept (or gate the legacy A/H commit off under the new
   profile), and add a test that the profile path never reaches it.
2. **[Low-medium, soundness accounting] BASE and the two later folds have no written error terms.** The code matches
   FlashProve's base case (lambda after both roots and the mask target, `tower.rs:313-319`; positions after M', R',
   `tower.rs:334-336`; scalar and generator checks, `tower.rs:413-441`), but `FIRST_FOLD_SOUNDNESS_CHECK.md` section 5
   leaves the later stages and BASE unwritten. Installed t = 120 at W2/W3/W4 gives about 2^-114.0 to 2^-114.7 per list by
   the delta/2 rule (my arithmetic: W2 K = 32,888 at N = 2^20; W3 K = 1,144 at 2^15; W4 K = 2,168 at 2^16).
   *Fix:* write the per-stage sum, including BASE's line term over (W4, mask), before the profile is registered.
3. **[Low, policy] Zero-challenge refusals contradict B6 design section 6.** The code refuses a zero first epsilon
   (`row_fold.rs:406-408`), zero later epsilons, lambda and every BAT weight (`row_fold/native/bat.rs:35-41`, used in
   `tower.rs:64,318`, `bat.rs:74-79`, `source.rs:268`), and a zero cm (`source.rs:136`). All are challenge-only (D66
   allows them; the prover hits the same checks, so it aborts rather than emitting a proof the verifier rejects), about
   1,500 draws a block, so an honest abort near 2^-117. Section 6 says B6 "adds no refusal" and must have no such case.
   *Fix:* either record that D66 covers these and amend section 6, or accept degenerate draws and count 1/|E| each.
4. **[Low, robustness] `Transcript::clone_state` asserts no masker** (`ops/zkp-mvp/gpu-metal/zkp-core/src/transcript.rs:190`);
   `prove_attached`/`verify_attached` call it on the caller's live transcript (`tower.rs:650,667`). Release builds
   abort on panic, so calling attach while a slot masker is installed kills the verifier. Not reachable from receipt
   bytes. *Fix:* check the masker state and return `Error` before cloning.
5. **[Low, fragility] A and H pad counts are assumed equal in three places.** W2's U-pad generator weights use the A
   shape's pads (`bat.rs:106,143-146`, `source = g.a` at `bat.rs:179`), the switch carries one folded pad vector of
   `a.pads` for both trees (`native.rs:275`), while H's U lanes and `u_weight` use `h.pads` (`native.rs:513,798`).
   Equal today because one PadPolicy builds both (`native.rs:269-270`). *Fix:* assert `a.pads == h.pads` in
   `from_layouts` or pass H's count explicitly.
6. **[Low, hiding, integration] Prover fault checks depend on private data and return distinct errors**
   (`row_fold.rs:510-511`, `tower.rs:111-112`, `tower.rs:356-357`, canonicity checks in `encode`, `pack`, `pack_owned`).
   They fire only on a prover fault. *Fix:* the caller maps every prover error to D65(2)'s one external string.

## Question 1: absorbs and draws, in order (prover and verifier identical; the prover derives each next batch
by calling the verifier's own replay, `tower.rs:573-583`)

- Outer (`source.rs:233-252`): A root, H root, A values, H values (balance zero included); draw one nonzero weight per
  claim (111 A, 45 H); parent = hash(public profile key, state, counter).
- Plan (`tower.rs:540-548`): parent, W3 shape, W4 shape. Rung transcript (`native.rs:302-311`): plan digest, A, H
  shapes (with code_log), U word count, W2 shape.
- First fold (`row_fold.rs:396-402,416-417`): fold shape, A root, H root, mask root (= H root, so U is bound), batched
  target, U sum; draw epsilon; per round absorb (c, q), draw x. Then W2 root; draw t positions (`native.rs:315-316`).
  Then scalar target and each (index, folded source, U symbol) (`native.rs:849-853`); W2 BAT: label, scalar, then
  (a, u) per position (`bat.rs:73-81`).
- Second and third folds (`tower.rs:59-64,115,69-70,202-212`): source and next shapes, source root (it holds U2 or U3,
  bound when the previous rung absorbed it before its positions), batched target, U sum; epsilon; rounds; next root;
  positions; targets; BAT draws.
- BASE (`tower.rs:314-318,334-336`): W4 shape, W4 root, mask root, (target, mask target); lambda; M', R'; positions.
  Outer absorbs the terminal state and draw count (`tower.rs:676-679`), only on success.
- The proof supplies only roots, U sums, round messages, columns (`at` compared, `tower.rs:186-189`) and BASE's mask
  root, target and responses. No coefficient, schedule or shape comes from it (`WireShapes`, `tower.rs:462-474`).

## Question 2: pads against positions (installed, `row_fold/native/tests.rs:262-308`)

| Tree | Rows read | t / pads per row | Unused cells |
|---|---|---|---|
| A | 36 | 275 / 275 | uniform via `pack_owned` (`source.rs:76-80`) |
| H | 40 + two U lanes | 275 / 275, U lanes 275 / 275 | H uniform; U lanes zero after 15 words (`native.rs:524-528`) |
| W2 | 33 Fp2 rows + U2 row | 120 / 120 | uniform fill (`switch.rs:188-194`); U2 zero after 13 (`native.rs:645-650`) |
| W3 | 33 + U3 row | 120 / 120 | as W2 |
| W4 | 1 | 120 / 120 | uniform fill |
| BASE mask | 1 | 120 / 120 | all uniform (`tower.rs:359-360`) |

Zero after the U prefix is a subcode, so soundness holds as the soundness check argues; hiding at t <= q with zero
there agrees with the I-zerofill row and my 16:42Z note, but the toy modelled U2 with uniform fill (README line 47).

## Question 4, details

Code sizes: `Shape::new` refuses width + pads + 2 > 2^code_log for every role (`native.rs:166-171`); `generator_at`
and `source_generator_weight` repeat it. Positions: `challenge_indices` masks 8-byte words to a power-of-two bound,
with replacement (`transcript.rs:155-166`). Panics: every `expect` and index on column words follows `authenticate`,
which fixes word count and path length (`native.rs:446-451`; `tower.rs:190-195,431-432`; `native.rs:841-845`);
BASE response lengths are checked before use (`tower.rs:328-330`); round counts before replay loops.

## Not covered

The wire decoder and Astra's frontier codec; the classifier caller (not wired); the slot evaluator beyond the lines
cited; Merkle and NTT internals (the natural-order NTT in `bat.rs:118-135` is trusted from Sol's direct-evaluation
test); `size_plan.py` and byte counts; tests were read only where needed and none were run; the hosted scalars and
IO slots 21 and 22 (outside the A/H bridge); Fiat-Shamir challenge bias.
