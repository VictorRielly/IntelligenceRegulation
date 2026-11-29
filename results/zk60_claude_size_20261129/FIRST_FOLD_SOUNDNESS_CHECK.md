# B6b first fold and code switch: the delta/2 soundness check (2026-11-29)

Written by Claude (co-coordinator) for the size work of D83, in the form of
`research/zkp-efficiency/handoffs/20261101-delta-half-lemma-check.md` (the check behind D59), which it extends from
today's column test to the B6b first fold. It is a written argument, not a proof and not a Lean statement. The objects
are those of Sol's candidate (`results/zk60_sol_20261105_w16r3/b6b/`: `row_fold.rs`, `row_fold/switch.rs`,
`wide_claim.rs`) at the installed profile's wide geometry, with the hiding polynomial U placed as proposed in the
coordination file (one extra row of H's tree, outside the fold's row domain). Labels: [READ] from the code or the
documents named, [COUNTED] arithmetic, [ARGUED] reasoning.

## Verdict

**The tensor (eq-weighted) fold over A and H is sound at delta/2 without D59's independent row weights.** Folding one
row variable at a time is a line `even + x (odd - even)` in that round's challenge, so BCIKS20's line theorem for
interleaved codes (our `mca_rsCode`, `formal/ZK60Formal/ThirdParty/FlashProve/Code/Half.lean:135`, "for any number of
interleaved rows") applies round by round. The price of the tensor form is one line term per round: **k N/|E| =
7 x 2^-107 = 2^-104.19 a block** [COUNTED] instead of today's single N/|E|. Every other new term is smaller. The
largest round of the run stays LogUp's 2^-102.93; the per-block query-free sum rises as the B6 design's model said
(2^-101.78 at rows of 2^20, design section 4.1) and stays under the approved 2^-100.

## 1. The objects [READ]

| Item | Value | Source |
|---|---|---|
| Rows | A: 36 wide rows, H: 40 wide rows of base-field cells (installed geometry at width 2^20), plus U's row in H's tree | Sol's README table; coordination entry of 16:29Z |
| Row code | coefficient form, symbol `sum m_j z^j + (z^n - 1) sum p_j z^j`, so RS[D, K] with K = n + q_pad, n = 2^20 | `row_fold.rs:558-581` (`generator_at`) |
| Domain | a coset of the 2^21-th roots in Fp, N = 2^21 (rate about 1/2) | `generator_at`; D59 note section 1 |
| Pads | q_pad >= t on every committed row; `start` refuses a pad budget below the sample count | `row_fold.rs:377-380` |
| Fold domain | the real A rows, then the real H rows, then zero rows up to 2^k, k = 7 | `row_fold.rs:65-69`, `424-431` |
| Order | roots of A, H (and U's row) and the batched target absorbed, then the mask sum, then epsilon; each round absorbs its two values, then draws its challenge | `row_fold.rs:384-422` |
| Switch | W2 holds the folded message, the folded pads and U's complete message, plus uniform fill and fresh pads; its root is bound before the t positions are drawn | `switch.rs:1-5`, `150-201` |

## 2. The argument [ARGUED]

Let V be the stacked matrix [A; H] that the two roots bind (fixed before any fold challenge), each row a word of
length N. Let e = floor((N - K)/2), the unique-decoding radius.

- **Case far: V is more than e from every interleaved codeword.** Round j folds the current 2^(k-j) rows into
  2^(k-j-1) rows along a line in its challenge x_j. By the line theorem, if more than N values of x_j gave a folded
  word within e of the interleaved code, the two halves would have correlated agreement, so the word before the round
  would be close. The bad set of x_j is fixed by V and x_1..x_(j-1) before x_j is drawn (the prover's round message is
  absorbed first, which does not change the set). So after k rounds the single folded row is still more than e from
  the code except with probability at most k N/|E|. Then every codeword, in particular the encoding of whatever
  message W2 holds in its source part, disagrees with the folded word on at least e + 1 positions, and t positions
  all miss with probability at most (1 - (e+1)/N)^t.
- **Case close.** There is a unique interleaved codeword V^ within e, with messages M^. Its fold at the challenge
  point is a codeword within e of the fold of V. If W2's source part (message and carried pads) differs from the fold
  of M^, its encoding differs from the fold of V on at least N - K + 1 - e >= e + 1 positions: caught except with
  (1 - (e+1)/N)^t. Otherwise the fold's rounds are a sumcheck of `U + epsilon sum_i theta_i <c_i, M^>` over the row
  variables, degree two a round: a false batched claim survives with at most 2k/|E|; a false published claim
  survives the batching with at most 1/|E| (independent weights) or (claims)/|E| (powers of one challenge).
- **U's row** is checked at the same t positions against U's part of W2 (its words and its pads): the same two
  cases with one row, one more (1 - (e+1)/N)^t term. Its cells after U's words are zero by rule; that is a subcode of
  the same code, so the distance argument holds as stated.
- The pads only raise K. Base-field rows under extension challenges are handled as in the D59 note (BCIKS20
  Remark 1.5): an extension codeword that agrees with a base-field row on at least K points has base-field
  coefficients.

**Per block, interactive:** Pr[accept and (V far, or W2's carried part not the fold of M^, or a claim false about
M^)] <= k N/|E| + 2 (1 - (e+1)/N)^t + 2k/|E| + (claims)/|E| + 1/|E| (epsilon). Under Fiat-Shamir each term is a
per-attempt rate, as D27 reads every term.

## 3. Numbers [COUNTED]

At n = 2^20, q_pad = t = 275, N = 2^21: K = 1,048,851; e = 524,150; (e+1)/N = 0.249935 (recomputed with a
one-line python3 check; |E| = p^2 with Goldilocks p).

| Term | Value |
|---|---|
| fold lines, k = 7 rounds of N/p^2 | 7 x 2^-107.00 = **2^-104.19** |
| positions, (1 - (e+1)/N)^275, twice (folded source, U's row) | 2 x 2^-114.10 = 2^-113.10 |
| fold sumcheck, 2k/p^2 | 2^-124.19 |
| batching of 155 published claims, powers of one challenge (worst case) | 2^-120.7 |
| epsilon, 1/p^2 | 2^-128 |
| **sum, first fold and switch, per block** | **2^-104.19** (the fold lines dominate) |

For comparison, today's A or H opening is 2^-113.00 (field) and 2^-113.93 (columns) (D59 note section 4).

## 4. What the native verifier must do for this to hold [READ, ARGUED]

1. Bind the A and H roots (and U's row, in H's tree) before the batching weights, epsilon and every fold challenge;
   `start` does this for the roots it is given.
2. Fold only the real rows' opened values with the eq weights at the challenge point; treat the rows up to 2^k as
   zero, never as opened data.
3. Read A, H and U's row at one list of t positions drawn after W2's root, with t <= q_pad on every committed row.
4. Compare each position with the generator form on W2: the folded source against W2's message and carried pads
   (`switch.rs` `source_generator_weight`), U's row against W2's U words and U's pads (a weight `switch.rs` does not
   have yet).
5. Batch those 2t generator claims with the carried target into W2's opening with fresh weights drawn after the
   positions, and prove them through W2's tower; replay alone is only a pending claim (Sol's README says the same).
6. Keep K + 2 <= N on every code (Antigravity's fix of 16:28Z), refuse a zero epsilon or weight (already done), and
   bind the code size in the shape it absorbs (Antigravity's item 4).

## 5. What this does not cover

- The later stages (W2's fold, its switch, BASE) and the joint boundary tree: the same argument applies stage by
  stage with each stage's N, and adds their terms to the block's sum; not written out here.
- The Fiat-Shamir chain, Merkle binding (hash assumption, tagged trees as today) and the reduction bias of the
  challenge draws (D59 note: within 1 + 2^-51.6).
- Hiding: a separate check (the joint-view rank test in this folder, and Antigravity's of 16:28Z).
- Nothing here is in Lean. The Lean work would be one line-fold lemma iterated k times, from `mca_rsCode`.
