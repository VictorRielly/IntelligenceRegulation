# Candidate A, the paper step: can helper-free lookups be made zero-knowledge, and what do they commit? (2026-11-16)

Follow-up to `ZK60_NEXT_PROTOCOL_CANDIDATES.md` §6, row A, run by Claude (co-coordinator) at the other coordinator's
request. A paper study: nothing was built, run or proved. Script, standard library only, reads no file:
`results/zk60_claude_review_20261116/next_protocol/a_paper_step.py` (`python3 a_paper_step.py`).

**Labels:** COUNTED (code or a recorded output, file given), MEASURED, DERIVED (my arithmetic, in the script or shown),
AUTHORS (another system's own statement; never ours), ASSUMED, ARGUED (reasoned, not proved). "Standard" marks a step
that follows a published or locally proved argument; "new" marks a step nobody has reviewed.

**Words used here.** The *tree*: LogUp-GKR's binary tree of fractions p/q; its leaves are the lookups and the table
entries, its root is the sum of all fractions, which must be 0. A *layer* is one level of the tree; layer 1 holds the
root's two children, layer 25 the 2^25 leaves. Each layer k ≥ 2 is reached by one sumcheck over the k − 1 coordinates
of its parent layer (*parent coordinates*); the extra *child bit* picks the left or right child. *Finals*: the values
a sumcheck's last step reveals. *CFS mask* g: the project's masking polynomial for sumcheck round messages (`zk.rs`,
proved in `HidingSumcheck*.lean`). *Libra mask* R: a small polynomial added to a layer's values, multiplied by
Z(x) = Π x_j(1 − x_j), which vanishes on the cube. *M*: the block's small masking commitment, opened only through
linear functionals (`HidingMOpening.lean`).

## 0. Verdict in brief

- **Part 1, the simulator count: PASS.** At layers 1 to 3 the verifier sees 3, 12 and 15 free field values; the masks
  supply 3, 20 and 23 degrees of freedom at the minimum design (28 and 35 as the design note allocates), and the
  coverage map is onto (DERIVED, §1.2). From layer 2 on every layer has 8 to spare; layer 1 fits exactly (3 of 3).
  Over all 25 layers: 1,119 revealed against 1,311 minimum and 2,607 allocated. This is a count, not a proof: three
  steps are new and unreviewed (§1.2, end).
- **Recommended masking form: a hybrid.** Keep the local construction's mechanics (blinding leaves for layer 1, Libra
  masks over the parent coordinates, CFS round masks), because every check stays a *linear* functional of M, which is
  what the project's proved lemmas cover. Take FlashProve's discipline (no root and no end value ever sent unmasked,
  one mask entry accounted per revealed value) and use its machine-checked lookup simulator as the template for the
  joint argument. Do not adopt FlashProve's form wholesale: its end-value pads appear to need quadratic checks on mask
  entries (its §13.9 frame, not read), and its bit-plane multiplicities cost +217 rows per block.
- **Part 2, the count: PASS.** With every lookup in the tree, **2,502 to 2,512 rows per block (49.0-49.2% of 5,103),
  320-322 k words per token-layer**, against the candidates document's 321 k and the kill line of 2,700 (DERIVED from the
  recorded census). Retiring only the range and table helpers (exp/act helpers kept) gives 2,832-2,836: **killed**.
  FlashProve's bit-plane multiplicities give 2,710-2,725: **killed** at one lookup argument per block.
- **Part 3:** A passes its paper step; the next step is a single-block CPU prototype, then a Metal timing (§3).
  Ranking unchanged; the product-tree variant A2 is demoted.

## 1. Can A's zero knowledge be written?

### 1.1 The tree for one domain at the 8B shape

Shape: W16R2_8B_T128_H24, row width 2^14, domains D (T x d = 2^19 positions), Q (2^19), Kv (2^17), S (2^19), F (2^21),
L and Tab (COUNTED, `census.log:218-237`). Range lookups per position: L 2, D 19, Q 6, Kv 6, F 7, S 7 (same log), 32.3 M
range lookups per block, 34.9 M with the exp/act tuples (COUNTED, `W16R3_DESIGN_B1_B3_20261105.md:79`). One tree per
block over all of them: 2^25 leaves after padding (`ZK_DESIGN_NOTE.md`, "The tree being hidden"). Take domain D.

**Leaves contributed by D.** 19 segments of 2^19 leaves each, one per lookup site. A query leaf is (p, q) =
(1, c_w − v) with v = Σ_i c_i·plane_i(x) + cst, a linear form over D's committed A planes, and c_w = α − γ·w the
challenge-folded width tag. Table leaves are (−m, c_w − t): t is public, m is the multiplicity. Pads are (0, c_w − t)
with multiplicity 0. Two blinding leaves (s·r1, r1) and (−s·r2, r2) sit one in each half of the tree.

**What is committed.** Nothing new for D: its 19 A planes (words and limbs) are committed today. The multiplicities are
already in A (the Tab histogram sub-planes, committed before α). New in A: one small block holding s, r1, r2 (four
leaf values), and optionally 2-4 extension rows for the leaf layer. New in M: the masks g_k, R^p_k, R^q_k, packed as
48 to 144 rows of 512 words (COUNTED in the note, §4). The H commitment goes (Part 2).

**What each layer reveals.**
- Layer 1 (no sumcheck): the four values p1(0), p1(1), q1(0), q1(1). The verifier checks p1(0)·q1(1) + p1(1)·q1(0) = 0
  (the lookup identity) and q_root = q1(0)·q1(1) ≠ 0, then forms the claims at a random child point μ1 by a line.
- Layer k ≥ 2: a sumcheck over k − 1 parent coordinates of eq(ρ, x)·[p(x,0)q(x,1) + p(x,1)q(x,0) + λ·q(x,0)q(x,1)],
  degree 3 per round, degree 7 in the last round (because Z·R is nonzero only there). Revealed: the masked claim
  scalar S + c·G, the k − 1 round polynomials, four finals p'_k(r,0), p'_k(r,1), q'_k(r,0), q'_k(r,1) with
  p' = p + Z(r)·R^p(child, r_last), and one M functional V per check. The next claim is formed at (r, μk).
- Leaf layer (k = 25): its finals are the leaf MLEs at a point z = (z_hi, z_lo).

**Where D's leaf claims enter.** q_25(z) = Σ_seg eq(z_hi, seg)·(c_w(seg) − L̃_seg(z_lo)) + table and blinding terms,
and p_25(z) is a public eq-sum minus the multiplicity terms. D's share is Σ_{seg ∈ D} eq(z_hi, seg)·L̃_seg(z_lo), a
linear functional of D's planes at z_lo (19 coordinates). D's domain zero-check runs after the GKR with its eq point
τ_D := z_lo and one added term β·Σ_x eq(z_lo, x)·Σ_seg eq(z_hi, seg)·L_seg(x); its claimed sum, β times D's share, is
sent masked as any zero-check sum is (S + c·G_D). The planes are opened only at the zero-checks' existing terminal points
under their existing site masks (D12 unchanged). The multiplicity terms enter the Tab slot the same way. (Design note
§3; the masked-share bookkeeping is mine, §1.2.)

### 1.2 The simulator for layers 1 to 3, and the count

The simulator receives the public data and, for each layer, the claim handed in from the layer above (a function of
what it has already output). It outputs each layer's view with the right law.

**Layer 1.** The view is (f·a, −f·b, a, b) with a = Q_L·r1, b = Q_R·r2, f = P_L/Q_L + s, where P_L/Q_L and P_R/Q_R
are the left and right halves' fraction sums without the blinding leaves and Q_L, Q_R ≠ 0 (else refusal). Revealed
free values: 4 minus the identity = 3. Masks: s uniform in Fp2, r1 and r2 uniform in Fp2 \ {0}: 3. For fixed data the
map (s, r1, r2) → (f, a, b) is a bijection onto Fp2 x (Fp2*)², so the view is uniform on that set, the same for every
data. Simulator: sample f, a, b. **Fits, 3 of 3, no spare.** One-time pads, additive and multiplicative: standard. The
blinding values reappear only at the leaf layer, as a linear term of the leaf claim and in A's openings, which are
covered by A's site masks (`HidingOpening.lean`, PROVED for an opening); that they never meet layer 1's view again is
ARGUED, not proved.

**Layer k ≥ 2, counted for k = 2 and 3.**

| | Layer 2 (1 parent coordinate) | Layer 3 (2 parent coordinates) | Which mask covers it |
|---|---:|---:|---|
| masked claim scalar S + c·G | 1 | 1 | g's constant term (enters G with factor 2^(k−1) ≠ 0) |
| round polynomials, coefficients minus chain constraints | 8 − 1 = 7 | (4 + 8) − 2 = 10 | g's non-constant coefficients, one per revealed coefficient (c ≠ 0) |
| finals plus V, minus the final check | 4 + 1 − 1 = 4 | 4 | R^p(0, r), R^p(1, r), R^q(0, r), R^q(1, r): four independent evaluations, Z(r) ≠ 0 |
| **revealed free values** | **12** | **15** | |
| g minimum (1 + Σ round degrees) / as allocated (7k + 2) | 8 / 16 | 11 / 23 | |
| R^p + R^q (6 + 6 coefficients) | 12 | 12 | |
| **mask degrees of freedom, minimum / allocated** | **20 / 28** | **23 / 35** | |

General layer k: revealed 3k + 6, masks at least 3k + 14 (DERIVED, `a_paper_step.py`). **Pass**: no layer reveals more
than its masks hide; the map from fresh masks to revealed values is onto because each revealed coordinate has its own
mask coordinate with a nonzero coefficient. The probability that Z(r) = 0 (a parent coordinate equal to 0 or 1) is at
most 2(k − 1)/|Fp2| per layer, about 600/2^128 per block: a degenerate-mask term of the kind the approved ε_zk lists.

**One bookkeeping step the note leaves implicit, made explicit here.** The claim handed to layer k + 1 is the *masked*
p'_k(r, μ) = p_k(r, μ) + Z(r)·R^p(μ, r_last). Since R is multilinear in the child bit, R^p(μ, r_last) is a combination of
the two evaluations already used to mask the finals. So if the verifier ever learned the correction κ = Z(r)·R(μ, r_last)
in the clear, it would learn the true p_k(r, μ), a data-dependent value. The fix: the next sumcheck proves its sum
against the masked claim, with the constant κ folded into the summand, and the verifier receives κ only inside one
combined M functional c·g(r) + κ. The true claim S is then hidden by the next layer's fresh G (the CFS masked-scalar form,
`cfsViewMasked_law_eq`, PROVED for one sumcheck). The leaf claim's split across the domain zero-checks follows the same
pattern: each share is masked by its zero-check's own G, and the one check that ties the shares to the masked leaf claim
is a single combined M functional. With independent masks this adds no free revealed value (ARGUED).

**Which steps are standard and which are new.**
- Standard, and proved locally for one instance: the CFS round masking (`HidingSumcheck`, `HidingSumcheckJoint`), M's
  opening revealing mask coefficients only through the verifier's functionals (`HidingMOpening`), the openings of
  committed planes (`HidingOpening`), composing per-layer simulators that each depend only on the layer below
  (`HidingBlock.block_view_law_eq`). Published: Libra-style masking of GKR (ePrint 2019/317, abstract only).
- **New and unreviewed:** (1) Z over the parent coordinates only, sparing the child bit; tessera found the same leak and
  the same fix independently (its PR, read today: "Z_t(x) = Π runs over the non-pair variables only"), and its own
  simulator is still pending. (2) Blinding leaves for layer 1. (3) The κ bookkeeping above and the masked split of the
  leaf claim. (4) The joint argument over 25 layers plus the zero-check shares, the openings and refusals.

### 1.3 Side by side: the local design and FlashProve's masked product-tree lookup

| | Local design (`research/zkp-efficiency/experiments/logup-gkr-20261101/ZK_DESIGN_NOTE.md`) | FlashProve (AUTHORS: `docs/format/11-1-machinery.md` at `9e2bdd8f`, read through a summarizer today; tick 3) |
|---|---|---|
| Tree | One fractional tree (LogUp-GKR), leaves (1, c − v), (−m, c − t), pads, 2 blinding leaves | One product tree over 2^v key leaves α − cθ − key; 32 table-side trees, leaf 1 + b(t,c,j)(α − 1 − row value), b a multiplicity bit; identity Z = a_pad·Π_j G_j^(2^j) checked by tie sumchecks |
| Multiplicities | words, already in A (15 one-row Tab planes) | 32 bit-planes per table entry |
| What is masked | layer 1 by blinding leaves; layer k ≥ 2 finals by Libra R over parent coordinates; round messages by CFS g | "Every hidden value is sent under a mask": each sent scalar (a product level of m variables sends 2m + 5) has an entry in a committed mask row; end values are sent as value + β·mask entry; round messages also get a Libra-style hiding polynomial with 1 + sk(NV) coefficients |
| Root | (0, a·b) revealed, uniform because of r1, r2 | an end value, hidden by its mask entry; not revealed |
| Mask words per tree (2^25 leaves) | minimum 1,311 Fp2; allocated 2,607 (DERIVED, §1.2); in 48-144 M rows | about 775 pad entries for the key tree (Σ (2m + 5), m = 1..25, DERIVED from AUTHORS), plus hiding polynomials and table trees, not counted; a fractional analogue about 996 |
| How the verifier checks | every check is a linear functional of M (the project's existing M machinery) | the verifier keeps hidden(j) = shown(j) − factor(j)·mask(j) and passes one equation to the frame (§13.9, not read); level checks multiply two hidden end values, so the equation appears quadratic in mask entries (ARGUED from the summary) |
| Zero-knowledge argument | **local, unreviewed** | **machine-checked** for FlashProve's protocol (`zeroKnowledgeOnCanServe`, ≤ 2^-154 within 2^64 queries, `upstream/lean/THEOREM.md:20-24`), including its lookups, whose keys are hidden trace values and whose tables are public |
| Committed rows per 8B block, all else as A | 2,502-2,512 | 2,710-2,725 (+217 bit-plane rows for 111,028 table entries, COUNTED `results.json:14`; DERIVED) |
| tessera's objection | tessera lists "masking leaves" among rejected options without a reason on the page; the one leak it states, a masking scalar δ shared by two trees revealing d_a/d_t, does not apply: r1 and r2 are independent and s cancels inside one tree (ARGUED) | does not apply: no blinding leaves, no root sent |

**Recommendation: hybrid.** Keep the local form's mechanics, because they need only linear functionals of M, which the
project already proves hidden, and multiplicities stay one word per entry (the product form's bit-planes would breach
the 2,700-row kill line at one lookup argument per block). Adopt from FlashProve: never send the root or any end value
unmasked, account one mask coordinate per revealed value (the §1.2 table is that account), and model the joint
argument on its Lean lookup simulator (`lean/AtFullSide/Honest/K3/LookupSimulatorAtAnyFilling.lean` exists in the release
tree, COUNTED in `upstream_tree.json`; not read). If a reviewer rejects blinding leaves, replace layer 1 by tessera's
forest with a public padding tree and a masked root sumcheck (x2 leaves in a naive prover). Revisit FlashProve's full
form only if its §13.9 shows the quadratic checks cost no new commitment machinery.

### 1.4 Does either form meet P1?

The looked-up values are hidden activations and the tables are public: this is FlashProve's lookup situation too (its
keys are hidden trace values, its digit tables public), so its proof is the right precedent for the lookup sub-argument
even though its theorem's hidden set is the weights (ARGUED). Possible leaks and their cover, for the recommended form:

| Item | Leaks? | Cover |
|---|---|---|
| Multiplicities | hidden values | committed in A, opened only at zero-check terminal points under A's site masks (`HidingOpening`, PROVED per opening) |
| Tree shape, leaf count, pads | public by profile: lookups per position are fixed by the shape, not the data | inside the declared leakage (D76: the profile's shapes) |
| Root and layer-1 values | would reveal the left/right fraction sums | blinding leaves: uniform view (§1.2) |
| Finals of every layer | would reveal MLE values of hidden layers | Libra R over parent coordinates; Z(r) = 0 with probability ≤ 2(k − 1)/|Fp2| |
| The next layer's true claim | would reveal an MLE value | the κ bookkeeping (§1.2) |
| Round messages | | CFS g, PROVED for one sumcheck |
| Leaf-claim shares per domain | would reveal a domain's Σ_seg L̃_seg(z) | each masked by its zero-check's G; one combined M functional ties them (ARGUED) |
| Refusals (q_root = 0, a denominator hitting α) | data-dependent | `HidingRefusal.logup_attempt_prob_le`, (N + N')/|K|, or D66's challenge-only refusal on all admissible tuples; r1, r2 drawn nonzero add none |
| The verdict (classifier) | public by D40/D76 | declared |

**Both forms meet P1 in design; neither has a P1 proof.** FlashProve's form has a machine-checked argument for its own
protocol and hidden set; the local form has this count and the project's single-instance lemmas.

## 2. The count with helpers removed

From the recorded census (`results/zk60_effplan_20261105/census.log:218-237`) and the plane roles of cycle 6a
(`shape.rs:2562-2589`). H's 43 planes have 43 claim sites (88 = 2 x 43 + 2), so one site per H plane is ASSUMED.

**Rows that go** (base rows of 2^14 words): range helpers 2,162 data + 50 site rows (25 planes); exp/act tuple helpers
320 + 4; table helpers 30 + 30; the zero-sum pair u 2 + 2; H's proximity pair 2. **Rows that stay:** all of A (2,279
data rows including the 15 multiplicity and table planes, 222 site and proximity rows). **Rows GKR adds:** 1 row for the
blinding block, 0-4 leaf-layer extension rows in A; 48-144 M rows of 512 words (0.19-0.58 k words per token-layer).

| Variant | A | H | Rows per block | Share | Words per token-layer | Kill line 2,700 |
|---|---:|---:|---:|---:|---:|---|
| V1: range and table helpers retired, exp/act and u stay | 2,502-2,506 | 330 | 2,832-2,836 | 55.5% | 363 k | **kill** |
| V2: every lookup in the tree, u stays | 2,502-2,506 | 6 | 2,508-2,512 | 49.2% | 321-322 k | **pass** |
| V3: H retired (u not needed once the root is masked in the tree) | 2,502-2,506 | 0 | 2,502-2,506 | 49.0% | 320-321 k | **pass** |
| Product-tree form, V2 with bit-plane multiplicities | | | 2,710-2,725 | 53% | 347-349 k | **kill** |

The candidates document's figure (G3: 2,509 rows, 321 k words) is confirmed within 3 rows. Its A2 row (2,974, from 32 x
15 bit-plane rows) is replaced by the 2,710-2,725 here, which counts table entries instead of Tab rows.

**What only a Rust census run can confirm:** that each H plane owns exactly one claim site; whether A's 110 claim
sites change when the helper terms leave the zero-checks and the leaf-claim terms join; that no slot (TAB, ZS) needs rows
this count does not see; the pad rules for the new terms (`pad.rs`); the M packing of the per-layer masks; and the same
count at W16R3's layout (B1-B3), which starts from 4,859 rows. The ignored test is
`effplan_census_of_the_committed_rows_by_domain` (`range16_tests.rs:209-246`).

## 3. What this does to the plan

**Verdict on A's paper step: PASS on both kill tests** (the per-layer count fits; 2,502-2,512 rows against 2,700).
It is not a proof of zero knowledge. What would turn it into one: a written joint simulator covering the four new steps
of §1.2, reviewed by someone who did not write it, and later a Lean statement. What would kill A after all: a reviewer
showing that blinding leaves or the parent-coordinate masks leak in the joint view (fallback: tessera's forest), or the
prototype missing its speed bar.

**Next step: the single-block prototype.**
- *Built:* the masked tree in the existing CPU prototype (`research/zkp-efficiency/experiments/logup-gkr-20261101/`,
  streamed Goldilocks/Fp2 prover and verifier, 112 checks): blinding leaves, g_k and R_k in M, the κ functionals. Then, in
  a research worktree of `ops/zkp-mvp/gpu-metal/hashline`: an opt-in candidate profile string; the helpers removed from
  `protocol.rs::prove_core` (`write_helpers_w16`, `logup_sum_claim`); the H ids dropped from `HIds` /
  `Layout::for_shape`; the leaf-claim terms added to the domain zero-checks in `argument.rs`; the masks added to the M
  specs in `zk.rs`; the verifier's matching steps.
- *Checked on:* one 8B block of the synthetic D55 fixture (`run_fork_tests.rs`), witness words equal to the reference,
  verification in a fresh process, the prototype's nine negative controls plus tampering of every new message, the
  census test re-run (it confirms Part 2), and the joint-view capture gate on real captures.
- *Then timed:* a Metal kernel for the two bottom layers (the virtual layer was 26% of GKR time) and a fan-in-4 bottom
  layer, as the 2026-11-01 note asks; A/B against W16R2 on the same build, alternating order, quiet box. Kill if the
  block's proving time falls by less than x1.1.
- *Size* (ESTIMATE): CPU correctness on one block 3-4 lane-weeks; Metal timing 2-3 more. M3 Ultra under the resource
  guard; the RTX 5090 later. No ruling is needed to build it in a research worktree (D80); registering it as a profile
  needs one.

**Ranking:** unchanged (A first, then B on top of it). A is slightly stronger: its open zero-knowledge question is now four
named steps with a count that fits. The product-tree variant A2 is demoted (above the kill line at one lookup argument per
block), and the recommended masking form is the hybrid.

## Sources

Read for this step: `ZK_DESIGN_NOTE.md` (the local design); `20261101-logup-gkr-w16.md`; ticks 1 and 3 and cycle 6a of
2026-11-16; `results/zk60_effplan_20261105/census.log:218-237`; `experiments/logup-gkr-20261101/results.json`;
`formal/README.md` (the proved hiding lemmas); FlashProve's local copy (`upstream/docs/protocol.md`,
`upstream/lean/THEOREM.md`, `upstream_tree.json`). Web, no project detail sent: one fetch of FlashProve's
`docs/format/11-1-machinery.md` at commit `9e2bdd8f` (first 100,000 of 112,280 characters, through a summarizer) and one of
tessera's PR #325 page. Not read: FlashProve's §13.9 and its Lean lookup simulator; tessera's RFC-0032 text.
