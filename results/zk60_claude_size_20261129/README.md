# B6b joint-view rank test (toy)

A falsifier, not a proof. It checks the hiding claims for B6b's first fold and code switch at toy sizes, on the
geometry of Sol's code in `results/zk60_sol_20261105_w16r3/b6b/` (`row_fold.rs`, `row_fold/switch.rs`,
`wide_claim.rs`). Method of `results/zk60_effplan_20261105/b6/model.py` section 5 (B6 design 5.4).
It tests point 3 of the co-coordinator's proof-size entry of 2026-11-29 in `ops/zkp-mvp/RECOVERY_COORDINATION.md`.

Run: `python3 -I b6b_joint_view_toy.py` (standard library only, about 1 s). Output: `b6b_joint_view_toy.out.txt`.

## Result [MODEL, exact arithmetic, 4 challenge draws per configuration, two geometries]

**No surprise.** P-H, P-sep and I-zerofill hid at every draw in both geometries. Every control leaked at every
draw. Every honest verifier equation held, in every configuration and draw (25 to 35 equations a run).

| Configuration | G1 hidden / deficit | G2 hidden / deficit |
|---|---|---|
| P-H: U as an extra row of H's tree, with q1 pads, outside the fold domain | 4/4 / 0 | 4/4 / 0 |
| P-sep: U in its own Fp2 oracle with t1 pads | 4/4 / 0 | 4/4 / 0 |
| I-zerofill: W2's unused cells zero, t2 = q2 | 4/4 / 0 | 4/4 / 0 |
| N-sep0: U oracle without pads | 0/4 / 4 | 0/4 / 6 |
| N-noU: U = 0 | 0/4 / 6 | 0/4 / 12 |
| N-fill: W2's unused cells zero, t2 = q2 + 1 | 0/4 / 6-7 | 0/4 / 8 |
| N-t2: uniform fill, t2 = q2 + 1 | 0/4 / 5-6 | 0/4 / 7 |
| N-nomask: published values without the compact pairs | 0/4 / 6 | 0/4 / 10 |
| N-q1: t1 = q1 + 1 | 0/4 / 5 | 0/4 / 6 |
| N-revealU: U at the fold point published | 0/4 / 2 | 0/4 / 2 |
| N-noBASEmask: BASE without M\*, R\* | 0/4 / 18 | 0/4 / 18 |
| N-noU2 (extra): W2's fold without U2 | 0/4 / 4 | 0/4 / 6 |

The deficit is rank([R|W]) − rank(R) over F_p: the number of independent F_p combinations of the witness the view
reveals (an Fp2 value counts as two). A mutation self-test (the carried folded pads replaced by zero in W2) makes
seven equations fail, so the equations are not vacuous.

## What is modelled
- F_65537 and Fp2 = F_p[u]/(u² − 3) (3 is a non-residue, checked by Euler's criterion; the real code uses u² = 7 over Goldilocks).
- Coefficient-form coset code exactly as `generator_at`: symbol = Σ m_j z^j + (z^n − 1) Σ pad_j z^j on 3·⟨w_N⟩;
  the script checks the encoder against that formula and against the polynomial product.
- G1: A 2 rows, H 2 rows of 16 base cells, q1 = t1 = 2, k = 2; A 2 sites, H 1 site, plus H's zero-sum balance claim
  (the witness is parameterised so the balance holds). G2: A 3 rows, H 2 rows (k = 3, three absent zero rows),
  q1 = t1 = 3, A 3 sites (one cube spans two rows), H 2 sites, the balance.
- Site pairs as `Layout::mask_pair`: two base cells after the message, coefficients (cm, u·cm), cm ≠ 0.
- The fold as `row_fold::prove`: Fp2 batching weights, eps, U(x) = c + Σ (a_i x_i + b_i x_i²), `Mask::total`,
  `Mask::round`, messages [constant, quadratic], `advance`, `first_fold`/`shrink` on message and pads, MSB-first eq.
- W2 as `Geometry::pack`: folded message, carried folded pads, an auxiliary segment (U's words and U's pads), uniform
  fill; fresh pads q2 per row; width 8. W2's claims: the carried target (weights of `carried_target_weight`), one
  source generator claim per position (`source_generator_weight`), and one U generator claim per position.
- Closing W2: BAT with Fp2 weights; a second masked fold with U2 (U2 in its own oracle F: U2's words, uniform fill,
  q2 pads, read at W2's positions; algebraically the same as an extra row of W2's tree outside the fold domain);
  BASE as model.py: masking oracles M\*, R\* for the folded W2 row and for F, t\*, λ, M′ and R′, checks at W2's positions.

## What is abstracted
Merkle hashing, roots and salts (treated as hiding); Fiat-Shamir (challenges are fixed random draws);
positions drawn without replacement; the per-row RS pad count equals the positions read unless a control says otherwise.

## Layout note for P-H (not a hiding result)
If U rides in H's tree, its words are base cells (real, imaginary). A generator claim on that row is F_p-linear in
the real and imaginary parts, which is not Fp2-linear in a packed Fp2 word. So W2's auxiliary segment must hold the
2(2k+1) base cells and the row's q1 pads, and the carried target needs weight w on a word's real cell and u·w on its
imaginary cell. `carried_target_weight` as written (weights 1, x_i, x_i² on 2k+1 Fp2 words) fits P-sep; applied to
the P-H layout the carried claim fails (the script shows it). `source_generator_weight` gives the auxiliary cells
weight zero, so the U claims need their own weights (the toy supplies them). Both placements hide in the toy.

## What the toy does not cover
- Merkle hiding, Fiat-Shamir, sampling with replacement, and Goldilocks-sized fields.
- More than one switch; real widths (2^20) and counts (275 positions); the 32-block joint view and the join.
- A soundness check of any kind; malicious provers.
- The installed slot schedule and real claim shapes; only toy cubes are claimed.
- That the rank criterion at these sizes carries over: each control shows the toy can see a leak, not that the real
  geometry has no other one.

## The joint boundary J: one plane in three places (`b6b_joint_boundary_toy.py`, `.out.txt`)
Tests section 4's open obligation in `docs/zkmatrix-poc/ZK60_SIZE_JOINT_BOUNDARY_20261129.md`. [MODEL, 4 draws each, 0.7 s]
- **Dependence.** B is 16 witness cells. The same unknowns are block k's row 1 (its output), block k+1's row 0 (its
  input) and J's row 0; block k+1's row 1 is a public linear image L(B)_j = B_j + 2·B_(j+1 mod 16). Other block data
  are free witness cells (a non-linear dependence is not expressible here; free cells give a stronger test).
- **J:** rows B, a second plane B2, and the pair row (3 sites, then uniform fill) in the fold domain (k = 2); U as a
  real-part row and an imaginary-part row outside it, each with pads. J publishes block k's outgoing claim and block
  k+1's incoming claim on B, and one claim on B2, each with its own J pair.
- **Blocks:** each block publishes its own site claim on its copy of B at the same point (with its own pair, in its
  own tree) and one claim on its private row. U in one extra row (as P-H). Each of the three trees has its own pads
  (q1 = t1 = 2), first fold, switch, W2 BAT, U2 fold and BASE, exactly as in the first toy.

| Configuration | Hidden | Deficit |
|---|---|---|
| honest | 4/4 | 0 |
| J's site values without pairs | 0/4 | 6 |
| block k's first fold without U | 0/4 | 4 |
| J opened at t1 = q1 + 1 | 0/4 | 2 |
| J's two claims on B sharing one pair | 0/4 | 2 |
| extra: block k+1 without U / J without U / block k+1 at t1 = q1 + 1 | 0/4 | 6 / 4 / 3 |

**No surprise:** the three-place joint view hides, and every control leaks. All 77 to 81 honest equations held in
every run. Not modelled: how the two published values of one point (J's and the block's) are tied by the verifier.

## Slot mask g in an H row (`b6b_slot_mask_toy.py`, `.out.txt`) [MODEL, 4 draws each, about 1 s]
Linear slot S = Σ T(x)w(x) (T private, w public) with the masked sumcheck of hashline `zk.rs` (b)(i)-(ii): g with a',
Fp2 coefficients, S + cG sent, the last-round extension. The masked terminal m_T = (1−ρ_y)T~(ρ) + ρ_y(a + u·b) is published,
its pair in H. g's 12 coefficients (real, imaginary) sit in an H row whose other cells are H data. g(ρ), derived by
the verifier from the final round, is an H claim with no pair. Then H's fold with U, the switch and closing.
- **Hide:** honest (0). **Leak, as expected:** G sent too (1), m_T without its pair (2), H's fold without U (2).
- **Surprises (expected to leak, hid):** g without a' (0), and g's row read one past its pads (0), also two past (0).
  The slack explains it: m_T's pair keeps g(ρ) uniform here, so a' is spare randomness (2 F_p dims) that absorbs up
  to two extra reads of g's row. Taking both away leaks: no a' with one extra read (1); three extra reads (1).
  So a' is not load-bearing for one linear slot. It may be for Gamma (a sent functional of several slots' masks),
  which this toy does not model. Do not drop a' on this evidence.
- **Extra:** g with base-field coefficients leaks (10): stored in H, g needs both its real and imaginary parts.
- **Toy artefact, shown as variants:** if the rest of g's row is uniform fill, no a', a thin row and no U all hide.
  Real rows hold data, so the main rows use data.
- All 34 to 37 honest equations held in every run. Not modelled: Gamma, product slots (f = T1·T2), several slots.
