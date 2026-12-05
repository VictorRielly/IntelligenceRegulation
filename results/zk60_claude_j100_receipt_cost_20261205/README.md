# J100 (LogUp and tower challenges in Fp4, Q_M 261): receipt size and prover time against profile J

Date 2026-12-05. Read-only analysis: no code, Lean or parameter changed, nothing built. Files: `j100_cost.py`
(the arithmetic, `python3 -I j100_cost.py`) and `j100_cost_output.txt` (its output). The change list is the J100
plan, `results/zk60_claude_lean_j7_fp4_20261205/RECORD.md` §4 (branch `claude/lean-j7-fp4`). The baseline is J's
measured receipt, **31,275,588 B**, from
`results/zk60_agy_b6b_speed_20261129/j_trained_qualification/JOINT_TRAINED_QUALIFICATION.json` (components: block
A/H tower 22,385,200; M 4,556,688; A 1,801,512 and H 1,099,672 at the two endpoints only; slots 721,728; joint
opening 648,400).

## 0. Short answer

| Variant | Delta a run | % of J | J100 receipt | < 50 MB (D83) |
|---|---:|---:|---:|---|
| Direct: Fp4 helpers, slots run over Fp4 values, tower geometry unchanged | +8,454,608 B | +27.0% | 39.73 MB | yes |
| (ii)/(iii): coordinates batched into the Fp2 slots, tower unchanged | +7,282,736 B | +23.3% | 38.56 MB | yes |
| (iv): Fp2 norm helpers, tower unchanged **[ESTIMATE, slot part]** | +5,137,216 B | +16.4% | 36.41 MB | yes |
| (iv) plus a tower re-geometry **[ESTIMATE]** | +2,413,248 B | +7.7% | 33.69 MB | yes |

* Every variant stays under 50 MB. **The tower is the larger part, not LogUp.** The Fp4 fold challenges make every
  folded row Fp4, which doubles the W2, W3 and BASE lanes: +4.80 MB a run, or +4.66 MB without the joint tower.
* Fp4 LogUp helpers cost +2.35 MB in the first rung (H goes from 40 to 79 wide rows). If the slots are also run
  over Fp4 values, they cost +1.19 MB more (slot messages and 16 extra mask rows). Splitting by coordinates
  removes that second part (option ii). Norm helpers (option iv) remove nearly all of the first part.
* Prover time, direct translation: about **+22 s wall (+59%)** on the measured 37.96 s. Option (iv) is about +13 s
  (+33%). Both are **ESTIMATES** made by scaling the measured J phase profile.

## 1. Where the bytes come from (the J geometry, from the code)

* **H at J.** H's data rows are 2 × Σ rows over the H planes: one (real, imaginary) pair per LogUp helper plane
  (`ops/zkp-mvp/gpu-metal/hashline/src/private_block/layout.rs:1346-1353`, `shape.rs:2600-2620`). This gives 2516
  rows of 2^14 words and 44 claim sites. In the B6b tower this becomes 40 wide rows of 2^20
  (`block_compact.rs:66-73`, `wide/wide_claim.rs:48-66`), plus 2 extension lanes for the fold mask U
  (`wide/row_fold/native.rs:465-472`). A is 36 rows. The A∪H union is 76 rows, which takes 7 fold rounds.
  Each first-rung query opens 78 words (`trained_receipt.py tower_limit`, in
  `results/zk60_astra_20261026/app_small_receipt_20261129/`).
* **Middle blocks do not open H directly.** A and H are opened only through the block tower. The H openings in the
  receipt (1.10 MB) belong to the two endpoint stages, and the J100 plan keeps those in Fp2 (RECORD §1(a)).
* **Later rungs** (`native.rs:465-472`): W2 and W3 have (rows + 1) × 2 lanes with 33 logical rows, so 68 lanes.
  BASE has rows × 2 lanes with 1 row. The BASE response is 2048 + 120 Fp2 words. Fold messages are `[Fp2; 2]` per
  round plus one Fp2 mask sum (`multiproof/src/wide.rs:69-79`).
* **Slots.** The words are Σ(1 + rounds × (degree + 1) + terminals), 16 B each
  (`shape.rs:2896`). The Shieldstral schedule is checked exactly in the script: 1709 words = 27,344 B per block.
  Eight slots read helpers: LZC, DZC, QZC, KVZC, SZC, FZC, TAB and ZS (730 of the 1709 words).
* **M.** There are 2 rows per slot plus 4, so 50 rows (`shape.rs:2930`). A column costs 8 + 8·mRows + 32 + 12·32 B.

## 2. Itemised delta, direct translation (bytes per block, per run of 26 blocks, % of 31,275,588 B)

| Item | per block | per run | % |
|---|---:|---:|---:|
| (a1) H in Fp4. Today each helper is 2 base words; in Fp4 it is 4. H grows from 40 to 79 wide rows and U from 2 to 4 lanes, so each query opens 119 words instead of 78. That is +41 words × 8 B × 275 queries. Merkle paths are unchanged: same trees, same positions, the leaves are wider. The A∪H union of 115 rows still fits in 2^7, so the first rung keeps its 7 rounds. The Lean fact `76 ≤ 2^kr` (ClaimHC) becomes 115 ≤ 2^7. | 90,200 | 2,345,200 | 7.50 |
| (a2) The 8 LogUp slots run over Fp4 values. Rounds and degrees are unchanged; each coefficient is 32 B instead of 16 B; the claims are Fp4; the 44 H terminals are Fp4. | 12,384 | 321,984 | 1.03 |
| (a3) An Fp4 slot message needs an Fp4 mask: 2 more base rows for each of the 8 slots, so M goes from 50 to 66 rows. Cost: 16 rows × 8 B × 261 columns. This is exact, because path sharing does not touch it. | 33,408 | 868,608 | 2.78 |
| (b1) First-rung fold: 7 messages and the mask sum in Fp4 | 240 | 6,240 | 0.02 |
| (b2) W2: 68 → 136 lanes × 138 queries, plus the fold messages | 75,280 | 1,957,280 | 6.26 |
| (b3) W3: 68 → 136 lanes × 120 queries, plus the fold messages | 65,488 | 1,702,688 | 5.44 |
| (b4) BASE: response of 2168 words at 32 B, lanes 2 → 4 in both trees | 38,544 | 1,002,144 | 3.20 |
| (b5) Joint tower, stage 27, once. Source U lanes 30 → 32 (+4,576), W2 68 → 136 (+65,488), W3 36 → 72 (+34,736), BASE (+38,544). | n/a | 143,344 | 0.46 |
| (c) Mask checks 256 → 261: 5 × 824 B. These columns carry 66 rows if (a3) applies, which is counted in (a3). | 4,120 | 107,120 | 0.34 |
| **Total** | **319,664** | **8,454,608** | **27.03** |

(d) The other items in the §4 list carry no receipt bytes: the two-squeeze K4 draws, the BAT and bind draws, the
`m2` 64 → 66 index squeezes, the header squeeze counts and the profile string.

Not in J100: if the stage-in/out LogUp were also moved to Fp4 helpers, the endpoint H openings would grow by about
**+0.23 MB** (upper estimate).

## 3. Alternatives

* **(i) Fp4 helper columns as 4 base limbs.** This is the direct translation in §2: +8.45 MB.
* **(ii) Split by coordinates. This is cheaper than running the slots over Fp4.** A constraint
  h·(α − a) − 1 = 0 in Fp4 is equivalent to two Fp2 constraints, C0 = h0·c0 + U·h1·c1 − 1 and
  C1 = h0·c1 + h1·c0, where h = h0 + V·h1 and α − a = c0 + V·c1. Both can go into the slot's existing Fp2 random
  combination. A nonzero (C0, C1) survives the combination except with probability about 1/p², the same as any
  batched constraint today. The slot then stays an Fp2 sumcheck, so its messages, degree and M masks are
  unchanged. Only the 44 H terminals and the value-0 sum claim gain their second coordinate (+720 B a block).
  Total **+7.28 MB (+23.3%)**. H, (a1), is unchanged from (i).
* **(iii) Two Fp2 LogUp repetitions.** This has the bytes of (ii): two Fp2 helpers per looked column occupy the
  same 4 base words, and the two zero-checks batch into one Fp2 slot. **Soundness condition:** (α1, α2), and the
  β and γ pairs, must be drawn in ONE two-wide Fiat–Shamir step. That is the same rule as the RECORD's
  `cRd_W2_reads` finding. Drawn in one step, the error is ((N + 2M)/p²)² ≈ 2^-205.6 per block. Drawn as two
  separate steps, a prover can grind each repetition on its own, and the round-by-round error stays about
  (N + 2M)/p² per step: **no gain under Fiat–Shamir**. The Lean side would also need a new two-instance argument,
  because the RECORD's K4 LogUp theorem would not apply.
* **(iv) Challenges in Fp4 with Fp2 helpers. Cheapest LogUp option found; not in the code; needs its own design and
  Lean proof.** Keeping h = 1/(α − a) in Fp2 is impossible, since that value is in Fp4. But
  1/(α − a) = conj(α − a) · h′, where h′ = 1/N(α − a) and N(α − a) = c0² − U·c1² is in Fp2. Commit h′ (Fp2, the
  same H size as today) and use these checks:
  * zero-check h′ · N(α − a) = 1, which is an Fp2 constraint of degree 2 higher in the committed planes for paired
    helpers and 1 higher for single helpers;
  * the Fp4 LogUp identity Σ conj(α − a_i)·h′_i = Σ_t conj(α − t)·g′_t, read as its two Fp2 coordinates
    Σ c0·h′ = Σ c0·g′ and Σ c1·h′ = Σ c1·g′.

  Soundness: the zero-check fixes h′_i·conj(α − a_i) = 1/(α − a_i) exactly, so this is LogUp at α ∈ K4 with the
  RECORD's error (N + 2M)/p^4. Costs:
  * H only gains the U fold-mask lanes (+4,400 B a block).
  * The six zero-check slots gain at most 2 degrees each (+3,680 B), and the sums add about 20 words. Total
    about +8.4 KB a block, **+5.14 MB a run (+16.4%)** including the tower. The slot part is an ESTIMATE.
  * The degree rise moves the Sc term by about 0.5 bit (around 2^-112), which is negligible for C.
  * Open items: (1) the two coordinate sums are quadratic, so they move from today's single all-ones linear claim
    into the zero-check slots as per-domain partial sums. Those sums must be masked by per-domain zero-sum masks,
    as `u` is today, or they leak a function of the private multiset. (2) The paired helpers need the degree-5
    form h″·N(α − a)·N(α − b) = 1. (3) The Rust list in RECORD §4.2 item 3 changes from "Fp4 helpers" to
    "Fp2 norm helpers".
* **Tower re-geometry. ESTIMATE; geometry not designed in detail.** The tower cost comes from keeping 33 logical
  rows per rung while each lane doubles. One alternative: W2 at width 2^16 with code 2^19 (17 rows, 72 lanes,
  5 rounds), W3 at width 2^12 with code 2^17 (17 rows, 72 lanes), and BASE as 3 rows × 2048 in Fp4. The rates
  stay the same, so the column terms stay about the same; the fold terms are negligible at p^4. The block
  W2/W3/BASE cost would be about 74.5 KB instead of 179.3 KB, saving about 2.72 MB a run. Combined with (ii):
  +4.56 MB, 35.83 MB. Combined with (iv): +2.41 MB, 33.69 MB. The Lean column-term arithmetic of RECORD §1(c)
  would have to be redone for the new geometry.

## 4. Prover and verifier time (ESTIMATES; no J100 measurement exists)

These scale the measured J phase profile
(`results/zk60_agy_b6b_speed_20261129/j_phase_profile/J_HEAD_PHASE_PROFILE.md`: 37.962 s wall and 166.4 CPU-s
over 26 blocks).

* `source_H` wide commit: 8.566 s, 36.2 CPU-s. The word-proportional steps (pack, alloc, prepare, NTT, BLAKE3
  column hash) scale ×1.98 at 83/42 lanes; salt and Merkle scale by leaves and do not change. **+5.4 s, +26 CPU-s.**
  The hash work is (83 − 42) × 2^21 more words hashed per block.
* `first_fold`: 2.936 s. It now folds 115 rows instead of 76, and an Fp4 × base product costs 4 base
  multiplications instead of 2, so ×3.03. **+6.0 s.**
* `w2_add_terms`: 4.25 s, 33.5 CPU-s. W2 encoding is proportional to the lanes, ×2. **+4.2 s.** This is also the
  CPU guest verifier's largest phase, 4.21 s of 11.95 s, so the **verifier gains about +4.2 s** too.
* W2 commit hashing, W3, W4 and BASE ×2: **+3.5 s.**
* LogUp helper arithmetic: an Fp4 Karatsuba product is about 9 base multiplications against 3 for Fp2, about 3×
  on N_lk ≈ 34.9 M looked entries per block. The helpers are inside `other_block_marks`, 0.814 s.
  **≤ +1.6 s.**
* LogUp slots: **+1.6 s** if they run over Fp4. This is about 0 under (ii).
* **Total: about +22 s wall (+59%), +98 CPU-s (+59%).** Option (iv) is about +13 s (+33%): H does not grow, and
  the first fold doubles only in arithmetic. The tower re-geometry would remove most of the W2 and W3 encoding
  growth (estimate).

## 5. Recommendation

1. J100 fits D83 under every variant. Even the direct translation is 39.7 MB, under 50 MB.
2. Do not run the LogUp slots over Fp4 values. Take option (ii): split by coordinates and batch into the existing
   Fp2 slots. It saves 1.17 MB a run and the M rows, and it adds no new soundness term beyond one batching draw.
   Only (a1), the H commitment, remains.
3. Before any Rust, ask the J100 Lean lane to decide on (iv), the norm helpers. It removes the H doubling: 2.15 MB a run
   less than (ii) and about 9 s less prover time (estimate). Its soundness reduces to the RECORD's K4 LogUp bound. Its ZK needs masked
   per-domain partial sums, which is a design item.
4. The tower is the main cost, 4.8 MB. Count a re-geometry of W2, W3 and BASE (wider rows, fewer logical rows)
   before the tower's Rust is written. The estimate saves about 2.7 MB a run and most of the W2 encoding growth.
5. Do not adopt (iii) unless its two draws share one Fiat–Shamir step. In bytes it equals (ii), and with separate
   steps it gains nothing under Fiat–Shamir.

Assumptions to check: the Shieldstral slot schedule is the W16R2 recount's, with +1 degree on SS, SSM and DZC
(verified against the 27,344 B per block); the joint tower's source rows are base-field data apart from U; the
(iv) slot growth (+2 degrees on all six zero-checks) is an upper estimate; and the M extra columns use the
full-path 824 B figure, which is an upper bound because path sharing makes the measured M smaller.
