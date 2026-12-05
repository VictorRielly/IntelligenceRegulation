/-
D102 step 7, lane J7 closure, session 12, item 2: **the run endpoint's total error as an explicit sum, its concrete
`M` term evaluated, and the finding that the 97-bit target is out of reach of the endpoint as composed**.

* `jcQk`: block `k`'s prover budget exactly as `RunBrM4H.jrun_knowledge_4bNHM` writes it (`qa`, the run header's
  length, IN-C's length, the replayed budgets `Qb j` of the blocks before `k`).
* `jcTot`: the endpoint's right-hand side with every term NAMED: run level `εJ`, `εIn`, `εOut`; per block (zones
  separate) `εF k` (first rung), `εL k` (later rungs), `εM k` (`M`), `εSc k`, `εRel k`, `εLk k`, and the IO slots
  `εIO k`. `jcTot_eq`: the endpoint's right-hand side IS `jcTot` at `εM k := jMEps 34 23 (jcQk … k)` and the
  `JcBlk4NH` terms (a definitional restatement; the final instantiation is one substitution).
* `jcMEps_le` (UPPER evaluation of the concrete `M` term at `|K| = p²`): `jMEps 34 23 q ≤ (q + 3)·2^-106 + 2·2^-100`
  for `q ≤ 2^60`. `jcTot_le`: `jcTot` under per-term numeric bounds (the remaining symbolic terms as parameters).
* **FINDING** (lower evaluation): `jcMask_lb` (`maskEps ≥ (3071/4096)^256 ≥ 2^-107`, the proximity round's 256
  queries), `jcMEps_lb` (`jMEps k S q ≥ q·2^-107`), `jcQbJH_ge` (each installed block's replayed budget is at least
  `4683` queries: two absorbs, `16`, the cap `1551` three times, `12`), `jcQk_ge` (`q_k ≥ 4683·k`), `jcM25_ge`
  (block 25's `M` term alone is at least `2^-91`), **`jcTot_gt97`**: for EVERY value of every other term, every
  adversary budget `qa` (also `qa = 0`) and every run header, the endpoint's total exceeds `2^-97`. The per-block
  `M` charge `q_k·maskEps` counts the replayed verifier queries of every earlier block, and `Σ_k q_k ≥ 1.5·10^6`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `q = 117075 = 25·4683` the lower evaluation exceeds `2^-97`; failure
fixture `jcLb_zero`: at `q = 0` it does not (the bound depends on `q`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
import ZK60Formal.FSComposeBlock
import ZK60Formal.ExecOpeningFS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Budget97

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBlk4NH
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The sum, named -/

section Sum

/-- **Block `k`'s prover budget** as `jrun_knowledge_4bNHM` writes it: the adversary's `qa`, one, the run header's
length `hl`, two plus IN-C's length `il`, and the replayed budgets `Qb j` of the blocks before `k`. -/
def jcQk (qa hl il : ℕ) (Qb : ℕ → ℕ) (k : ℕ) : ℕ :=
  qa + (1 + (hl + ((2 + il) + ∑ j ∈ Finset.range k, Qb j)))

/-- **The endpoint's total error, every term named**: run level `εJ`, `εIn`, `εOut`; per block `k < 26` the first
rung `εF k`, the later rungs `εL k`, `M`'s `εM k`, the slots' `εSc k`, the relations' `εRel k`, the lookups' `εLk k`;
the IO slots' `εIO k` (a separate zone). -/
noncomputable def jcTot (εJ εIn εOut : ℝ≥0∞) (εF εL εM εSc εRel εLk εIO : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  εJ + εIn + εOut + ∑ k ∈ Finset.range blocks, (εF k + εL k + εM k + εSc k + εRel k + εLk k)
    + ∑ k ∈ Finset.range blocks, εIO k

/-- **The endpoint's right-hand side is `jcTot`** (`jrun_knowledge_4bNHM`'s bound, with its `JcBlk4NH` terms
`eSc`, `eRel`, `eLk`, `eIO` read as the functions `gSc`, … of the block and the budget). -/
theorem jcTot_eq (εJ εIn εOut : ℝ≥0∞) (εF εL : ℕ → ℝ≥0∞) (qa hl il : ℕ) (Qb : ℕ → ℕ)
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    (gSc gRel gLk gIO : (k : ℕ) → k < blocks → ℕ → ℝ≥0∞) :
    εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εF k + εL k
          + jMEps (K := K) 34 23 (qa + (1 + (hl + ((2 + il) + ∑ j ∈ Finset.range k, Qb j))))
          + (if h : k < blocks then gSc k h (qa + (1 + (hl + ((2 + il) + ∑ j ∈ Finset.range k, Qb j)))) else 0)
          + (if h : k < blocks then gRel k h (qa + (1 + (hl + ((2 + il) + ∑ j ∈ Finset.range k, Qb j)))) else 0)
          + (if h : k < blocks then gLk k h (qa + (1 + (hl + ((2 + il) + ∑ j ∈ Finset.range k, Qb j)))) else 0))
        + ∑ k ∈ Finset.range blocks,
          (if h : k < blocks then gIO k h (qa + (1 + (hl + ((2 + il) + ∑ j ∈ Finset.range k, Qb j)))) else 0)
      = jcTot εJ εIn εOut εF εL (fun k => jMEps (K := K) 34 23 (jcQk qa hl il Qb k))
          (fun k => if h : k < blocks then gSc k h (jcQk qa hl il Qb k) else 0)
          (fun k => if h : k < blocks then gRel k h (jcQk qa hl il Qb k) else 0)
          (fun k => if h : k < blocks then gLk k h (jcQk qa hl il Qb k) else 0)
          (fun k => if h : k < blocks then gIO k h (jcQk qa hl il Qb k) else 0) := rfl

/-- **Block `k`'s `M` term is part of the total** (every term is nonnegative). -/
theorem jcTot_ge_M (εJ εIn εOut : ℝ≥0∞) (εF εL εM εSc εRel εLk εIO : ℕ → ℝ≥0∞) (k : ℕ) (hk : k < blocks) :
    εM k ≤ jcTot εJ εIn εOut εF εL εM εSc εRel εLk εIO := by
  unfold jcTot
  have h1 : εM k ≤ εF k + εL k + εM k + εSc k + εRel k + εLk k :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have h2 : εF k + εL k + εM k + εSc k + εRel k + εLk k
      ≤ ∑ k ∈ Finset.range blocks, (εF k + εL k + εM k + εSc k + εRel k + εLk k) :=
    Finset.single_le_sum (f := fun k => εF k + εL k + εM k + εSc k + εRel k + εLk k) (fun _ _ => bot_le)
      (Finset.mem_range.mpr hk)
  exact h1.trans (h2.trans (le_add_self.trans le_self_add))

/-- **`jcTot` under per-term numeric bounds** (`total_mono`'s form): each named term within its bound gives the total
within the same sum of bounds. -/
theorem jcTot_le {εJ εIn εOut bJ bIn bOut : ℝ≥0∞} {εF εL εM εSc εRel εLk εIO bF bL bM bSc bRel bLk bIO : ℕ → ℝ≥0∞}
    (hJ : εJ ≤ bJ) (hIn : εIn ≤ bIn) (hOut : εOut ≤ bOut) (hF : ∀ k < blocks, εF k ≤ bF k)
    (hL : ∀ k < blocks, εL k ≤ bL k) (hM : ∀ k < blocks, εM k ≤ bM k) (hSc : ∀ k < blocks, εSc k ≤ bSc k)
    (hRel : ∀ k < blocks, εRel k ≤ bRel k) (hLk : ∀ k < blocks, εLk k ≤ bLk k)
    (hIO : ∀ k < blocks, εIO k ≤ bIO k) :
    jcTot εJ εIn εOut εF εL εM εSc εRel εLk εIO ≤ jcTot bJ bIn bOut bF bL bM bSc bRel bLk bIO := by
  unfold jcTot
  refine add_le_add (add_le_add (add_le_add (add_le_add hJ hIn) hOut) (Finset.sum_le_sum fun k hk => ?_))
    (Finset.sum_le_sum fun k hk => hIO k (Finset.mem_range.mp hk))
  have hk' := Finset.mem_range.mp hk
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hF k hk') (hL k hk')) (hM k hk'))
    (hSc k hk')) (hRel k hk')) (hLk k hk')

end Sum

/-! ## 2. The concrete `M` term: upper and lower evaluation -/

section MEval

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- `4096^256 ≤ 3071^256·2^107`: the proximity round's miss probability `(3071/4096)^256` is at least `2^-107`. -/
theorem jcMaskFar_nat : 1 * (2 ^ 12) ^ 256 ≤ (2 ^ 12 - (1024 + 1)) ^ 256 * 2 ^ 107 := by
  rw [show (256 : ℕ) = 128 * 2 from rfl, pow_mul, pow_mul]
  norm_num

/-- **`M`'s error is at least `2^-107`** at every `k`, `S` (its proximity round's term `(3071/4096)^256`). -/
theorem jcMask_lb (k S : ℕ) : (2⁻¹ : ℝ≥0∞) ^ 107 ≤ maskEps (K := K) k S := by
  unfold maskEps
  refine le_max_of_le_right (le_max_of_le_right ?_)
  rw [mul_one]
  refine le_max_of_le_left ?_
  rw [Fintype.card_fin, natCast_div_pow, inv_two_pow_eq]
  exact natCast_div_le_div (by positivity) (by positivity) jcMaskFar_nat

/-- **The `M` term is at least `q·2^-107`** (its first summand `q·maskEps`). -/
theorem jcMEps_lb (k S q : ℕ) : (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 107 ≤ jMEps (K := K) k S q := by
  refine le_trans (mul_le_mul' le_rfl (jcMask_lb (K := K) k S)) ?_
  unfold jMEps
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))

/-- The two collision terms of `jMEps` at the header's width. -/
theorem jcMColl1_le {q : ℕ} (hq : q ≤ 2 ^ 60) :
    collBound (q + 2 ^ 20 + 1) Dig + collBound (q + 2 ^ 20 + 1 + 1) Dig ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
  have hDg : Fintype.card Dig = Fintype.card Dg := card_dig
  have e1 : collBound (q + 2 ^ 20 + 1) Dig = collBound (q + 2 ^ 20 + 1) Dg := by unfold collBound; rw [hDg]
  have e2 : collBound (q + 2 ^ 20 + 1 + 1) Dig = collBound (q + 2 ^ 20 + 1 + 1) Dg := by unfold collBound; rw [hDg]
  rw [e1, e2]
  exact collBound_pair_le ((Nat.add_le_add (Nat.add_le_add hq (le_refl _)) (le_refl 1)).trans (by norm_num))

/-- The extraction-failure term of `jMEps` at `M`'s `256` columns of depth `12`. -/
theorem jcMColl2_le {q : ℕ} (hq : q ≤ 2 ^ 60) :
    collBound (q + 256 * (12 + 2)) Dig
        + ((2 * (q + 256 * (12 + 2)) * (q + 256 * (12 + 2)) + (1 + 1) * (q + 256 * (12 + 2)) : ℕ) : ℝ≥0∞)
          / Fintype.card Dig
      ≤ (2⁻¹ : ℝ≥0∞) ^ 100 := by
  have hD : Fintype.card Dig = 2 ^ 256 := by
    rw [card_dig]
    simp
  unfold collBound
  rw [ENNReal.div_add_div_same, ← Nat.cast_add, inv_two_pow_eq, hD]
  refine natCast_div_le_div (by positivity) (by positivity) ?_
  have hQ : q + 256 * (12 + 2) ≤ 2 ^ 61 :=
    (Nat.add_le_add hq (by norm_num : 256 * (12 + 2) ≤ 2 ^ 60)).trans (by norm_num)
  have h1 : (q + 256 * (12 + 2)) * (q + 256 * (12 + 2) - 1) / 2 ≤ 2 ^ 61 * 2 ^ 61 :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul hQ ((Nat.sub_le _ 1).trans hQ))
  have h2 : 2 * (q + 256 * (12 + 2)) * (q + 256 * (12 + 2)) + (1 + 1) * (q + 256 * (12 + 2))
      ≤ 2 * 2 ^ 61 * 2 ^ 61 + 2 * 2 ^ 61 := by
    have h3 : (1 + 1) * (q + 256 * (12 + 2)) ≤ 2 * 2 ^ 61 := Nat.mul_le_mul_left 2 hQ
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ) hQ) h3
  calc ((q + 256 * (12 + 2)) * (q + 256 * (12 + 2) - 1) / 2
        + (2 * (q + 256 * (12 + 2)) * (q + 256 * (12 + 2)) + (1 + 1) * (q + 256 * (12 + 2)))) * 2 ^ 100
      ≤ (2 ^ 61 * 2 ^ 61 + (2 * 2 ^ 61 * 2 ^ 61 + 2 * 2 ^ 61)) * 2 ^ 100 := by gcongr
    _ ≤ 1 * 2 ^ 256 := by norm_num

/-- **The concrete `M` term, evaluated** (`|K| = p²`, `34` functionals, `S = 23`, `q ≤ 2^60`):
`jMEps 34 23 q ≤ (q + 3)·2^-106 + 2·2^-100`. -/
theorem jcMEps_le (hK : Fintype.card K = gP ^ 2) {q : ℕ} (hq : q ≤ 2 ^ 60) :
    jMEps (K := K) 34 23 q
      ≤ ((q + 3 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + ((2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 100) := by
  have hm := maskEps_le (K := K) hK (k := 34) (S := 23) (by norm_num) (by norm_num)
  have h1 := jcMColl1_le hq
  have h2 := jcMColl2_le hq
  unfold jMEps
  calc (q : ℝ≥0∞) * maskEps (K := K) 34 23 + 3 * maskEps (K := K) 34 23
        + collBound (q + 2 ^ 20 + 1) Dig + collBound (q + 2 ^ 20 + 1 + 1) Dig
        + (collBound (q + 256 * (12 + 2)) Dig
          + ((2 * (q + 256 * (12 + 2)) * (q + 256 * (12 + 2)) + (1 + 1) * (q + 256 * (12 + 2)) : ℕ) : ℝ≥0∞)
            / Fintype.card Dig)
      = ((q : ℝ≥0∞) * maskEps (K := K) 34 23 + 3 * maskEps (K := K) 34 23)
        + (collBound (q + 2 ^ 20 + 1) Dig + collBound (q + 2 ^ 20 + 1 + 1) Dig)
        + (collBound (q + 256 * (12 + 2)) Dig
          + ((2 * (q + 256 * (12 + 2)) * (q + 256 * (12 + 2)) + (1 + 1) * (q + 256 * (12 + 2)) : ℕ) : ℝ≥0∞)
            / Fintype.card Dig) := by ring
    _ ≤ ((q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + 3 * (2⁻¹ : ℝ≥0∞) ^ 106) + (2⁻¹ : ℝ≥0∞) ^ 100
        + (2⁻¹ : ℝ≥0∞) ^ 100 := by gcongr
    _ = ((q + 3 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 106 + ((2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 100) := by
        push_cast
        ring

end MEval

/-! ## 3. The finding: the composed endpoint's total exceeds `2^-97` -/

section Finding

variable {L : ℕ} {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first0 : SrcC → FirstBlock FP)

/-- **Each installed block's replayed budget is at least `4683` queries** (the two `pb-run-*` absorbs, `16`, the cap
`1551` three times and the terminal part's `12`), for every `FirstOC`. -/
theorem jcQbJH_ge (F : FirstOC L SrcC FP) (j : ℕ) :
    4683 ≤ jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F j := by
  simp only [jcQbJH, jcTermBH, jcNBJ_fun]
  omega

/-- **Block `k`'s budget is at least `4683·k`** whenever every replayed budget is at least `4683`. -/
theorem jcQk_ge (qa hl il : ℕ) (Qb : ℕ → ℕ) (hQ : ∀ j, 4683 ≤ Qb j) (k : ℕ) : 4683 * k ≤ jcQk qa hl il Qb k := by
  have hs : 4683 * k ≤ ∑ j ∈ Finset.range k, Qb j := by
    calc 4683 * k = ∑ _j ∈ Finset.range k, 4683 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.range k, Qb j := Finset.sum_le_sum (fun j _ => hQ j)
  unfold jcQk
  omega

/-- `2^16·2^-107 = 2^-91`. -/
theorem jcPow91 : ((2 ^ 16 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 107 = (2⁻¹ : ℝ≥0∞) ^ 91 := by
  rw [show (107 : ℕ) = 16 + 91 from rfl, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- `2^-97 < 2^-91`. -/
theorem jcInv97_lt : (2⁻¹ : ℝ≥0∞) ^ 97 < (2⁻¹ : ℝ≥0∞) ^ 91 := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_lt_inv]
  have h : ((2 ^ 91 : ℕ) : ℝ≥0∞) < ((2 ^ 97 : ℕ) : ℝ≥0∞) := Nat.cast_lt.mpr (by norm_num)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- **Block 25's `M` term alone is at least `2^-91`**, for every adversary budget and run header. -/
theorem jcM25_ge {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (qa hl il : ℕ) (Qb : ℕ → ℕ)
    (hQ : ∀ j, 4683 ≤ Qb j) : (2⁻¹ : ℝ≥0∞) ^ 91 ≤ jMEps (K := K) 34 23 (jcQk qa hl il Qb 25) := by
  have hq : 2 ^ 16 ≤ jcQk qa hl il Qb 25 := le_trans (by norm_num) (jcQk_ge qa hl il Qb hQ 25)
  rw [← jcPow91]
  refine le_trans (mul_le_mul' (Nat.cast_le.mpr hq) le_rfl) (jcMEps_lb (K := K) 34 23 _)

/-- **FINDING, formal: the composed endpoint's total exceeds `2^-97`** at J's installed blocks (`Qb := jcQbJH …`),
for EVERY adversary budget `qa`, run header length `hl`, IN-C length `il`, `FirstOC`, and every value of every other
named term: `jrun_knowledge_4bNHM`'s bound cannot be brought to `2^-97` by bounds on the still-symbolic terms. -/
theorem jcTot_gt97 {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (F : FirstOC L SrcC FP)
    (qa hl il : ℕ) (εJ εIn εOut : ℝ≥0∞) (εF εL εSc εRel εLk εIO : ℕ → ℝ≥0∞) :
    (2⁻¹ : ℝ≥0∞) ^ 97 < jcTot εJ εIn εOut εF εL
      (fun k => jMEps (K := K) 34 23
        (jcQk qa hl il (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F) k))
      εSc εRel εLk εIO := by
  have h1 := jcM25_ge (K := K) qa hl il
    (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F)
    (jcQbJH_ge tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F)
  have h25 : 25 < blocks := by
    have hb : blocks = 26 := rfl
    omega
  have h2 := jcTot_ge_M εJ εIn εOut εF εL
    (fun k => jMEps (K := K) 34 23
      (jcQk qa hl il (jcQbJH tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first0 F) k))
    εSc εRel εLk εIO 25 h25
  exact lt_of_lt_of_le jcInv97_lt (h1.trans h2)

end Finding

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: at `q = 0` the lower evaluation `q·2^-107` does not exceed `2^-97`. -/
theorem jcLb_zero : ¬ ((2⁻¹ : ℝ≥0∞) ^ 97 < ((0 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 107) := by
  simp

/-- The component's non-vacuity (gate convention): at `q = 25·4683` the lower evaluation of `M`'s term exceeds
`2^-97`; at `q = 0` it does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 25 * 4683
  honestAccepts q := (2⁻¹ : ℝ≥0∞) ^ 97 < (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 107
    ∧ ¬ ((2⁻¹ : ℝ≥0∞) ^ 97 < ((0 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 107)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨25 * 4683, rfl, ?_, jcLb_zero⟩
  refine lt_of_lt_of_le jcInv97_lt ?_
  rw [← jcPow91]
  exact mul_le_mul' (Nat.cast_le.mpr (by norm_num)) le_rfl

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Budget97
