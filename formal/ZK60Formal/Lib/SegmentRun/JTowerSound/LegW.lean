/-
D102 step 7, lane J7 tower soundness, record item 2 (c), the table identity's layout half, LEGACY side (session 21):
**a legacy part's weight at a legacy cell is its own weight at the cell's flat word**, when the part is aligned to the
legacy rows (Neon's 08:0xZ ruling on the claim-alignment finding, option (a): alignment is a NAMED premise, discharged
at J's installed layout).

The tie's coefficient tables (`AHJ4.jcCoefOf ρ (jcClaimW ..)`) read a claim through the legacy weights
`ExecOpening.claimWeights`: a part's row weights (`zpartWeights`) times a key's column weights (`zkeyWeights`) on rows of
`2^logN` words. For ONE part read against its OWN key, at legacy cell `(i, t)` (`t < 2^logN`, the flat word
`i·2^logN + t`):

* `eqPoly_bitsP` (the legacy `eqPoly` over the most-significant-first bits IS `eqP`);
* `legW` (a part's weight at a flat word in `K`: `coef·eq(point, f − offset)` inside its cube, `coef` for a point-free
  part, zero outside), `PartAl` (the part is aligned: a part at least a row wide starts a row; a narrower part does not
  cross a row end), `lane_iff`, `wide_rows`;
* **`legacy_part`** (pointed parts: by `BlockDefineClaim.zpart_row_toK` / `zkey_col_toK` and `DySplit.eqP_split` at
  `c = logN`), **`legacy_part0`** (point-free parts, directly from `zpartWeights`): row weight times column weight IS
  `legW` at the flat word.

The premise `PartAl` is the alignment the ruling names; it is about the part's offset and size only (fixed by the
layout), not about the identity proved. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `PartAl` holds of the row-wide part at offset `2^14`, log `14` and fails
for offset `1` (`partAl_fail`); `legW` of a point-free part is its coefficient inside its cube and zero outside.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.DySplit
import ZK60Formal.BlockDefineClaim
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LegW

open ZK60.Exec
open ZK60.Exec.Block (partRowK keyColK bitsK zpart_row_toK zkey_col_toK foldAdd_getD addAt_getD zkeyWeights_getD
  getD_replicate_zero)
open ZK60.Sound (eqPoly bit)
open ZK60.B6b (bitW)
open ZK60.B6b.TowerExec (toK_zero canon_zero)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (eqP_split)
open ZK60.Circuit (GF)
open Finset

/-! ## 1. Rows and lanes -/

/-- A part narrower than a row and not crossing its end: the cell `(R, j)` is in it iff its flat word is. -/
theorem lane_iff (P len pl R j : ℕ) (hfit : P % 2 ^ pl + len ≤ 2 ^ pl) (hj : j < 2 ^ pl) :
    (P / 2 ^ pl = R ∧ P % 2 ^ pl ≤ j ∧ j < P % 2 ^ pl + len)
      ↔ (P ≤ R * 2 ^ pl + j ∧ R * 2 ^ pl + j < P + len) := by
  have hW0 : 0 < 2 ^ pl := Nat.two_pow_pos pl
  have hdm := Nat.div_add_mod P (2 ^ pl)
  rw [Nat.mul_comm] at hdm
  constructor
  · rintro ⟨rfl, h1, h2⟩
    omega
  · rintro ⟨h1, h2⟩
    have hR : (R * 2 ^ pl + j) / 2 ^ pl = R := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hlo : P / 2 ^ pl * 2 ^ pl ≤ R * 2 ^ pl + j := le_trans (Nat.div_mul_le_self P _) h1
    have hhi : R * 2 ^ pl + j < (P / 2 ^ pl + 1) * 2 ^ pl := by
      rw [Nat.succ_mul]
      omega
    have hPR : P / 2 ^ pl = R := by
      rw [← hR]
      exact (Nat.div_eq_of_lt_le hlo hhi).symm
    refine ⟨hPR, ?_⟩
    rw [hPR] at hdm
    omega

/-- A part at least a row wide starting a row: the cell `(i, t)` (`t < 2^N`) is in its rows iff its flat word is in
its cube. -/
theorem wide_rows (off ls N i t : ℕ) (hN : N ≤ ls) (hal : off % 2 ^ N = 0) (ht : t < 2 ^ N) :
    (off / 2 ^ N ≤ i ∧ i < off / 2 ^ N + 2 ^ (ls - N)) ↔ (off ≤ i * 2 ^ N + t ∧ i * 2 ^ N + t < off + 2 ^ ls) := by
  have hoff : off = off / 2 ^ N * 2 ^ N := by
    have := Nat.div_add_mod off (2 ^ N)
    rw [hal, Nat.mul_comm] at this
    omega
  have hls : 2 ^ ls = 2 ^ (ls - N) * 2 ^ N := by rw [← Nat.pow_add, Nat.sub_add_cancel hN]
  constructor
  · rintro ⟨h1, h2⟩
    have a1 := Nat.mul_le_mul_right (2 ^ N) h1
    have a2 := Nat.mul_le_mul_right (2 ^ N) (show i + 1 ≤ off / 2 ^ N + 2 ^ (ls - N) by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at a2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hn
      have a := Nat.mul_le_mul_right (2 ^ N) (show i + 1 ≤ off / 2 ^ N by omega)
      rw [Nat.add_mul, Nat.one_mul] at a
      omega
    · by_contra hn
      have a := Nat.mul_le_mul_right (2 ^ N) (show off / 2 ^ N + 2 ^ (ls - N) ≤ i by omega)
      rw [Nat.add_mul] at a
      omega

/-! ## 2. A part's weight -/

section Part

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- **The legacy `eqPoly` over the most-significant-first bits is `eqP`.** -/
theorem eqPoly_bitsP (m idx : ℕ) (τ : Fin m → K) (pt : ℕ → K) (hτ : ∀ a : Fin m, τ a = pt a) :
    eqPoly τ (bitsK m idx) = eqP pt m idx := by
  unfold eqP
  rw [← Fin.prod_univ_eq_prod_range]
  unfold eqPoly
  refine Fintype.prod_congr _ _ fun a => ?_
  rw [hτ a]
  show pt a * bit (msbBits m idx a) + (1 - pt a) * (1 - bit (msbBits m idx a)) = _
  unfold msbBits
  rw [show m - 1 - (a : ℕ) = m - (a : ℕ) - 1 by omega]
  unfold bit bitW
  split_ifs <;> ring

/-- **A part's weight at the flat word `f`**, in `K`: `coef·eq(point, f − offset)` inside its cube (`eqP` on the
point's length: `1` for a point-free part), zero outside. -/
noncomputable def legW (q : ZPart) (f : ℕ) : K :=
  if q.offset ≤ f ∧ f < q.offset + 2 ^ q.logSize then
    q.coef.toK U * eqP (fun a => (q.point.getD a Fp2.zero).toK U) q.point.length (f - q.offset)
  else 0

/-- **A part is aligned to the legacy rows of `2^N` words**: at least a row wide, it starts a row; narrower, it does
not cross a row end. -/
def PartAl (N : ℕ) (q : ZPart) : Prop :=
  (N ≤ q.logSize → q.offset % 2 ^ N = 0) ∧ (q.logSize < N → q.offset % 2 ^ N + 2 ^ q.logSize ≤ 2 ^ N)

include hU in
/-- **A pointed part, read against its own key**: row weight times column weight at the legacy cell `(i, t)` is its
weight at the flat word `i·2^N + t`. -/
theorem legacy_part (q : ZPart) (rows N : ℕ) (hN : 0 < N) (hq : q.point.isEmpty = false)
    (hlen : q.point.length = q.logSize) (hpc : ∀ a ∈ q.point, a.Canon) (hcc : q.coef.Canon) (hal : PartAl N q)
    (i t : ℕ) (hi : i < rows) (ht : t < 2 ^ N) :
    ((zpartWeights q rows N).1.getD i Fp2.zero).toK U
        * ((zkeyWeights (zpartWeights q rows N).2 N).getD t Fp2.zero).toK U
      = legW U q (i * 2 ^ N + t) := by
  rw [zpart_row_toK U hU q rows N hq (by omega) hpc hcc i hi, zkey_col_toK U hU q rows N hq hN hlen hpc t ht]
  unfold partRowK keyColK legW
  rw [hlen]
  by_cases hL : N ≤ q.logSize
  · rw [ite_eq_left hL, ite_eq_left hL]
    have hw := wide_rows q.offset q.logSize N i t hL (hal.1 hL) ht
    by_cases hin : q.offset / 2 ^ N ≤ i ∧ i < q.offset / 2 ^ N + 2 ^ (q.logSize - N)
    · rw [ite_eq_left hin, ite_eq_left (hw.mp hin)]
      rw [eqPoly_bitsP _ _ _ (fun a => (q.point.getD a Fp2.zero).toK U) (fun a => rfl),
        eqPoly_bitsP _ _ _ (fun a => (q.point.getD (q.logSize - N + a) Fp2.zero).toK U) (fun a => rfl)]
      have key := eqP_split (fun a => (q.point.getD a Fp2.zero).toK U) (q.logSize - N) N
        (i - q.offset / 2 ^ N) t ht
      rw [Nat.sub_add_cancel hL] at key
      have hoff : q.offset = q.offset / 2 ^ N * 2 ^ N := by
        have := Nat.div_add_mod q.offset (2 ^ N)
        rw [hal.1 hL, Nat.mul_comm] at this
        omega
      have hd : i * 2 ^ N + t - q.offset = (i - q.offset / 2 ^ N) * 2 ^ N + t := by
        rw [Nat.sub_mul]
        have a1 := Nat.mul_le_mul_right (2 ^ N) hin.1
        omega
      rw [hd, key]
      ring
    · rw [ite_eq_right hin, ite_eq_right (fun h => hin (hw.mpr h)), mul_zero, zero_mul]
  · rw [ite_eq_right hL, ite_eq_right hL]
    have hfit := hal.2 (by omega)
    have hl := lane_iff q.offset (2 ^ q.logSize) N i t hfit ht
    by_cases hin : q.offset ≤ i * 2 ^ N + t ∧ i * 2 ^ N + t < q.offset + 2 ^ q.logSize
    · obtain ⟨hR, h1, h2⟩ := hl.mpr hin
      rw [ite_eq_left hR.symm, ite_eq_left ⟨h1, h2⟩, ite_eq_left hin,
        eqPoly_bitsP _ _ _ (fun a => (q.point.getD a Fp2.zero).toK U) (fun a => rfl)]
      have hdm := Nat.div_add_mod q.offset (2 ^ N)
      rw [hR, Nat.mul_comm] at hdm
      rw [show i * 2 ^ N + t - q.offset = t - q.offset % 2 ^ N by omega]
      ring
    · rw [ite_eq_right hin]
      by_cases h1 : i = q.offset / 2 ^ N
      · rw [ite_eq_left h1]
        by_cases h2 : q.offset % 2 ^ N ≤ t ∧ t < q.offset % 2 ^ N + 2 ^ q.logSize
        · exact absurd (hl.mp ⟨h1.symm, h2.1, h2.2⟩) hin
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, mul_zero, zero_mul]

include hU in
/-- **A point-free part, read against its own key**: row weight times column weight at the legacy cell `(i, t)` is
its coefficient when the flat word `i·2^N + t` is in its cube, zero otherwise (`legW` at an empty point). -/
theorem legacy_part0 (q : ZPart) (rows N : ℕ) (hq : q.point = []) (hcc : q.coef.Canon) (hal : PartAl N q)
    (i t : ℕ) (hi : i < rows) (ht : t < 2 ^ N) :
    ((zpartWeights q rows N).1.getD i Fp2.zero).toK U
        * ((zkeyWeights (zpartWeights q rows N).2 N).getD t Fp2.zero).toK U
      = legW U q (i * 2 ^ N + t) := by
  have hE : q.point.isEmpty = true := by rw [hq]; rfl
  have he : eqP (fun a => (q.point.getD a Fp2.zero).toK U) q.point.length (i * 2 ^ N + t - q.offset) = 1 := by
    rw [hq, List.length_nil]
    unfold eqP
    rw [Finset.range_zero, Finset.prod_empty]
  unfold legW
  rw [he, mul_one]
  have hnil : ([] : List Fp2).isEmpty = true := rfl
  by_cases hL : N ≤ q.logSize
  · have hz : zpartWeights q rows N = ((List.range (2 ^ (q.logSize - N))).foldl
        (fun rw j => addAt rw (q.offset / 2 ^ N + j) q.coef) (List.replicate rows Fp2.zero), ⟨[], 0, 2 ^ N⟩) := by
      unfold zpartWeights
      rw [ite_eq_left hE, ite_eq_left hL]
    rw [hz]
    dsimp only
    rw [(foldAdd_getD (fun _ => q.coef) (q.offset / 2 ^ N) (List.replicate rows Fp2.zero) (2 ^ (q.logSize - N)) i).2,
      List.length_replicate, getD_replicate_zero, zkeyWeights_getD _ N t ht]
    dsimp only
    rw [ite_eq_left (show 0 ≤ t ∧ t < 0 + 2 ^ N by omega), ite_eq_left hnil, Fp2.toK_one, mul_one]
    have hw := wide_rows q.offset q.logSize N i t hL (hal.1 hL) ht
    by_cases hin : q.offset / 2 ^ N ≤ i ∧ i < q.offset / 2 ^ N + 2 ^ (q.logSize - N)
    · rw [ite_eq_left ⟨hin.1, hin.2, hi⟩, ite_eq_left (hw.mp hin), Fp2.toK_add U _ _ Fp2.canon_zero hcc, toK_zero,
        zero_add]
    · rw [ite_eq_right (fun h => hin ⟨h.1, h.2.1⟩), ite_eq_right (fun h => hin (hw.mpr h)), toK_zero]
  · have hz : zpartWeights q rows N
        = (addAt (List.replicate rows Fp2.zero) (q.offset / 2 ^ N) q.coef, ⟨[], q.offset % 2 ^ N, 2 ^ q.logSize⟩) := by
      unfold zpartWeights
      rw [ite_eq_left hE, ite_eq_right hL]
    rw [hz]
    dsimp only
    rw [addAt_getD, List.length_replicate, getD_replicate_zero, zkeyWeights_getD _ N t ht]
    dsimp only
    have hl := lane_iff q.offset (2 ^ q.logSize) N i t (hal.2 (by omega)) ht
    by_cases hin : q.offset ≤ i * 2 ^ N + t ∧ i * 2 ^ N + t < q.offset + 2 ^ q.logSize
    · obtain ⟨hR, h1, h2⟩ := hl.mpr hin
      rw [ite_eq_left ⟨hR.symm, by rw [hR]; exact hi⟩, ite_eq_left ⟨h1, h2⟩, ite_eq_left hnil, ite_eq_left hin,
        Fp2.toK_add U _ _ Fp2.canon_zero hcc, toK_zero, zero_add, Fp2.toK_one, mul_one]
    · rw [ite_eq_right hin]
      by_cases h1 : i = q.offset / 2 ^ N
      · by_cases h2 : q.offset % 2 ^ N ≤ t ∧ t < q.offset % 2 ^ N + 2 ^ q.logSize
        · exact absurd (hl.mp ⟨h1.symm, h2.1, h2.2⟩) hin
        · rw [ite_eq_right h2, toK_zero, mul_zero]
      · rw [ite_eq_right (fun h => h1 h.1), toK_zero, zero_mul]

end Part

/-! ## Fixtures -/

/-- **Failure fixture**: a row-wide part at offset `1` is not aligned. -/
theorem partAl_fail : ¬ PartAl 14 ⟨1, 14, Fp2.one, []⟩ := fun h => by
  have := h.1 (le_refl 14)
  norm_num at this

/-- A point-free part's weight is its coefficient inside its cube, zero outside. -/
theorem legW_box {K : Type} [Field K] [Algebra GF K] (U : K) (f : ℕ) :
    legW U (⟨0, 1, Fp2.one, []⟩ : ZPart) f = if f < 2 then 1 else 0 := by
  unfold legW eqP
  simp [Fp2.toK_one]

/-- The component's non-vacuity (gate convention): `PartAl` holds of the row-wide part at offset `2^14` (log `14`)
and fails at offset `1` (`partAl_fail`); over `GF`, the point-free part of span two at offset `0` weighs `1` at word
`1` and `0` at word `2`. The module proves identities, no probability bound. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises x := x = 2 ^ 14
  honestAccepts x := PartAl 14 ⟨x, 14, Fp2.one, []⟩ ∧ ¬ PartAl 14 ⟨1, 14, Fp2.one, []⟩
    ∧ legW (1 : GF) (⟨0, 1, Fp2.one, []⟩ : ZPart) 1 = 1 ∧ legW (1 : GF) (⟨0, 1, Fp2.one, []⟩ : ZPart) 2 = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(2 ^ 14 : ℕ), rfl, ⟨fun _ => Nat.mod_self _, fun h => absurd h (lt_irrefl 14)⟩, partAl_fail, ?_, ?_⟩
  · rw [legW_box]; norm_num
  · rw [legW_box]; norm_num

end ZK60.Lib.SegmentRun.JTowerSound.LegW
