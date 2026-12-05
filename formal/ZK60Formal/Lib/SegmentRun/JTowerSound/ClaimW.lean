/-
D102 step 7, lane J7 tower soundness, record item 2 (c), the table identity's layout half, CLAIM level (session 22):
**a legacy claim's weight at a legacy cell is the sum of its parts' weights at the cell's flat word**, and the tie's
coefficient table of a claim through J's layout is the sum over its parts of each part's weights collected at the
physical cells.

The tie's coefficient tables (`AHJ4.jcCoefOf ρ (jcClaimW ..)`) read a claim through the legacy weights
`ExecOpening.claimWeights`: the row weights of all parts added (`BlockDefineClaim.foldZip_toK`), times the column
weights of the FIRST part's key. Under the ruled alignment premise (Neon 08:0xZ, option (a): `hal`), here per claim
`ClaimAl` (every part aligned, `LegW.PartAl`, and carrying the claim's key):

* `PartWF` (a part's executable well-formedness: canonical coefficient and point, point empty or of the part's log
  size; the executable's `dataPart` / `oneSite` guards), `legacy_any` (`LegW.legacy_part` / `legacy_part0` in one);
* **`claimW_legW`**: `claimRw · claimCw` at the legacy cell `(i, t)`, `t < 2^N`, is `Σ_parts legW` at `i·2^N + t`;
* `sum_eqP` (an `eq` table sums to `1` over its cube), `sum_grid` (rows of `w` words as one flat range),
  `sum_listMap` (a finite sum of list sums);
* `cellJ` (J's cell of a physical word at row base `base`: row bits of `base + φ / width`, column `φ % width`),
  `jcLay_cell` (`LayJ4.jcLay` IS `cellJ ∘ jcPhys ∘ jcFlat`), `legTab` (a part's weights collected at the cells of their
  physical words, over the claim commitment's `rows` legacy rows);
* **`coefOf_parts`**: `jcCoefOf (jcLay g base kr Q) (jcClaimW U rows g.legacyLog Q) z = Σ_parts legTab` (the pad
  columns weigh `0`, `Link.cwK`).

The premise `ClaimAl` is the ruled `hal` (about the claim's offsets, sizes and keys, fixed by the layout; mandatory
discharge at J's installed layout, owned at the instance assembly); `PartWF` is the executable's own acceptance (here a
hypothesis, discharged from `dataPart` / `oneSite` in `ClaimTab.lean`). No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): over `GF`, the one-bit `eq` table at point `0` sums to `1` (`sum_eqP`,
entries `1`, `0`); failure fixture: a single entry is not the sum (`eqP_one_ne`: at point `0` the entry at index `1`
is `0 ≠ 1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LegW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.ClaimW

open ZK60.Exec
open ZK60.Exec.Block (foldZip_toK zpartWeights_canon)
open ZK60.B6b (bitW)
open ZK60.B6b.TowerExec (toK_zero)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (eqP_split)
open ZK60.Lib.SegmentRun.JTowerSound.LegW (legW PartAl legacy_part legacy_part0)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcBits jcPhys jcFlat jcLay)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefOf jcClaimW)
open ZK60.Circuit (GF)
open Finset

/-! ## 1. A claim's weight -/

/-- **A part's executable well-formedness**: canonical coefficient and point, the point empty or of the part's log
size (`dataPart`'s and `oneSite`'s guards). -/
def PartWF (q : ZPart) : Prop :=
  q.coef.Canon ∧ (∀ a ∈ q.point, a.Canon) ∧ (q.point = [] ∨ q.point.length = q.logSize)

/-- **A claim is aligned** to the legacy rows of `2^N` words (the ruled `hal`, per claim): every part is aligned
(`PartAl`) and carries the claim's key (the first part's, which `claimWeights` uses for all). -/
def ClaimAl (rows N : ℕ) (c : ZClaim) : Prop :=
  ∀ q ∈ c.parts, PartAl N q ∧ (zpartWeights q rows N).2 = (claimWeights c rows N).2

section Claim

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **Any well-formed aligned part, against its own key**: row weight times column weight at legacy cell `(i, t)` is
`legW` at `i·2^N + t`. -/
theorem legacy_any (q : ZPart) (rows N : ℕ) (hN : 0 < N) (hwf : PartWF q) (hal : PartAl N q) (i t : ℕ)
    (hi : i < rows) (ht : t < 2 ^ N) :
    ((zpartWeights q rows N).1.getD i Fp2.zero).toK U
        * ((zkeyWeights (zpartWeights q rows N).2 N).getD t Fp2.zero).toK U
      = legW U q (i * 2 ^ N + t) := by
  obtain ⟨hcc, hpc, hpt⟩ := hwf
  by_cases h0 : q.point = []
  · exact legacy_part0 U hU q rows N h0 hcc hal i t hi ht
  · have hlen : q.point.length = q.logSize := hpt.resolve_left h0
    have hq : q.point.isEmpty = false := by
      cases hp : q.point with
      | nil => exact absurd hp h0
      | cons _ _ => rfl
    exact legacy_part U hU q rows N hN hq hlen hpc hcc hal i t hi ht

include hU in
/-- **A claim's legacy weight is the sum of its parts' weights**: for an aligned claim of well-formed parts,
`claimRw · claimCw` at the legacy cell `(i, t)`, `t < 2^N`, is `Σ_parts legW` at the flat word `i·2^N + t`. -/
theorem claimW_legW (z : Block.ZClaim) (rows N Q : ℕ) (hN : 0 < N) (hwf : ∀ q ∈ (toZClaim z).parts, PartWF q)
    (hal : ClaimAl rows N (toZClaim z)) (i : Fin rows) (t : Fin (2 ^ N + Q)) (ht : (t : ℕ) < 2 ^ N) :
    Link.claimRw U rows N z i * Link.claimCw U rows N Q z t
      = ((toZClaim z).parts.map fun q => legW U q (i * 2 ^ N + t)).sum := by
  unfold Link.claimRw Link.claimCw Link.cwK
  rw [ite_eq_left ht]
  generalize toZClaim z = c at hwf hal ⊢
  obtain ⟨parts, v⟩ := c
  cases parts with
  | nil =>
    have hw : (claimWeights ⟨[], v⟩ rows N).1 = List.replicate rows Fp2.zero := rfl
    rw [hw]
    simp [toK_zero]
  | cons p ps =>
    have hw : claimWeights ⟨p :: ps, v⟩ rows N
        = (ps.foldl (fun rw q => List.zipWith Fp2.add rw (zpartWeights q rows N).1) (zpartWeights p rows N).1,
          (zpartWeights p rows N).2) := rfl
    have hmem : p ∈ (⟨p :: ps, v⟩ : ZClaim).parts := List.mem_cons_self
    rw [hw]
    dsimp only
    rw [foldZip_toK U rows N i i.2 ps _ (Link.zpartWeights_length p rows N)
      (Fp2.canon_getD (zpartWeights_canon p rows N) i)]
    rw [List.map_cons, List.sum_cons, add_mul, ← List.sum_map_mul_right]
    congr 1
    · exact legacy_any U hU p rows N hN (hwf p hmem) (hal p hmem).1 i t i.2 ht
    · congr 1
      refine List.map_congr_left fun q hq => ?_
      have hq' : q ∈ (⟨p :: ps, v⟩ : ZClaim).parts := List.mem_cons_of_mem _ hq
      have hk := (hal q hq').2
      rw [hw] at hk
      dsimp only at hk
      rw [← hk]
      exact legacy_any U hU q rows N hN (hwf q hq') (hal q hq').1 i t i.2 ht

end Claim

/-! ## 2. Sums -/

section Sums

variable {K : Type} [Field K]

/-- **An `eq` table sums to `1` over its cube.** -/
theorem sum_eqP : ∀ (n : ℕ) (ρ : ℕ → K), ∑ d ∈ range (2 ^ n), eqP ρ n d = 1
  | 0, ρ => by simp [eqP]
  | n + 1, ρ => by
    have e0 : ∀ d ∈ range (2 ^ n), eqP ρ (n + 1) d = eqP ρ 1 0 * eqP (fun j => ρ (1 + j)) n d := by
      intro d hd
      have := eqP_split ρ 1 n 0 d (mem_range.mp hd)
      rw [zero_mul, zero_add, Nat.add_comm 1 n] at this
      exact this
    have e1 : ∀ d ∈ range (2 ^ n), eqP ρ (n + 1) (2 ^ n + d) = eqP ρ 1 1 * eqP (fun j => ρ (1 + j)) n d := by
      intro d hd
      have := eqP_split ρ 1 n 1 d (mem_range.mp hd)
      rw [one_mul, Nat.add_comm 1 n] at this
      exact this
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, sum_range_add, sum_congr rfl e0, sum_congr rfl e1, ← mul_sum,
      ← mul_sum, sum_eqP n]
    simp [eqP, bitW]

/-- Rows of `w` words as one flat range. -/
theorem sum_grid {M : Type} [AddCommMonoid M] (w : ℕ) (F : ℕ → M) :
    ∀ rows : ℕ, ∑ i ∈ range rows, ∑ t ∈ range w, F (i * w + t) = ∑ f ∈ range (rows * w), F f
  | 0 => by simp
  | r + 1 => by rw [sum_range_succ, sum_grid w F r, Nat.succ_mul, sum_range_add]

/-- A finite sum of list sums is the list sum of finite sums. -/
theorem sum_listMap {M α : Type} [AddCommMonoid M] (s : Finset ℕ) (F : α → ℕ → M) :
    ∀ l : List α, ∑ f ∈ s, (l.map fun q => F q f).sum = (l.map fun q => ∑ f ∈ s, F q f).sum
  | [] => by simp
  | q :: l => by simp only [List.map_cons, List.sum_cons, sum_add_distrib, sum_listMap s F l]

end Sums

/-! ## 3. Through J's layout -/

/-- **J's cell of a physical word** at row base `base`: row bits of `base + φ / width`, column `φ % width`. -/
def cellJ (g : SourceLayout) (base kr φ : ℕ) : (Fin kr → Bool) × Fin (2 ^ g.packedLog) :=
  (jcBits kr (base + φ / g.width), ⟨φ % g.width, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

/-- `jcLay` is `cellJ` of the cell's physical word. -/
theorem jcLay_cell (g : SourceLayout) (base kr : ℕ) {rows : ℕ} (Q : ℕ) (i : Fin rows)
    (s : Fin (2 ^ g.legacyLog + Q)) : jcLay g base kr Q i s = cellJ g base kr (jcPhys g (jcFlat g i s)) := rfl

section Lay

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- **A part's weights collected at J's cells**: the sum over the claim commitment's `rows` legacy rows of the part's
weight at each flat word whose physical word sits at `(b, c)`. -/
noncomputable def legTab (g : SourceLayout) (base kr rows : ℕ) (q : ZPart) (b : Fin kr → Bool)
    (c : Fin (2 ^ g.packedLog)) : K :=
  ∑ f ∈ range (rows * 2 ^ g.legacyLog), if cellJ g base kr (jcPhys g f) = (b, c) then legW U q f else 0

include hU in
/-- **The tie's coefficient table of an aligned claim through J's layout is the sum of its parts' collected
weights.** -/
theorem coefOf_parts (g : SourceLayout) (base kr rows Q : ℕ) (hN : 0 < g.legacyLog) (z : Block.ZClaim)
    (hwf : ∀ q ∈ (toZClaim z).parts, PartWF q) (hal : ClaimAl rows g.legacyLog (toZClaim z))
    (b : Fin kr → Bool) (c : Fin (2 ^ g.packedLog)) :
    jcCoefOf (jcLay g base kr Q) (jcClaimW U rows g.legacyLog Q) z b c
      = ((toZClaim z).parts.map fun q => legTab U g base kr rows q b c).sum := by
  let H : ℕ → ℕ → K := fun i t => if t < 2 ^ g.legacyLog then
    (if cellJ g base kr (jcPhys g (i * 2 ^ g.legacyLog + t)) = (b, c) then
      ((toZClaim z).parts.map fun q => legW U q (i * 2 ^ g.legacyLog + t)).sum else 0) else 0
  unfold jcCoefOf
  trans ∑ i : Fin rows, ∑ s : Fin (2 ^ g.legacyLog + Q), H i s
  · refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun s => ?_
    by_cases hs : (s : ℕ) < 2 ^ g.legacyLog
    · have hf : jcFlat g i s = i * 2 ^ g.legacyLog + s := by
        show (i : ℕ) * 2 ^ g.legacyLog + (s : ℕ) % 2 ^ g.legacyLog = _
        rw [Nat.mod_eq_of_lt hs]
      show _ = if (s : ℕ) < 2 ^ g.legacyLog then _ else _
      rw [ite_eq_left hs, jcLay_cell, hf]
      unfold jcClaimW
      rw [claimW_legW U hU z rows g.legacyLog Q hN hwf hal i s hs]
      by_cases hc : cellJ g base kr (jcPhys g (i * 2 ^ g.legacyLog + s)) = (b, c)
      · rw [ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc]
    · have hz : jcClaimW U rows g.legacyLog Q z i s = 0 := by
        unfold jcClaimW Link.claimCw Link.cwK
        rw [ite_eq_right hs, mul_zero]
      show _ = if (s : ℕ) < 2 ^ g.legacyLog then _ else _
      rw [ite_eq_right hs, hz, ite_self]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ s : Fin (2 ^ g.legacyLog + Q), H i s) rows]
  have hrow : ∀ i ∈ range rows, ∑ s : Fin (2 ^ g.legacyLog + Q), H i s
      = ∑ t ∈ range (2 ^ g.legacyLog), (if cellJ g base kr (jcPhys g (i * 2 ^ g.legacyLog + t)) = (b, c) then
          ((toZClaim z).parts.map fun q => legW U q (i * 2 ^ g.legacyLog + t)).sum else 0) := by
    intro i _
    rw [Fin.sum_univ_eq_sum_range (fun s => H i s) (2 ^ g.legacyLog + Q), sum_range_add]
    rw [sum_eq_zero (s := range Q) fun t _ => by
      show (if 2 ^ g.legacyLog + t < 2 ^ g.legacyLog then _ else _) = (0 : K)
      rw [ite_eq_right (by omega)], add_zero]
    refine sum_congr rfl fun t ht => ?_
    show (if t < 2 ^ g.legacyLog then _ else _) = _
    rw [ite_eq_left (mem_range.mp ht)]
  rw [sum_congr rfl hrow, sum_grid (2 ^ g.legacyLog) (fun f => if cellJ g base kr (jcPhys g f) = (b, c) then
      ((toZClaim z).parts.map fun q => legW U q f).sum else 0) rows]
  unfold legTab
  rw [← sum_listMap]
  refine sum_congr rfl fun f _ => ?_
  split_ifs
  · rfl
  · simp

end Lay

/-! ## Fixtures -/

/-- **Failure fixture**: one entry of the one-bit `eq` table at point `0` is not the sum (index `1` weighs `0`). -/
theorem eqP_one_ne : eqP (fun _ => (0 : GF)) 1 1 ≠ 1 := by
  simp [eqP, bitW]

/-- The component's non-vacuity (gate convention): over `GF`, the one-bit `eq` table at point `0` has entries `1`
(index `0`) and `0` (index `1`) and sums to `1` (`sum_eqP`); a single entry is not the sum (`eqP_one_ne`). The module
proves identities, no probability bound. -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := ∑ d ∈ range (2 ^ n), eqP (fun _ => (0 : GF)) n d = 1
    ∧ eqP (fun _ => (0 : GF)) n 0 = 1 ∧ eqP (fun _ => (0 : GF)) n 1 ≠ 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(1 : ℕ), rfl, sum_eqP 1 _, by simp [eqP, bitW], eqP_one_ne⟩

end ZK60.Lib.SegmentRun.JTowerSound.ClaimW
