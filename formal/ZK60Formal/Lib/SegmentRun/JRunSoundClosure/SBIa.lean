/-
Profile J v2 (D109), the J7 bundle at S, the IO agreement (ruling: this lane's), part 1: **the endpoint matrices laid
out from J's matrix, and `claimSem` of an endpoint table's claim on them is `ioSem` at the dyadic reading `jcsEv`**.

At J the block's IO lane is RECORDED into J's census (`jSlotClaims`), never opened from an endpoint commitment; the
model's per-slot evaluation (`SlotEvalN`) still reads the slot's pushed `.inp` / `.out` claims through `claimSem` of
the family's endpoint matrices (`FourCut.D4R.jcDof4R`'s `XE4`). This file fixes those matrices FROM J's matrix:

* **`ioMat X s mr logN`**: rows `i < 2^(19 − logN)` hold J's plane `siteRow s` (row `i`, column `t` is
  `X (siteRow s·width + i·2^logN + t)`), rows `mr` and `mr + 1` hold the site's mask pair `X (maskPair s)` (constant
  across the columns), every other entry is `0`;
* `claimK_three`, `claimK_single` (a three-part claim functional splits into its parts' single-part functionals when
  the parts share the first part's column key);
* **`planeZ_row0`** (a one-slice plane of log size `log ≥ logN` at offset `0`, at a Boolean point, is the matrix entry
  at the flat index), **`planeZ_ioMask`** (a one-row slice of a constant row);
* **`claimSem_ioMat`**: for a table `⟨cm, [(0, 1)], 19, cs, mr, er⟩` (the program's endpoint table), at a canonical
  point of length `19`, `claimSem` of `build_claim` on a matrix laid out by `ioMat` is `ioSem U jcsEv X s` of the
  same claim (the data part is the dyadic reading of plane `siteRow s`; the two mask parts read the site's pair).

No premise carries a conclusion; generic in the field, the row log `0 < logN ≤ 19`, the mask row `mr ≥ 2^(19 − logN)`.
No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the layout puts the plane's first word at row `0`, column `0`
(`ioMat_data00`), and the failure control: a mask row below `2^(19 − logN)` would collide with a data row (row `31` is
a data row at `logN = 14`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages
import ZK60Formal.BlockLookEntry
import ZK60Formal.BlockAlgKinds
import ZK60Formal.BlockR13HostSzcCube
import ZK60Formal.BlockDefineClaim
import ZK60Formal.BlockJoinCube
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBIa

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.Block.Join (planeZ privZ privZ_mle castB)
open ZK60.J
open ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv jcsDyRead jcs_rowIdx_eq_msbIndex)

/-! ## 1. The layout -/

section Lay

variable {K : Type} [Field K]

/-- **An endpoint matrix laid out from J's matrix `X` at site `s`**: rows `i < 2^(19 − logN)` hold plane
`siteRow s` (`X (siteRow s·width + i·2^logN + t)`), rows `mr` and `mr + 1` the site's mask pair, all else `0`. -/
def ioMat (X : ℕ → K) (s mr logN i t : ℕ) : K :=
  if t < 2 ^ logN then
    (if i < 2 ^ (19 - logN) then X (siteRow s * width + (i * 2 ^ logN + t))
      else if i = mr then X (maskPair s).1 else if i = mr + 1 then X (maskPair s).2 else 0)
  else 0

theorem ioMat_data00 (X : ℕ → K) (s mr : ℕ) : ioMat X s mr 14 0 0 = X (siteRow s * width) := by
  simp [ioMat]

end Lay

/-! ## 2. Claim functionals -/

section ClaimK

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **A three-part claim functional splits into its parts' single-part functionals** when the second and third parts'
column keys agree with the first's on the row. -/
theorem claimK_three (logN R Q : ℕ) (X : Fin R → Fin (2 ^ logN + Q) → K) (b0 b1 b2 : PartK K)
    (h1 : ∀ t, t < 2 ^ logN → keyColK logN b1.off b1.ls b1.pt t = keyColK logN b0.off b0.ls b0.pt t)
    (h2 : ∀ t, t < 2 ^ logN → keyColK logN b2.off b2.ls b2.pt t = keyColK logN b0.off b0.ls b0.pt t) :
    claimK logN R Q X [b0, b1, b2]
      = b0.coef * claimK logN R Q X [⟨b0.off, b0.ls, 1, b0.pt⟩]
        + b1.coef * claimK logN R Q X [⟨b1.off, b1.ls, 1, b1.pt⟩]
        + b2.coef * claimK logN R Q X [⟨b2.off, b2.ls, 1, b2.pt⟩] := by
  unfold claimK
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
  have hS1 : ∀ i : Fin R, (∑ t : Fin (2 ^ logN + Q), X i t
      * (if (t : ℕ) < 2 ^ logN then keyColK logN b1.off b1.ls b1.pt t else 0))
      = ∑ t : Fin (2 ^ logN + Q), X i t
      * (if (t : ℕ) < 2 ^ logN then keyColK logN b0.off b0.ls b0.pt t else 0) := fun i =>
    Finset.sum_congr rfl (fun t _ => by
      by_cases ht : (t : ℕ) < 2 ^ logN
      · rw [ite_eq_left ht, ite_eq_left ht, h1 t ht]
      · rw [ite_eq_right ht, ite_eq_right ht])
  have hS2 : ∀ i : Fin R, (∑ t : Fin (2 ^ logN + Q), X i t
      * (if (t : ℕ) < 2 ^ logN then keyColK logN b2.off b2.ls b2.pt t else 0))
      = ∑ t : Fin (2 ^ logN + Q), X i t
      * (if (t : ℕ) < 2 ^ logN then keyColK logN b0.off b0.ls b0.pt t else 0) := fun i =>
    Finset.sum_congr rfl (fun t _ => by
      by_cases ht : (t : ℕ) < 2 ^ logN
      · rw [ite_eq_left ht, ite_eq_left ht, h2 t ht]
      · rw [ite_eq_right ht, ite_eq_right ht])
  simp only [hS1, hS2]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- A single unit part's functional is `privZ` of the one-slice table. -/
theorem claimK_single (logN R Q : ℕ) (X : Fin R → Fin (2 ^ logN + Q) → K) (cm : Cm) (off ls : ℕ) (cs : List Coord)
    (mr er : ℕ) (pt : ℕ → K) :
    claimK logN R Q X [⟨off, ls, 1, pt⟩] = privZ U logN R Q X ⟨cm, [(off, Fp2.one)], ls, cs, mr, er⟩ pt := by
  show _ = claimK logN R Q X [⟨off, ls, Fp2.one.toK U, pt⟩]
  rw [Fp2.toK_one]

end ClaimK

/-! ## 3. Planes at Boolean points -/

section Planes

variable {K : Type} [Field K] [Algebra GF K] (U : K)

open ZK60.Exec.Block.Join.W16.Look (eqPoly_bitsK planeZ_one)
open ZK60.Exec.Block.Join.R13H.Pub (wp_split)

/-- **A one-slice plane at offset `0` of log size `log ≥ logN`, at a Boolean point, is the matrix entry at its flat
index** (row `msb / 2^logN`, column `msb mod 2^logN`). -/
theorem planeZ_row0 (logN R Q log : ℕ) (hle : logN ≤ log) (hR : 2 ^ (log - logN) ≤ R)
    (X : Fin R → Fin (2 ^ logN + Q) → K) (cm : Cm) (cs : List Coord) (mr er : ℕ) (b : Fin log → Bool) :
    planeZ U logN R Q X ⟨cm, [(0, Fp2.one)], log, cs, mr, er⟩ b
      = X ⟨msbIndex log b / 2 ^ logN, lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by
            rw [← pow_add, show logN + (log - logN) = log by omega]; exact msbIndex_lt log b)) hR⟩
          ⟨msbIndex log b % 2 ^ logN, by have := Nat.mod_lt (msbIndex log b) (Nat.two_pow_pos logN); omega⟩ := by
  let hi := log - logN
  let bHi : Fin hi → Bool := fun a => b ⟨a.val, by omega⟩
  let bLo : Fin logN → Bool := fun a => b ⟨hi + a.val, by omega⟩
  have hsplit : msbIndex log b = msbIndex hi bHi * 2 ^ logN + msbIndex logN bLo := by
    have h1 := wp_split hi logN (castB (by omega : log = hi + logN) b)
    rw [ZK60.Exec.Block.Join.R13H.Szc.msbIndex_castB] at h1
    exact h1
  have hq : msbIndex log b / 2 ^ logN = msbIndex hi bHi := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos logN),
      Nat.div_eq_of_lt (msbIndex_lt logN bLo), Nat.zero_add]
  have hrm : msbIndex log b % 2 ^ logN = msbIndex logN bLo := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (msbIndex_lt logN bLo)]
  let z : ℕ → K := fun a => if h : a < log then (bit (b ⟨a, h⟩) : K) else 0
  have hrow : ∀ i : Fin R, partRowK logN 0 log z i.val = if i.val = msbIndex log b / 2 ^ logN then 1 else 0 := by
    intro i
    unfold partRowK
    rw [ite_eq_left hle, Nat.zero_div]
    by_cases hlt : 0 ≤ i.val ∧ i.val < 0 + 2 ^ hi
    · rw [ite_eq_left hlt]
      have hfn : (fun a : Fin hi => z a.val) = fun a : Fin hi => (bit (bHi a) : K) :=
        funext fun a => dite_eq_left (by have := a.isLt; omega)
      rw [hfn, Nat.sub_zero, eqPoly_bitsK hi bHi i.val (by omega), hq]
    · rw [ite_eq_right hlt]
      have hne : i.val ≠ msbIndex log b / 2 ^ logN := by
        rw [hq]; have := msbIndex_lt hi bHi; omega
      rw [ite_eq_right hne]
  have hcol : ∀ t : ℕ, t < 2 ^ logN → keyColK logN 0 log z t = if t = msbIndex log b % 2 ^ logN then 1 else 0 := by
    intro t ht
    unfold keyColK
    rw [ite_eq_left hle]
    have hfn : (fun a : Fin logN => z (hi + a.val)) = fun a : Fin logN => (bit (bLo a) : K) :=
      funext fun a => dite_eq_left (by have := a.isLt; omega)
    rw [hfn, eqPoly_bitsK logN bLo t ht, hrm]
  have hm0 : msbIndex log b % 2 ^ logN < 2 ^ logN := Nat.mod_lt _ (Nat.two_pow_pos logN)
  unfold planeZ privZ
  simp only [List.map_cons, List.map_nil, claimK, List.sum_cons, List.sum_nil, add_zero, Fp2.toK_one, one_mul]
  rw [Finset.sum_eq_single_of_mem
    (⟨msbIndex log b / 2 ^ logN, lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by
            rw [← pow_add, show logN + (log - logN) = log by omega]; exact msbIndex_lt log b)) hR⟩ : Fin R)
    (Finset.mem_univ _)]
  · rw [hrow, ite_eq_left rfl, one_mul]
    rw [Finset.sum_eq_single_of_mem
      (⟨msbIndex log b % 2 ^ logN, by omega⟩ : Fin (2 ^ logN + Q)) (Finset.mem_univ _)]
    · rw [ite_eq_left hm0, hcol _ hm0, ite_eq_left rfl, mul_one]
    · intro t _ hne
      by_cases ht : (t : ℕ) < 2 ^ logN
      · rw [ite_eq_left ht, hcol _ ht, ite_eq_right (fun h => hne (Fin.ext h)), mul_zero]
      · rw [ite_eq_right ht, mul_zero]
  · intro i _ hne
    rw [hrow i, ite_eq_right (fun h => hne (Fin.ext h)), zero_mul]

/-- **A row-wide slice of row `mr` at a Boolean point is that row's entry** at the point's column. -/
theorem planeZ_ioMask (logN R Q : ℕ) (X : Fin R → Fin (2 ^ logN + Q) → K) (cm : Cm) (mr : ℕ) (hmr : mr < R)
    (cs : List Coord) (m er : ℕ) (b : Fin logN → Bool) :
    planeZ U logN R Q X ⟨cm, [(mr * 2 ^ logN, Fp2.one)], logN, cs, m, er⟩ b
      = X ⟨mr, hmr⟩ ⟨msbIndex logN b, by have := msbIndex_lt logN b; omega⟩ := by
  have hmod : mr * 2 ^ logN % 2 ^ logN = 0 := Nat.mul_mod_left _ _
  have hdiv : mr * 2 ^ logN / 2 ^ logN = mr := Nat.mul_div_cancel _ (Nat.two_pow_pos logN)
  rw [planeZ_one U logN R Q X cm (mr * 2 ^ logN) logN cs m er (by rw [hmod, Nat.zero_add]) b, hmod, hdiv,
    Nat.zero_add]
  rw [Finset.sum_eq_single_of_mem (⟨mr, hmr⟩ : Fin R) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (⟨msbIndex logN b, by have := msbIndex_lt logN b; omega⟩ : Fin (2 ^ logN + Q))
      (Finset.mem_univ _)]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro t _ hne
      rw [ite_eq_right (fun h => hne (Fin.ext h.2))]
  · intro i _ hne
    refine Finset.sum_eq_zero (fun t _ => ?_)
    rw [ite_eq_right (fun h => hne (Fin.ext h.1))]

end Planes

/-! ## 4. `claimSem` of an endpoint table's claim on the layout is `ioSem` -/

section Agree

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- The point read in the field, both ways. -/
theorem getD_map_toK (point : List Fp2) (j : ℕ) :
    (point.map (Fp2.toK U)).getD j 0 = (point.getD j Fp2.zero).toK U := by
  cases h : point[j]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map, h, Fp2.toK_zero]

theorem mleAt_const {n : ℕ} (c : K) (s : Fin n → K) : mleAt (fun _ : Fin n → Bool => c) s = c := by
  have h := ZK60.Sound.SlotW16.mleAt_one s
  unfold mleAt at h ⊢
  rw [← Finset.sum_mul] at h
  simp only [mul_one] at h
  rw [← Finset.sum_mul, h, one_mul]

/-- **`claimSem` of an endpoint table's claim on a matrix laid out by `ioMat` is `ioSem` at `jcsEv`**: for the table
`⟨cm, [(0, 1)], 19, cs, mr, er⟩`, a canonical point of length `19`, any coefficients and value. -/
theorem claimSem_ioMat (hU : U ^ 2 = algebraMap GF K 7) (P : BlockParams) (D : CmData K P) (cm : Cm)
    (hl0 : 0 < rowLog P cm) (hle : rowLog P cm ≤ 19) (X : ℕ → K) (s mr : ℕ)
    (hmr : 2 ^ (19 - rowLog P cm) ≤ mr) (hR : mr + 2 ≤ D.rows cm)
    (hXm : ∀ i t, D.X cm i t = ioMat X s mr (rowLog P cm) i.val t.val)
    (cs : List Coord) (er : ℕ) (point : List Fp2) (hpl : point.length = 19) (hpc : ∀ a ∈ point, a.Canon)
    (cd cmc v : Fp2) :
    Link.claimSem U (D.rows cm) (rowLog P cm) (D.Q cm) (D.X cm)
        (buildClaim P ⟨cm, [(0, Fp2.one)], 19, cs, mr, er⟩ point cd cmc v)
      = ioSem U jcsEv X s (buildClaim P ⟨cm, [(0, Fp2.one)], 19, cs, mr, er⟩ point cd cmc v) := by
  have hmin : min 19 (rowLog P cm) = rowLog P cm := Nat.min_eq_right hle
  have hc0 : privC0 P ⟨cm, [(0, Fp2.one)], 19, cs, mr, er⟩ = 0 := by
    unfold privC0
    exact ite_eq_right (by show ¬ (19 < rowLog P cm); omega)
  have hparts : (buildClaim P ⟨cm, [(0, Fp2.one)], 19, cs, mr, er⟩ point cd cmc v).parts
      = [⟨0, 19, Fp2.one.mul cd, point⟩,
        ⟨mr * 2 ^ rowLog P cm, rowLog P cm, cmc.mul Fp2.one, point.drop (19 - rowLog P cm)⟩,
        ⟨(mr + 1) * 2 ^ rowLog P cm, rowLog P cm, cmc.mul fp2U, point.drop (19 - rowLog P cm)⟩] := by
    rw [buildClaim_parts]
    show [(⟨0, 19, Fp2.one.mul cd, point⟩ : Block.ZPart)] ++ _ = _
    rw [hc0, hmin, Nat.add_zero, Nat.add_zero]
    rfl
  have hdl : (point.drop (19 - rowLog P cm)).length = rowLog P cm := by
    rw [List.length_drop, hpl]
    omega
  have hok : ∀ b ∈ (buildClaim P ⟨cm, [(0, Fp2.one)], 19, cs, mr, er⟩ point cd cmc v).parts, PartOK b := by
    rw [hparts]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨by norm_num, hpl, hpc, Fp2.canon_mul _ _⟩
    · exact ⟨hl0, hdl, fun a ha => hpc a (List.mem_of_mem_drop ha), Fp2.canon_mul _ _⟩
    · exact ⟨hl0, hdl, fun a ha => hpc a (List.mem_of_mem_drop ha), Fp2.canon_mul _ _⟩
  rw [claimSem_parts U hU _ _ _ _ hl0 _ _ _ hparts hok, hparts]
  simp only [List.map_cons, List.map_nil]
  -- the three parts read in the field
  set rl := rowLog P cm with hrl
  set ptD : ℕ → K := fun a => (point.getD a Fp2.zero).toK U with hptD
  set ptM : ℕ → K := fun a => ((point.drop (19 - rl)).getD a Fp2.zero).toK U with hptM
  have hkey : ∀ off t, t < 2 ^ rl → keyColK rl off rl ptM t = keyColK rl 0 19 ptD t := by
    intro off t _
    unfold keyColK
    rw [ite_eq_left (le_refl rl), ite_eq_left hle]
    congr 1
    funext a
    show ((point.drop (19 - rl)).getD (rl - rl + a) Fp2.zero).toK U = (point.getD (19 - rl + a) Fp2.zero).toK U
    rw [getD_drop, Nat.sub_self, Nat.zero_add]
  rw [show (partK U ⟨0, 19, Fp2.one.mul cd, point⟩ : PartK K) = ⟨0, 19, (Fp2.one.mul cd).toK U, ptD⟩ from rfl,
    show (partK U ⟨mr * 2 ^ rl, rl, cmc.mul Fp2.one, point.drop (19 - rl)⟩ : PartK K)
      = ⟨mr * 2 ^ rl, rl, (cmc.mul Fp2.one).toK U, ptM⟩ from rfl,
    show (partK U ⟨(mr + 1) * 2 ^ rl, rl, cmc.mul fp2U, point.drop (19 - rl)⟩ : PartK K)
      = ⟨(mr + 1) * 2 ^ rl, rl, (cmc.mul fp2U).toK U, ptM⟩ from rfl]
  rw [claimK_three rl (D.rows cm) (D.Q cm) (D.X cm) _ _ _ (fun t ht => hkey _ t ht) (fun t ht => hkey _ t ht)]
  rw [claimK_single U rl (D.rows cm) (D.Q cm) (D.X cm) cm 0 19 [] 0 0 ptD,
    claimK_single U rl (D.rows cm) (D.Q cm) (D.X cm) cm (mr * 2 ^ rl) rl [] 0 0 ptM,
    claimK_single U rl (D.rows cm) (D.Q cm) (D.X cm) cm ((mr + 1) * 2 ^ rl) rl [] 0 0 ptM]
  have hsl : ∀ o : ℕ, ([(o, Fp2.one)] : List (ℕ × Fp2)) ≠ [] := fun _ => List.cons_ne_nil _ _
  rw [(privZ_mle U P D ⟨cm, [(0, Fp2.one)], 19, [], 0, 0⟩ (hsl 0) (by norm_num) hl0 ptD :
      privZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(0, Fp2.one)], 19, [], 0, 0⟩ ptD
        = mleAt (planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(0, Fp2.one)], 19, [], 0, 0⟩)
          (fun a : Fin 19 => ptD a)),
    (privZ_mle U P D ⟨cm, [(mr * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩ (hsl _) hl0 hl0 ptM :
      privZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(mr * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩ ptM
        = mleAt (planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(mr * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩)
          (fun a : Fin rl => ptM a)),
    (privZ_mle U P D ⟨cm, [((mr + 1) * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩ (hsl _) hl0 hl0 ptM :
      privZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [((mr + 1) * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩ ptM
        = mleAt (planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [((mr + 1) * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩)
          (fun a : Fin rl => ptM a))]
  -- the data plane
  have hR32 : 2 ^ (19 - rl) ≤ D.rows cm := by omega
  have hdata : ∀ b : Fin 19 → Bool,
      planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(0, Fp2.one)], 19, [], 0, 0⟩ b
        = X (siteRow s * width + 0 + ZK60.B6b.TowerExec.rowIdx 19 b) := by
    intro b
    rw [planeZ_row0 U rl (D.rows cm) (D.Q cm) 19 hle hR32 (D.X cm) cm [] 0 0 b, hXm]
    have hq : msbIndex 19 b / 2 ^ rl < 2 ^ (19 - rl) :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add, show rl + (19 - rl) = 19 by omega]; exact msbIndex_lt 19 b)
    unfold ioMat
    rw [ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos rl)), ite_eq_left hq, jcs_rowIdx_eq_msbIndex, Nat.add_zero,
      Nat.mul_comm (msbIndex 19 b / 2 ^ rl), Nat.div_add_mod]
  have hmask : ∀ (j : ℕ) (hj : mr + j < D.rows cm) (hj2 : j < 2) (b : Fin rl → Bool),
      planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [((mr + j) * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩ b
        = if j = 0 then X (maskPair s).1 else X (maskPair s).2 := by
    intro j hj hj2 b
    rw [planeZ_ioMask U rl (D.rows cm) (D.Q cm) (D.X cm) cm (mr + j) hj [] 0 0 b, hXm]
    unfold ioMat
    rw [ite_eq_left (msbIndex_lt rl b), ite_eq_right (show ¬ (mr + j < 2 ^ (19 - rl)) by omega)]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [ite_eq_left (Nat.add_zero mr), ite_eq_left rfl]
    · rw [ite_eq_right (show mr + 1 ≠ mr by omega), ite_eq_left rfl, ite_eq_right (by decide)]
  have hm1 : mleAt (planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(mr * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩)
      (fun a : Fin rl => ptM a) = X (maskPair s).1 := by
    have e : planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(mr * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩
        = fun _ => X (maskPair s).1 := by
      funext b
      have h := hmask 0 (by omega) (by norm_num) b
      rw [Nat.add_zero] at h
      rw [h, ite_eq_left rfl]
    rw [e, mleAt_const]
  have hm2 : mleAt (planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [((mr + 1) * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩)
      (fun a : Fin rl => ptM a) = X (maskPair s).2 := by
    have e : planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [((mr + 1) * 2 ^ rl, Fp2.one)], rl, [], 0, 0⟩
        = fun _ => X (maskPair s).2 := by
      funext b
      rw [hmask 1 (by omega) (by norm_num) b, ite_eq_right (by decide)]
    rw [e, mleAt_const]
  have hd : mleAt (planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(0, Fp2.one)], 19, [], 0, 0⟩)
      (fun a : Fin 19 => ptD a) = jcsEv X (siteRow s * width + 0) 19 (point.map (Fp2.toK U)) := by
    unfold jcsEv jcsDyRead
    have e : planeZ U rl (D.rows cm) (D.Q cm) (D.X cm) ⟨cm, [(0, Fp2.one)], 19, [], 0, 0⟩
        = fun b => X (siteRow s * width + 0 + ZK60.B6b.TowerExec.rowIdx 19 b) := funext hdata
    rw [e]
    congr 1
    funext j
    exact (getD_map_toK U point j.val).symm
  rw [hm1, hm2, hd]
  -- `ioSem` of the same claim
  have hio : ioSem U jcsEv X s (buildClaim P ⟨cm, [(0, Fp2.one)], 19, cs, mr, er⟩ point cd cmc v)
      = (Fp2.one.mul cd).toK U * jcsEv X (siteRow s * width + 0) 19 (point.map (Fp2.toK U))
        + (cmc.mul Fp2.one).toK U * X (maskPair s).1 + (cmc.mul fp2U).toK U * X (maskPair s).2 := by
    unfold ioSem
    rw [hparts]
  rw [hio]

end Agree

/-! ## Non-vacuity -/

section NonVac

/-- The layout's non-vacuity: at `logN = 14` the plane's first word sits at row `0`, column `0`; failure control: row
`31` is a data row, so a mask row there would collide. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises s := s = 3
  honestAccepts s := (∀ X : ℕ → ℚ, ioMat X s 130 14 0 0 = X (siteRow s * width)) ∧ (31 < 2 ^ (19 - 14))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(3 : ℕ), rfl, fun X => ioMat_data00 X 3 130, by norm_num⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBIa
