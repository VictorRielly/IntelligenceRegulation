/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the replay charges, part 2 (`hRbud`): **every run-root window's
skeleton round potential at J against its replay budget**, with IN-C's LogUp stage window at its true round count.

`ChgPotJ.cW_le_pot` bounds a window's charge on any listed chain by its skeleton's potential `potSk sk = Σ n_k·ε_k`.
Here each potential is evaluated at J's schedules:

* generic: `potSk_sqSk` (`= scEps (sqND sxs)`), `potSk_scSk` (`= scEps (slotsND sch)`), `potSk_stCsSk`,
  `potSk_one`, `sum_scEps`;
* `M`: `potM` (`3·maskEps nFunctionals S`; maskRounds has `3` rounds); `Lk`: `potLk` (`scEps (3·e)`, LogUp's `3`
  squeezes at escape count `e`); `Sc`: `potSc_J` (`≤ scEps 1850`: J's `370` slot rounds at degree at most `5`);
  `Rel` with the helper layer: `potRel_J` (`≤ scEps 170400`: five layers of at most `426` draws at escape count `80`);
  `IO`: `potIO_J` (`scEps 38`: slots `21`, `22`); the bind window: `potSk_one` (one round at `errB`);
* the stage windows: `potStLk` (`scEps (m·e)`; IN-C `m = 15` head draws at `e = 2^19`, OUT-C `2` at `2^16`) and
  `potStSD` (the two-schedule union: the stage slots' degree-weighted rounds plus the define draws, `≤ scEps Nd`).

**FINDING 16 (ruled: option (b))**: IN-C's LogUp window carries `15` rounds, not the `3` `ConstJ.budS .inLk` counted, so
its budget is `15·(2^19 + 1)`: **`budNC`** is `ConstJ.budN` with that one entry corrected; `sum_budNC`:
`Σ budNC = 3909225842` (`ConstJ.sum_budN + 12·(2^19 + 1)`).

**`bRJ NdI NdO`** (closed potentials per kind; `NdI`, `NdO`: the two stage slot-and-define counts) and **`hRbudJ`**:
`bRJ NdI NdO w ≤ budNC w · uJ` for EVERY window, when `NdI, NdO ≤ 1048000`.

Premises (public instance facts, none carries a conclusion): the LogUp escape count `e ≤ 35422208`
(`WdRunJ.lkE_u1J`), J's slot list and draw schedule (`jPk_slots`, `jPk_draws` under the run engine's pin
`J.P = jPk …`), `|K| = p²`, `34` functionals, `S = 23`; the stage counts `NdI`, `NdO`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `hRbudJ` at `NdI = NdO = 0`; failure fixture `fxInLk_fail`: `15` rounds
at `2^19` do not fit `ConstJ.budS .inLk = 3·(2^19 + 1)`, so the correction is load-bearing. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChgPotJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdBlkJ
import ZK60Formal.Lib.SegmentRun.J100.Rest100
import ZK60Formal.CountW16Slots
import ZK60Formal.RelW16Pos
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgPotJ (potSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps scSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStS (stCsSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mSk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCapJ (w16r2RelH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ budN budS budB sum_budN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (scEps_le_uJ capM_J)
open ZK60.Lib.SegmentRun.J100.Rest100 (scEps_add scEps_mono natCast_mul_scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.ProtocolClassify (StgVw stgN)
open scoped ENNReal

/-! ## 1. Generic potentials -/

section Gen

variable {K : Type} {L : ℕ}

theorem scEps_zero : scEps 0 = 0 := by
  unfold scEps
  rw [Nat.zero_mul, Nat.cast_zero, ENNReal.zero_div]

theorem potSk_nil : potSk [] = 0 := rfl

theorem potSk_append (a b : List CSk) : potSk (a ++ b) = potSk a + potSk b := by
  simp only [potSk, List.map_append, List.sum_append]

/-- A one-entry skeleton's potential: its rounds times its error. -/
theorem potSk_one (a : ℕ) (R : Rounds) (ε : ℝ≥0∞) : potSk [⟨a, R, ε⟩] = (R.n : ℝ≥0∞) * ε := by
  simp only [potSk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- **Squeeze runs**: `potSk (sqSk sxs) = scEps (Σ n·e)`. -/
theorem potSk_sqSk (sxs : List (SqX K L)) : potSk (sqSk sxs) = scEps (sqND sxs) := by
  unfold potSk scEps
  exact sqSk_charge sxs

variable [Field K] [Algebra GF K]

/-- **Slots**: `potSk (scSk U sch) = scEps (Σ n·d)`. -/
theorem potSk_scSk (U : K) (sch : List (SlotX K L)) : potSk (scSk U sch) = scEps (slotsND sch) := by
  unfold potSk scEps scSk
  exact slotSubs_charge U sch []

/-- **A stage window's joint schedule**: squeeze runs and slots. -/
theorem potSk_stCsSk (U : K) (sxs : List (SqX K L)) (sch : List (SlotX K L)) :
    potSk (stCsSk U sxs sch) = scEps (sqND sxs + slotsND sch) := by
  unfold stCsSk
  rw [potSk_append, potSk_sqSk, potSk_scSk, scEps_add]

end Gen

theorem sum_scEps (f : ℕ → ℕ) : ∀ n, ∑ i ∈ Finset.range n, scEps (f i) = scEps (∑ i ∈ Finset.range n, f i)
  | 0 => by rw [Finset.sum_range_zero, Finset.sum_range_zero, scEps_zero]
  | n + 1 => by rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_scEps f n, scEps_add]

/-- `scEps N ≤ n·uJ` from `N ≤ N0` and `N0·fibC·2^128 ≤ n·2^256`. -/
theorem scEps_bud {N N0 n : ℕ} (hN : N ≤ N0) (h : N0 * fibC * 2 ^ 128 ≤ n * 2 ^ 256) :
    scEps N ≤ (n : ℝ≥0∞) * uJ :=
  (scEps_mono hN).trans (scEps_le_uJ h)

/-! ## 2. The block kinds at J -/

section Blk

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (h64 : 64 ≤ L) {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
  (kB : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **`M`**: three rounds at `maskEps`. -/
theorem potM : potSk (mSk U hbij pr L h64 kB domain hs hL) = 3 * maskEps (K := K) J.P.nFunctionals pr.S := by
  simp only [potSk, mSk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- **`M` at J** (`34` functionals, `S = 23`, `|K| = p²`). -/
theorem potM_J (hK : Fintype.card K = gP ^ 2) (hk : J.P.nFunctionals = 34) (hS : pr.S = 23) :
    potSk (mSk U hbij pr L h64 kB domain hs hL) ≤ ((3 * 3245831 : ℕ) : ℝ≥0∞) * uJ := by
  rw [potM, hk, hS, Nat.cast_mul, mul_assoc]
  exact mul_le_mul' (by norm_num) (capM_J (K := K) hK)

section Lk

variable {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
  (Alk : List (QB L × Dig) → ιL ⊕ (πL ⊕ πL) → Tup K) (T : κL → Tup K) (mlk : List (QB L × Dig) → κL → K)

/-- **`Lk`**: LogUp's three squeezes at its escape count. -/
theorem potLk : potSk (sqSk (WdRunJ.lkSxB pr kB domain hs hL Alk T mlk))
    = scEps (3 * (Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image T).card)) := by
  rw [potSk_sqSk]
  rfl

/-- **`Lk` at J** (escape count at most `35422208`, `WdRunJ.lkE_u1J`). -/
theorem potLk_J (hE : Fintype.card ιL + 2 * Fintype.card πL + 2 * (Finset.univ.image T).card ≤ 35422208) :
    potSk (sqSk (WdRunJ.lkSxB pr kB domain hs hL Alk T mlk)) ≤ scEps (3 * 35422208) := by
  rw [potLk]
  exact scEps_mono (by omega)

end Lk

section Sc

variable (jpos : ℕ)
  (F4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
    (Fin ((slotShape J.P k).1 + (slotShape J.P k).2.1) → K) → K)

theorem slotsND_sched4 (R : ZK60.Lib.RootHdr) (P : BlockParams) (h : ℕ) (absOf : QB L → Option (List UInt8))
    (F4' : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → (k : ℕ) → Seen →
      (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) :
    slotsND (blockSchedXR4 R P h jpos absOf F4') = ((List.range P.geom.slots.length).map
      (fun k => ((slotShape P k).1 + (slotShape P k).2.1) * (slotShape P k).2.2)).sum := by
  simp only [slotsND, blockSchedXR4, List.map_map]
  rfl

/-- J's slot list: degree-weighted rounds at most `5·370`. -/
theorem shield_nd : ((List.range W16R2.shieldSlots.length).map
    (fun k => ((W16R2.shieldSlots.getD k (0, 0, 0)).1 + (W16R2.shieldSlots.getD k (0, 0, 0)).2.1)
      * (W16R2.shieldSlots.getD k (0, 0, 0)).2.2)).sum ≤ 1850 := by
  decide

/-- **`Sc` at J** (J's slot list `W16R2.shieldSlots`). -/
theorem potSc_J (hsl : J.P.geom.slots = W16R2.shieldSlots) :
    potSk (scSk U (WdRunJ.scSx pr kB domain hs hL jpos F4)) ≤ scEps 1850 := by
  rw [potSk_scSk]
  refine scEps_mono ?_
  show slotsND (blockSchedXR4 _ J.P pr.hdrLen jpos _ F4) ≤ 1850
  rw [slotsND_sched4]
  unfold slotShape
  rw [hsl]
  exact shield_nd

end Sc

section Def

theorem sqND_defSx (DS : DefSched K L J.P) :
    sqND (WdRunJ.defSx pr kB domain hs hL DS) = (DS.ks.map (fun k => J.P.draws k * DS.dg k)).sum := by
  simp only [sqND, WdRunJ.defSx, List.map_map]
  rfl

theorem relH_ks (P : BlockParams) (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → ZK60.Sound.SlotW16.SlotPoly K (P.draws k))
    (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → ZK60.Sound.SlotW16.SlotPoly K (P.draws k)) (i : ℕ) :
    (w16r2RelH P spR spH i).ks = ZK60.Exec.Block.w16r2RelKs (if i < 4 then i else 0) := by
  unfold w16r2RelH
  split_ifs <;> rfl

/-- J's relation and helper layers: at most `170400` draw-escapes. -/
theorem rel_nd : ∑ i ∈ Finset.range 5, ((ZK60.Exec.Block.w16r2RelKs (if i < 4 then i else 0)).map
    (fun k => W16R2.shieldDraws k * 80)).sum ≤ 170400 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide

/-- **`Rel` with the helper layer at J** (J's draw schedule `W16R2.shieldDraws`). -/
theorem potRel_J (spR : ℕ → Cuts3 L → RootsO → (k : ℕ) → Hist → ZK60.Sound.SlotW16.SlotPoly K (J.P.draws k))
    (spH : Cuts3 L → RootsO → (k : ℕ) → Hist → ZK60.Sound.SlotW16.SlotPoly K (J.P.draws k))
    (hdr : J.P.draws = W16R2.shieldDraws) :
    ∑ i ∈ Finset.range 5, potSk (sqSk (WdRunJ.defSx pr kB domain hs hL (w16r2RelH J.P spR spH i)))
      ≤ scEps 170400 := by
  simp only [potSk_sqSk]
  rw [sum_scEps]
  refine scEps_mono (le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) rel_nd)
  rw [sqND_defSx, relH_ks, hdr]
  congr 1
  refine List.map_congr_left (fun k _ => ?_)
  rw [WinCapJ.w16r2RelH_dg]

/-- **`IO` at J**: slots `21` and `22`'s draws at escape count `1`. -/
theorem potIO_J (m : ℕ) (h21 : m ≤ J.P.draws 21) (h22 : m ≤ J.P.draws 22)
    (aIn aOut bIn bOut : Cuts3 L → RootsO → (Fin m → Bool) → K) (hdr : J.P.draws = W16R2.shieldDraws) :
    ∑ _i ∈ Finset.range 1, potSk (sqSk (WdRunJ.defSx pr kB domain hs hL
      (ioDefSchedJ J.P m h21 h22 aIn aOut bIn bOut))) ≤ scEps 38 := by
  rw [Finset.sum_range_one, potSk_sqSk, sqND_defSx]
  refine scEps_mono (le_of_eq ?_)
  show J.P.draws 21 * 1 + (J.P.draws 22 * 1 + 0) = 38
  rw [hdr]
  decide

end Def

end Blk

/-! ## 3. The stage windows -/

section Stg

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ}
  (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **A stage LogUp window**: `m` squeezes at escape count `e`. -/
theorem potStLk (m hdrLen e : ℕ) (Λ : StgVw L → List (List UInt8 × K) → Prop) :
    potSk (stCsSk U (WinStL.lkSx kS domain hs hL m hdrLen e Λ) []) = scEps (m * e) := by
  rw [potSk_stCsSk]
  show scEps (m * e + 0 + 0) = scEps (m * e)
  rfl

/-- **A stage slot-and-define window** (two schedules): at most `scEps Nd` when its counts are at most `Nd`. -/
theorem potStSD (P0 : BlockParams) (m hdrLen : ℕ) (hostOf : ℕ → List (ℕ × ℕ))
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ)
    (F : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K) (Nd : ℕ)
    (hNd : ∑ i ∈ Finset.range 2, (sqND (WinStL.sdSx kS domain hs hL P0 m hdrLen Φ dg i)
      + slotsND (WinStL.sdSc kS domain hs hL P0 m hdrLen hostOf F i)) ≤ Nd) :
    ∑ i ∈ Finset.range 2, potSk (stCsSk U (WinStL.sdSx kS domain hs hL P0 m hdrLen Φ dg i)
      (WinStL.sdSc kS domain hs hL P0 m hdrLen hostOf F i)) ≤ scEps Nd := by
  simp only [potSk_stCsSk]
  rw [sum_scEps]
  exact scEps_mono hNd

end Stg

/-! ## 4. The corrected budget and `hRbud` -/

/-- **J's per-window budgets with IN-C's LogUp window at its `15` rounds** (`ConstJ.budN` otherwise). -/
def budNC : JWin5 → ℕ
  | .inl .inLk => 15 * (2 ^ 19 + 1)
  | w => budN w

theorem sum_budNC : ∑ w, budNC w = 3909225842 := by decide +kernel

theorem sum_budNC_eq : ∑ w, budNC w = ∑ w, budN w + 12 * (2 ^ 19 + 1) := by
  rw [sum_budNC, sum_budN]
  norm_num

/-- **The run-root windows' closed potentials at J** (`NdI`, `NdO`: the stage slot-and-define counts; the tower
kinds `0`, they are on the tower root). -/
noncomputable def bRJ (NdI NdO : ℕ) : JWin5 → ℝ≥0∞
  | .inl .census => 0
  | .inl .inLk => scEps (15 * 2 ^ 19)
  | .inl .inSd => scEps NdI
  | .inl .outLk => scEps (2 * 2 ^ 16)
  | .inl .outSd => scEps NdO
  | .inr (_, .m) => ((3 * 3245831 : ℕ) : ℝ≥0∞) * uJ
  | .inr (_, .lk) => scEps (3 * 35422208)
  | .inr (_, .sc) => scEps 1850
  | .inr (_, .rel) => scEps 170400
  | .inr (_, .io) => scEps 38
  | .inr (_, .bind) => ((2 : ℕ) : ℝ≥0∞) * uJ
  | .inr (_, .first) => 0
  | .inr (_, .later) => 0

/-- **`hRbud` at J**: every window's closed potential is within its corrected budget. -/
theorem hRbudJ (NdI NdO : ℕ) (hI : NdI ≤ 1048000) (hO : NdO ≤ 1048000) :
    ∀ w, bRJ NdI NdO w ≤ (budNC w : ℝ≥0∞) * uJ := by
  intro w
  rcases w with s | ⟨k, j⟩
  · cases s with
    | census => exact zero_le
    | inLk => exact scEps_bud le_rfl (by norm_num [budNC, fibC, gP])
    | inSd => exact scEps_bud hI (by norm_num [budNC, budN, budS, fibC, gP])
    | outLk => exact scEps_bud le_rfl (by norm_num [budNC, budN, budS, fibC, gP])
    | outSd => exact scEps_bud hO (by norm_num [budNC, budN, budS, fibC, gP])
  · cases j with
    | first => exact zero_le
    | later => exact zero_le
    | bind => exact le_rfl
    | m => exact le_rfl
    | lk => exact scEps_bud le_rfl (by norm_num [budNC, budN, budB, fibC, gP])
    | sc => exact scEps_bud le_rfl (by norm_num [budNC, budN, budB, fibC, gP])
    | rel => exact scEps_bud le_rfl (by norm_num [budNC, budN, budB, fibC, gP])
    | io => exact scEps_bud le_rfl (by norm_num [budNC, budN, budB, fibC, gP])

/-! ## Non-vacuity -/

/-- **Failure fixture**: IN-C's `15` head rounds at `2^19` do not fit `ConstJ.budS .inLk = 3·(2^19 + 1)`. -/
theorem fxInLk_fail : ¬ (15 * 2 ^ 19 ≤ budS .inLk) := by
  simp only [budS]
  norm_num

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ w, bRJ 0 0 w ≤ (budNC w : ℝ≥0∞) * uJ
  honestAccepts _ := ¬ (15 * 2 ^ 19 ≤ budS .inLk)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), hRbudJ 0 0 (by norm_num) (by norm_num), fxInLk_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.RbudJ
