/-
Profile J v2 (D109), lane J7b, the census data `co` at S, item 3 (part): **the census listing's charge** for
`J7CenOpZ2.hBCen`: the replay listing `SBPe.repC` has at most one chain, the window's listing `CenWinJ.chsCenJ`
exactly one, so any window whose charge of a listing `l` is at most `|l|·B` (at S `SBWz.wCenZ_bndL`, `B = bCenJ`)
charges `repC o' ++ chsCenJ o` at most `2·B` (then `SBWz.hBle2_J` gives `hBle`).

* **`repC_len`**, `chsCenJ_length`, **`bnd_le2`**, **`hBCen_C`**.

Premises: the per-listing charge bound (public; at S `SBWz.wCenZ_bndL` from `LaterCodeJ.hcapJ`). No premise carries a
conclusion. No probability bound; the constant does not move (the doubled listing is the one `hBle2_J` budgets).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBZc`'s (a two-run step list parses under `WfC [2, 1]`; failure
control: under `WfC [1, 1]` it is not whole-stepped).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPe
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenWinJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBWb

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins vTotF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (JRec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPe (repC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J)
open scoped ENNReal

/-- **The replay listing has at most one chain.** -/
theorem repC_len {L : ℕ} (kJ : Dig) (off : Option Dig → UInt64) {σ : Type} (o : σ × RbOut × JRec) :
    (repC (L := L) kJ off o).length ≤ 1 := by
  unfold repC
  split <;> simp

/-- **The window's listing has one chain.** -/
theorem chsCenJ_length {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι α : Type}
    (c : ι) (hd : α → List (ItF R Ks L)) (o : α) : (CenWinJ.chsCenJ R Ks c hd o).length = 1 := rfl

/-- **Two listings of at most one chain each are charged at most `2·B`** when every listing `l` is charged at most
`|l|·B`. -/
theorem bnd_le2 {W ι It Q D α : Type} [Fintype W] (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α)
    (H : Q → D) (B : ℝ≥0∞) (hl : ∀ l, vTotF C S Wd H [] l ≤ (l.length : ℝ≥0∞) * B) (p q : List (ι × List It))
    (hp : p.length ≤ 1) (hq : q.length ≤ 1) : vTotF C S Wd H [] (p ++ q) ≤ 2 * B := by
  refine (hl (p ++ q)).trans ?_
  have h2 : ((p ++ q).length : ℝ≥0∞) ≤ 2 := by
    rw [List.length_append]
    exact_mod_cast (by omega : p.length + q.length ≤ 2)
  gcongr

/-- **`J7CenOpZ2.hBCen` at the census listings** `repC kJ off o' ++ chsCenJ R_J (KsC kJ) () hd o`, `BCen := 2·B`. -/
theorem hBCen_C {L : ℕ} (kJ : Dig) (off : Option Dig → UInt64) {σ W α : Type} [Fintype W]
    (C : ChainEncF Unit (ItF R_J (KsC kJ) L) (QB L) Dig) (S : Steps (ItF R_J (KsC kJ) L))
    (Wd : Wins W Unit (ItF R_J (KsC kJ) L) (QB L) Dig α) (B : ℝ≥0∞)
    (hl : ∀ (G : QB L → Dig) l, vTotF C S Wd G [] l ≤ (l.length : ℝ≥0∞) * B)
    (hd : α → List (ItF R_J (KsC kJ) L)) (o' : (QB L → Dig) → σ × RbOut × JRec) (o : (QB L → Dig) → α) :
    ∀ G, vTotF C S Wd G [] (repC kJ off (o' G) ++ CenWinJ.chsCenJ R_J (KsC kJ) () hd (o G)) ≤ 2 * B :=
  fun G => bnd_le2 C S Wd G B (hl G) _ _ (repC_len kJ off (o' G))
    (le_of_eq (chsCenJ_length R_J (KsC kJ) () hd (o G)))

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBZc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBZc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBWb
