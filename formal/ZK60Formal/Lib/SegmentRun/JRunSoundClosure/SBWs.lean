/-
Profile J v2 (D109), lane J7b, the census data `co` at S on the recording census replay (`SBCz2.J7CenOpZ2`), item 2:
**the census window's run-independent fields at S's census rule** (generic in the later-rungs schedule's reader
parameters, which `hFCen` fixes).

* **`hWCS`**, **`hW64CS`**: the census rule `WfC (nsCen J.later)` at S's joint geometry is positive and at most `2^64`;
* **`hdCS`** (the census heads at S's rule, offset `0`, entry start `a2C - 1`, `sHdC` head steps, cap `nHC`),
  **`hshCS`** (`hshCen`), **`hhbCS`** (`hhbCen`);
* **`nHC_le_lJS`** (`nHC ≤ 16,797`), so the one length cap **`SBHl.lJS`** serves both listings: **`hlCen_S`**
  (`hℓCen` at `CenWinJ.chsCenJ`), **`hlr_lJS`** (`hℓr` at `SBPe.repC`, `SBHl.hlr_S`), **`hnVCen_S`** (`hnVCen` at
  `nVCen := nHC + 1`), **`hnV62_S`** (`nHC + 1 ≤ 2^62`);
* **`ofs_S`**: the offsets `a2C ≤ b2aC ≤ a3C ≤ b3aC ≤ aBC ≤ aPC` and `9 ≤ a2C` (`SBZo.ord_C`), and **`ha1_S`**;
* **`hBle_S`**: `2·bCenJ s2J s3J (capLJ·uJ) ≤ bLJ·uJ` (`SBWz.hBle2_J`), the charge `hBCen` stays in the census slot;
* **`hts_S`**: `hts` for every log reader `fun P xθ => g (oRd A x dflt P (absAt xθ.1 pA))` with `pA < a₁` at the
  draws-free statement reader `SBXn.childXH a₁` (`SBLwG.tsFrozenG_oRd` at the census forest's key and start).

Premises: public facts only (`2^20 ≤ L < 2^64` where used, `pA < a₁`). None carries a conclusion. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the census window's head cap at S is `nHC + 1 ≤ 2^62` with the head
steps positive; failure control: a cap of `2^62` heads plus one exceeds the room.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHl
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBZo
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBWz
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLwG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenWinJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBWs

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (JRec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC (hdCen hdCen_shape hdCen_hhb)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (nsCen WfC WfC_pos WfC_le nsCen_pos geoS sumS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZo (a2C b2aC a3C b3aC aBC aPC sHdC nHC ord_C)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC stC stC_inj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHl (lJS lJS_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn (childXH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj (TsFrozenG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenWinJ (chsCenJ bCenJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (oRd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J jointOpening_start_noLink)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open scoped ENNReal

/-! ## 1. The census rule and heads at S -/

theorem hWCS : ∀ k, 0 < WfC (nsCen shield3bOutJointGeo.later) k :=
  WfC_pos _ (nsCen_pos _ geoS)

theorem hW64CS : ∀ k, WfC (nsCen shield3bOutJointGeo.later) k ≤ 2 ^ 64 :=
  WfC_le _ (fun n hn => by
    have h1 := List.le_sum_of_mem hn
    have h2 := sumS
    omega)

variable (L : ℕ) (kJ : Dig) {σ : Type}

/-- **The census heads at S's rule**: offset `0`, `sHdC` head steps, entry start `a2C - 1`, cap `nHC`. -/
noncomputable def hdCS : σ × RbOut × JRec → List (ItF R_J (KsC kJ) L) :=
  hdCen L kJ shield3bOutJointGeo (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS (fun _ => 0) sHdC (a2C - 1)
    (nHC shield3bOutJointGeo.later)

/-- **`hshCen` at S.** -/
theorem hshCS : HdShape (hdCS (σ := σ) L kJ)
    (stepsF R_J (KsC kJ) L (fun _ => 0) (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS) sHdC (a2C - 1) :=
  hdCen_shape L kJ shield3bOutJointGeo _ hWCS hW64CS _ sHdC (a2C - 1) _

/-- **`hhbCen` at S.** -/
theorem hhbCS : ∀ a : σ × RbOut × JRec,
    ((hdCS L kJ a).flatMap
      (stepsF R_J (KsC kJ) L (fun _ => 0) (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS).items).length
      ≤ nHC shield3bOutJointGeo.later :=
  hdCen_hhb L kJ shield3bOutJointGeo _ hWCS hW64CS _ sHdC (a2C - 1) _

/-! ## 2. One length cap for both listings -/

theorem nHC_le_lJS : nHC shield3bOutJointGeo.later ≤ lJS := by
  rw [lJS_eq]
  decide +kernel

/-- **`hℓCen` at S** (the window's listing). -/
theorem hlCen_S : ∀ o, ∀ q ∈ chsCenJ R_J (KsC kJ) () (hdCS (σ := σ) L kJ) o,
    (q.2.flatMap
      (stepsF R_J (KsC kJ) L (fun _ => 0) (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS).items).length ≤ lJS :=
  fun o q hq => (CenWinJ.chsCenJ_len (R := R_J) (Ks := KsC kJ) (off := fun _ => 0)
    (Wf := WfC (nsCen shield3bOutJointGeo.later)) (hW := hWCS) (hW64 := hW64CS) (c := ()) (hd := hdCS (σ := σ) L kJ)
    (nHC shield3bOutJointGeo.later) (hhbCS L kJ) o q hq).trans nHC_le_lJS

/-- **`hnVCen` at S** (`nVCen := nHC + 1`). -/
theorem hnVCen_S : ∀ o, RunFS.fLen
    (stepsF R_J (KsC kJ) L (fun _ => 0) (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS)
    (chsCenJ R_J (KsC kJ) () (hdCS (σ := σ) L kJ) o) ≤ nHC shield3bOutJointGeo.later + 1 :=
  CenWinJ.chsCenJ_fLen (R := R_J) (Ks := KsC kJ) (off := fun _ => 0)
    (Wf := WfC (nsCen shield3bOutJointGeo.later)) (hW := hWCS) (hW64 := hW64CS) (c := ()) (hd := hdCS (σ := σ) L kJ)
    (nHC shield3bOutJointGeo.later) (hhbCS L kJ)

/-- **`hnV62` at S.** -/
theorem hnV62_S : nHC shield3bOutJointGeo.later + 1 ≤ 2 ^ 62 := by
  have := nHC_le_lJS
  rw [lJS_eq] at this
  omega

/-! ## 3. Offsets, the charge cap and the frozen terms -/

/-- **The offsets at S** (`ho0 .. ho4`, `h9`). -/
theorem ofs_S : 9 ≤ a2C ∧ a2C ≤ b2aC shield3bOutJointGeo.later ∧ b2aC shield3bOutJointGeo.later ≤ a3C shield3bOutJointGeo.later
    ∧ a3C shield3bOutJointGeo.later ≤ b3aC shield3bOutJointGeo.later
    ∧ b3aC shield3bOutJointGeo.later ≤ aBC shield3bOutJointGeo.later
    ∧ aBC shield3bOutJointGeo.later ≤ aPC shield3bOutJointGeo.later :=
  ord_C _

/-- **`hBle` at S** (doubled listing, `εmax := capLJ·uJ`). -/
theorem hBle_S : 2 * bCenJ s2J s3J (((capLJ : ℕ) : ℝ≥0∞) * uJ) ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ :=
  SBWz.hBle2_J _ le_rfl

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {Qc : Type}

/-- **`hts` at S's census forest**, for every log reader through `oRd` at an anchor position `pA < a₁`. -/
theorem hts_S (hLJ : (startMsg (ascii jointOpening)).length ≤ L) {γ β : Type} (A : OC (QB L) Dig γ)
    (x : List (QB L × Dig) → Dig → β) (dflt : β) (g : β → List WTerm) (pA a₁ : ℕ) (hp : pA < a₁) (Wc : UInt64 → ℕ) :
    TsFrozenG (K := K) (Qc := Qc) (xF := childXH a₁ Wc)
      (fun P xθ => g (oRd A x dflt P (Block.absAt xθ.1 pA))) (WfC (nsCen shield3bOutJointGeo.later)) R_J (KsC kJ)
      (fun _ => 0) (stC kJ hLJ) (stC_inj kJ hLJ) (fun _ => jointOpening_start_noLink) hWCS hW64CS a₁ :=
  SBLwG.tsFrozenG_oRd A x dflt g pA a₁ hp Wc R_J (KsC kJ) (stC kJ hLJ) (stC_inj kJ hLJ)
    (fun _ => jointOpening_start_noLink) (fun _ => 0) _ hWCS hW64CS

/-! ## Non-vacuity -/

/-- The component's non-vacuity: the census window's head cap at S fits the room `2^62` and its head steps are
positive; failure control: a cap of `2^62` heads plus one does not fit. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = nHC shield3bOutJointGeo.later
  honestAccepts n := (n + 1 ≤ 2 ^ 62 ∧ 0 < sHdC) ∧ ¬ (2 ^ 62 + 1 ≤ 2 ^ 62)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨nHC shield3bOutJointGeo.later, rfl, ⟨hnV62_S, by unfold sHdC; omega⟩, by norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBWs
