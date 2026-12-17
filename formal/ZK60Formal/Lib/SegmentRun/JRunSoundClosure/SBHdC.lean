/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, part 4: **the census window's heads `hdCen`**, the
guarded lifted step heads of the census operations the recording census replay records (the `BatSZ.hdBS` pattern).

* **`cenOps kJ J a`**: the operations applied to the joint child transcript after its fresh start, read off the
  recording census replay's output `a` (`SBRb2.RbC2`): the child's eight header absorbs (`jointChildOps` at the outer
  transcript's key, the decoded root and the bind's trial transcript), then the joint verification's record (first
  rung, later chain); `[]` when the replay or the bind refused;
* **`hdCen`** `:= BatSZ.hdBS` at the census forest's key `some kJ` (`KsC kJ`), the operations `cenOps kJ J`: the lifted
  heads of the whole-step parse under the rule at `some kJ`'s offset, on an output meeting the head shape
  `GdBS sHd e n`, none otherwise;
* **`hdCen_shape`** (the bundle's `hshCen`, by construction), **`hdCen_hhb`** (`hhbCen`), **`hdCen_pos`**
  (on a guarded output the heads ARE the lifted heads of the recorded operations' parse), `cenOps_some`.

No premise. The guard is part of the window's definition (the window is an analysis object; its heads may be any
function of the output). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a refused replay the census operations are empty, the guard holds at
`(0, 0, 0)` and the heads are the lifted heads of the empty parse; failure control: at `e = 1` the guard fails, so
the heads are empty there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRb2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBNs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSZ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointChildOps R_J)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (JRec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (hdBS hdBHS GdBS hdBS_shape hdBS_hhb hdBS_pos hdBS_neg)

section Heads

variable {σ : Type}

/-- **The census operations** read off the recording census replay's output. -/
def cenOps (kJ : Dig) (J : JointGeo) (a : σ × RbOut × JRec) : List Op :=
  match a.2.1 with
  | some (x, some z) =>
    match x.1.key with
    | some key => jointChildOps kJ key J x.2.1 z.1 ++ a.2.2.2
    | none => []
  | _ => []

theorem cenOps_some (kJ : Dig) (J : JointGeo) (b : σ) (x : Tr × Dig × List SiteJ × LaterP) (z : Tr × Tr × List Fp2)
    (v : JRec) (key : Dig) (hk : x.1.key = some key) :
    cenOps kJ J (b, some (x, some z), v) = jointChildOps kJ key J x.2.1 z.1 ++ v.2 := by
  unfold cenOps
  dsimp only
  rw [hk]

theorem cenOps_none (kJ : Dig) (J : JointGeo) (b : σ) (v : JRec) : cenOps kJ J (b, none, v) = [] := rfl

variable (L : ℕ) (kJ : Dig) (J : JointGeo) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (off : Option Dig → UInt64)

/-- **THE CENSUS WINDOW'S HEADS**: the guarded lifted step heads of the census operations at `some kJ`. -/
noncomputable def hdCen (sHd e n : ℕ) : σ × RbOut × JRec → List (ItF R_J (KsC kJ) L) :=
  hdBS R_J (KsC kJ) L Wf hW hW64 off (some kJ) rfl (cenOps kJ J) sHd e n

/-- **`hshCen`** by construction. -/
theorem hdCen_shape (sHd e n : ℕ) :
    HdShape (hdCen (σ := σ) L kJ J Wf hW hW64 off sHd e n) (stepsF R_J (KsC kJ) L off Wf hW hW64) sHd e :=
  hdBS_shape R_J (KsC kJ) L Wf hW hW64 off (some kJ) rfl (cenOps kJ J) sHd e n

/-- **`hhbCen`** by construction. -/
theorem hdCen_hhb (sHd e n : ℕ) :
    ∀ a : σ × RbOut × JRec,
      ((hdCen L kJ J Wf hW hW64 off sHd e n a).flatMap (stepsF R_J (KsC kJ) L off Wf hW hW64).items).length ≤ n :=
  hdBS_hhb R_J (KsC kJ) L Wf hW hW64 off (some kJ) rfl (cenOps kJ J) sHd e n

/-- **On a guarded output the heads are the lifted heads of the census operations' parse.** -/
theorem hdCen_pos (sHd e n : ℕ) (a : σ × RbOut × JRec)
    (h : GdBS R_J (KsC kJ) L Wf hW hW64 off (some kJ) rfl (cenOps kJ J) sHd e n a) :
    hdCen L kJ J Wf hW hW64 off sHd e n a = hdBHS R_J (KsC kJ) L Wf off (some kJ) rfl (cenOps kJ J) a :=
  hdBS_pos R_J (KsC kJ) L Wf hW hW64 off (some kJ) rfl (cenOps kJ J) sHd e n a h

/-- Off the guard, no heads. -/
theorem hdCen_neg (sHd e n : ℕ) (a : σ × RbOut × JRec)
    (h : ¬ GdBS R_J (KsC kJ) L Wf hW hW64 off (some kJ) rfl (cenOps kJ J) sHd e n a) :
    hdCen L kJ J Wf hW hW64 off sHd e n a = [] :=
  hdBS_neg R_J (KsC kJ) L Wf hW hW64 off (some kJ) rfl (cenOps kJ J) sHd e n a h

end Heads

/-! ## Non-vacuity -/

section NonVac

/-- Unit offsets and widths. -/
def wf1 : UInt64 → ℕ := fun _ => 1

theorem wf1_pos : ∀ k, 0 < wf1 k := fun _ => Nat.one_pos

theorem wf1_le : ∀ k, wf1 k ≤ 2 ^ 64 := fun _ => Nat.one_le_two_pow

/-- A refused census output. -/
def aRef : Unit × RbOut × JRec := ((), none, (none, []))

/-- At a refused census output the lifted heads are empty. -/
theorem ref_nil : hdBHS R_J (KsC zeroDig) 64 wf1 (fun _ => 0) (some zeroDig) rfl
    (cenOps zeroDig shield3bOutJointGeo) aRef = [] := by
  unfold hdBHS
  rw [show cenOps zeroDig shield3bOutJointGeo aRef = [] from rfl, CBHdr.parseR_eq _ [] [] rfl trivial]
  rfl

theorem guard_ref : GdBS R_J (KsC zeroDig) 64 wf1 wf1_pos wf1_le (fun _ => 0) (some zeroDig) rfl
    (cenOps zeroDig shield3bOutJointGeo) 0 0 0 aRef := by
  unfold GdBS
  rw [ref_nil]
  exact ⟨rfl, le_rfl⟩

theorem guard_ref_fail : ¬ GdBS R_J (KsC zeroDig) 64 wf1 wf1_pos wf1_le (fun _ => 0) (some zeroDig) rfl
    (cenOps zeroDig shield3bOutJointGeo) 0 1 0 aRef := by
  unfold GdBS
  rw [ref_nil]
  intro h
  exact absurd h.1 (by simp)

/-- The component's non-vacuity (gate convention): at a refused census output the guard holds at `(0, 0, 0)` (the
heads are the lifted heads of the empty parse); at `e = 1` it fails and the heads are empty. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit × RbOut × JRec
  premises a := cenOps zeroDig shield3bOutJointGeo a = []
  honestAccepts a := GdBS R_J (KsC zeroDig) 64 wf1 wf1_pos wf1_le (fun _ => 0) (some zeroDig) rfl
      (cenOps zeroDig shield3bOutJointGeo) 0 0 0 a
    ∧ hdCen 64 zeroDig shield3bOutJointGeo wf1 wf1_pos wf1_le (fun _ => 0) 0 1 0 a = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨aRef, rfl, guard_ref, hdCen_neg 64 zeroDig _ wf1 wf1_pos wf1_le _ 0 1 0 aRef guard_ref_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC
