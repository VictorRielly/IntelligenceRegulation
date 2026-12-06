/-
`EmittedRunAccept`, the completeness statement of profile J's installed honest producer, at the deployed verifier
model `JRunSoundClosure.WireVerifyH.verifyReceiptH` with the entry computed at the oracle (`entryAt`, the deployed
`st.transcript()`).

* **`emittedRunAccept`**: for a deployed `ShieldInstance` `P`, an admissible input (`tok` with the statement's
  verdict, the statement's validity facts) and any draws `d`, a run of the installed honest producer on the sample
  `ShieldSample.fromAdmissible`, started at the deployed start transcript `clsStart domain key hw P.H stmt`, that
  completes with `frames` is accepted by `verifyReceiptH P.H (shieldPublic P R) (entryAt base domain key hw stmt)`;
* `emittedRunAcceptOf`: the same for any sample whose witness tables meet the DATA premise `TableOk`;
* `shieldReceipt_emitted`: the installed release path (`WireVerify.shieldReceipt`) publishes exactly the frames of a
  completed honest run (its independent readback never refuses them).

Premises: the witness relation (admissibility of `tok`, the statement's validity facts) or the DATA premise `TableOk`;
the public entry flags, IO layout flags, block statements and block layout flags; and the run's completion.
`NoLegacy` of the installed blocks holds by evaluation (`JRunInst.jPk_noLegacy`, used in `EmittedRunTrace`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the public entry flags hold at a concrete entry, and its transcript
computed at the oracle is the deployed start; failure fixture `fxEntry_notJoint`: the same entry with `isJoint` unset
does not meet them.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedRunTrace
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.EmittedRunAccept

open ZK60.Exec ZK60.J
open ZK60.ProtocolClassify (ClsHdrW ClsStmt clsStart)
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicRunData shieldPublic verifyReceipt)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (verifyReceiptH entryAt)
open private publish from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

/-- **`EmittedRunAccept` for any sample meeting the DATA premise**, at `verifyReceiptH` / `entryAt`. -/
theorem emittedRunAcceptOf {PB Θ Hdr : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW) (stmt : ClsStmt Hdr)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c) (s : NativeWiring.NativeSample)
    (tr : Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) (frames : List JRunInterface.Frame)
    (hInA : TableOk s.input.a) (hInH : ∀ ch, TableOk (s.input.h ch)) (hTok : TableOk s.token)
    (hOutA : TableOk s.output.a) (hOutH : ∀ ch, TableOk (s.output.h ch))
    (hEntry : EntryFlags base) (hIO : R.inputLayoutOk = true ∧ R.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true)
    (hLayout : ∀ k < blocks, R.layoutOk k = true)
    (hRun : NativeWiring.shieldTrace P L s (clsStart domain key hw P.H stmt) = some tr)
    (hDone : tr.publicView = .ok frames) :
    verifyReceiptH P.H (shieldPublic P R) (entryAt base domain key hw stmt) frames = some () := by
  unfold verifyReceiptH
  exact EmittedRunTrace.emittedRun_accept P { R with entry := entryAt base domain key hw stmt P.H } L s _ tr frames
    hInA hInH hTok hOutA hOutH hEntry rfl hIO hStmt hLayout hRun hDone

/-- **`EmittedRunAccept`**: a completed run of the installed honest producer on an admissible input is accepted by
the deployed verifier model at the entry computed at the oracle. -/
theorem emittedRunAccept {PB Θ Hdr : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (base : Entry (Layout PB)) (domain : List UInt8) (key : Option Dig) (hw : Hdr → ClsHdrW) (stmt : ClsStmt Hdr)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : ShieldSample.Draws)
    (tr : Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) (frames : List JRunInterface.Frame)
    (hEntry : EntryFlags base) (hIO : R.inputLayoutOk = true ∧ R.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true)
    (hLayout : ∀ k < blocks, R.layoutOk k = true)
    (hRun : NativeWiring.shieldTrace P L (ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d)
      (clsStart domain key hw P.H stmt) = some tr)
    (hDone : tr.publicView = .ok frames) :
    verifyReceiptH P.H (shieldPublic P R) (entryAt base domain key hw stmt) frames = some () := by
  obtain ⟨hA, hH, hT, hOA, hOH⟩ := InstalledPremises.fromAdmissible_tables P hR hWeights hIn hOut tok hv d
  exact emittedRunAcceptOf P R base domain key hw stmt L _ tr frames hA hH hT hOA hOH hEntry hIO hStmt hLayout hRun
    hDone

/-- **The installed release path publishes exactly a completed honest run's frames.** -/
theorem shieldReceipt_emitted {PB Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PB)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c) (s : NativeWiring.NativeSample) (t : Tr)
    (tr : Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) (frames : List JRunInterface.Frame)
    (hInA : TableOk s.input.a) (hInH : ∀ ch, TableOk (s.input.h ch)) (hTok : TableOk s.token)
    (hOutA : TableOk s.output.a) (hOutH : ∀ ch, TableOk (s.output.h ch))
    (hEntry : EntryFlags R.entry) (hStart : R.entry.transcript = some t)
    (hIO : R.inputLayoutOk = true ∧ R.outputLayoutOk = true)
    (hStmt : ∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true)
    (hLayout : ∀ k < blocks, R.layoutOk k = true)
    (hRun : NativeWiring.shieldTrace P L s t = some tr) (hDone : tr.publicView = .ok frames) :
    WireVerify.shieldReceipt P R L s = .ok frames := by
  have hv := EmittedRunTrace.emittedRun_accept P R L s t tr frames hInA hInH hTok hOutA hOutH hEntry hStart hIO hStmt
    hLayout hRun hDone
  simp [WireVerify.shieldReceipt, hStart, hRun, WireVerify.verifiedPublicView, publish, hDone, hv, bind,
    Except.bind]

/-! ## Non-vacuity -/

/-- A concrete entry with every public flag set except possibly `isJoint`. -/
def fxEntry (joint : Bool) : Entry (Layout Unit) :=
  ⟨true, true, 97, 97, blocks, true, true, false, none, joint⟩

theorem fxEntry_flags : EntryFlags (fxEntry true) := ⟨rfl, rfl, le_refl _, rfl, rfl, rfl, rfl⟩

/-- Failure fixture: without `isJoint` the entry does not meet the public flags. -/
theorem fxEntry_notJoint : ¬ EntryFlags (fxEntry false) := fun h => absurd h.2.2.2.2.2.2 (by decide)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := EntryFlags (fxEntry b) ∧ ∀ (H : HIn → Dig) (s : ClsStmt ClsHdrW),
    (entryAt (fxEntry b) [] none id s H).transcript = some (clsStart [] none id H s)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, fxEntry_flags, fun _ _ => rfl⟩

end ZK60.Lib.SegmentRun.JHonest.EmittedRunAccept
