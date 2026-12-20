import TowerFoldInstalled

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn)
open ZK60.B6b.TowerExec (firstT0)
open SlotVerify (HashAgrees nativeTr)

theorem scalar_counter_bound {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (key parent aRoot hRoot : Array U8 32#usize) (g : first_fold.FirstGeometry)
    (batch : first_fold.SourceBatch) (maskSum : field.Fp2) (rounds : Slice (field.Fp2 × field.Fp2))
    (fits : ScalarGeometryFits g batch) (fold : first_fold.ScalarFold) (t : Transcript)
    (accepted : first_fold.replay_first_scalar step hash key g batch parent aRoot hRoot maskSum rounds =
      ok (.Ok (fold, t))) : t.counter.val ≤ g.rounds.val + 1 := by
  let fresh := nativeTr (firstT0 H (toExecDig key) (modelGeometry g) (toExecDig parent))
  have setup : first_fold.first_transcript step hash key g parent = ok fresh :=
    first_transcript_refines step hash H agrees key parent g fits.maskWords
  have counter : fresh.counter.val = 0 := rfl
  by_cases count : rounds.len = batch.rounds
  · have length : rounds.length = g.rounds.val :=
      (congrArg UScalar.val count).trans (congrArg UScalar.val fits.rounds.symm)
    obtain ⟨start, after, ranStart, startCount, _⟩ :=
      start_refines step hash H agrees fresh (modelGeometry g) batch g.pad_words g.samples
        aRoot hRoot maskSum (congrArg UScalar.val fits.aRows.symm) (congrArg UScalar.val fits.hRows.symm)
        (congrArg UScalar.val fits.width.symm) (congrArg UScalar.val fits.pads)
        (congrArg UScalar.val fits.samples) (by rw [counter]; scalar_tac)
    cases start with
    | Err reason =>
      simp [first_fold.replay_first_scalar, fits.aRows, fits.hRows, fits.width, fits.rounds,
        setup, count, ranStart, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok pair =>
      obtain ⟨eps, target⟩ := pair
      obtain ⟨finish, ending, ranLoop, roundCount, _⟩ :=
        replay_rounds_refines step hash H agrees after rounds target (by have room := fits.room; omega)
      cases finish with
      | Err reason =>
        simp [first_fold.replay_first_scalar, fits.aRows, fits.hRows, fits.width, fits.rounds,
          setup, count, ranStart, ranLoop, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
      | Ok values =>
        obtain ⟨point, target'⟩ := values
        simp [first_fold.replay_first_scalar, fits.aRows, fits.hRows, fits.width, fits.rounds,
          setup, count, ranStart, ranLoop, core.result.Result.Insts.CoreOpsTry.branch] at accepted
        obtain ⟨_, same⟩ := accepted
        rw [← same]
        omega
  · simp [first_fold.replay_first_scalar, fits.aRows, fits.hRows, fits.width, fits.rounds,
      setup, count] at accepted

#print axioms scalar_counter_bound

end TowerFold
