import TowerWireEnvelope

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open Aeneas Aeneas.Std Result slot_ir_eval

theorem envelope_normalized {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (g : tower_first.Geometry) (later : tower_wire.LaterGeometry)
    (aLeaf aNode hLeaf hNode : Option (Array U8 32#usize)) (aRoot hRoot : Array U8 32#usize)
    (wire : Slice U8) :
    tower_wire.decode step hash g later aLeaf aNode hLeaf hNode aRoot hRoot wire =
      envelopeNative (tower_first.decode step hash g aLeaf aNode hLeaf hNode aRoot hRoot) later wire := by
  simp only [tower_wire.decode, envelopeNative, envelopeEndNative,
    bindValue, ← try_result_eq, uncurry_project]
  congr 1
  funext versionResult
  cases versionResult with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | Ok rest =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    congr 1
    funext lengthResult
    cases lengthResult with
    | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    | Ok pair =>
      rcases pair with ⟨count, rest⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      congr 1
      funext firstResult
      cases firstResult with
      | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      | Ok pair =>
        rcases pair with ⟨firstBytes, rest⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        congr 1
        funext decoded
        cases decoded with
        | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        | Ok first =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          congr 1
          funext tailResult
          cases tailResult with
          | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok]
          | Ok pair =>
            rcases pair with ⟨tail, rest⟩
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.envelope_normalized
