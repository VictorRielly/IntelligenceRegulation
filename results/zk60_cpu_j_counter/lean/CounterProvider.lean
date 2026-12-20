import CounterInstalled

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.InstalledPublic

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig MTag Tr)
open ZK60.Exec.Block
open ZK60.J (blocks)
open ZK60.J.Blk (jSlotsLoop)
open ZK60.RunShape (ClassifyRunPublicP RunBlock)
open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0)
open ZK60.RunShape.ShieldU1 (shieldExportU1)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (jPkR lrV2)
open SlotIrEval (toWord)
open SlotVerify.Accumulate (modelAcc)
open SlotVerify.Endpoint (project)
open SlotVerify.Routed (compactEndpoint)
open SlotVerify.TableBuilder (StageInputs)
open SlotVerify.TableBuilder.Native (StageBuilderData blockDefinitionFailure)
open SlotVerify.Ordered
open SlotVerify.Whole (InstalledNumbers installedNumbers_jPkR)

/-- The installed provider theorem with one starting counter bound. -/
theorem installed_public_table_stage_run_bounded {Backend : Type}
    (hashFn : StepHash Backend) (hash : Backend) (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H)
    (builder : InstalledStage) (entries : Slice slot_step.Entry) (proofs : Slice Proof)
    (tag : MTag) (previousIn previousOut inRow outRow : Nat)
    (checkOpening : (HIn → Dig) → Cm → List ZK60.Exec.Block.ZClaim → Tr → Except String Unit)
    (publicRun : ClassifyRunPublicP shieldS0) (block : Fin blocks) (layer : ShieldLayer)
    (blockPublic : RunBlock shieldS0)
    (layerAt : shieldExportU1[min block.val 25]? = some layer)
    (blockAt : publicRun.blks[min block.val 25]? = some blockPublic) (cal : blockPublic.cal = shieldCal layer)
    (t : Transcript) (acc : accumulator.Accumulator) (seed : slots_loop.History)
    (incoming : inRow = 128 ∨ inRow = 130) (outgoing : outRow = 128)
    (entriesMatch : entries.val = shieldEntries) (exactProofs : proofs.length = 23)
    (noClaims : modelAcc acc = {}) (noHistory : seed.draws.val = []) (canonical : HeaderCanonical seed)
    (stageData : StageBuilderData builder ⟨⟨layer.cnA, layer.cnM⟩, inRow, outRow⟩
      (project (jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val) compactEndpoint inRow outRow))
    (placed :
      let publicBlock := cast (congrArg (fun c => ZK60.Block.BlockPublic (c.over shieldS0)) cal) blockPublic.pub
      InstalledTablesPlaced layer publicBlock builder.provider)
    (counter : t.counter.val + 819 ≤ U64.max) :
    let program := stageLoop hashFn hash installedProvider builder entries ⟨true, true⟩ proofs
    let P := jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val
    ∃ out, slots_loop.run program.hashFn program.builderFn t program.hash program.builder program.schedule
      program.entries program.routes program.proofs acc seed = ok out ∧
      modelRun P blockDefinitionFailure program.proofs out =
        jSlotsLoop H P block.val (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha) [] 0
          (program.proofs.val.map SlotVerify.Whole.proofOf) (modelAcc acc) [] (modelTr t) := by
  let P := project (jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val)
    compactEndpoint inRow outRow
  have source := installedNumbers_jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val
  have numbers : InstalledNumbers P := ⟨source.shapes, source.terms, source.draws, source.columns⟩
  have room := SlotVerify.Counter.initial_counter_room hashFn hash installedProvider builder entries
    ⟨true, true⟩ proofs ⟨⟨layer.cnA, layer.cnM⟩, inRow, outRow⟩ P numbers stageData entriesMatch exactProofs
    t acc seed counter
  exact installed_public_table_stage_run hashFn hash H hashAgrees builder entries proofs
    tag previousIn previousOut inRow outRow checkOpening publicRun block layer blockPublic layerAt blockAt cal
    t acc seed incoming outgoing entriesMatch exactProofs noClaims noHistory canonical stageData placed room

end SlotVerify.InstalledPublic

#print axioms SlotVerify.InstalledPublic.installed_public_table_stage_run_bounded
