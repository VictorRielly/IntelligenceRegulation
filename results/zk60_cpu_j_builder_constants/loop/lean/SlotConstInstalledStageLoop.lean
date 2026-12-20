import SlotConstStageLoop
import SlotConstProjectedDefinition
import SlotConstLoopRows

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Ordered

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig MTag Tr)
open ZK60.Exec.Block
open ZK60.J (blocks)
open ZK60.J.Blk (jSlotsLoop)
open ZK60.RunShape (ClassifyRunPublicP RunBlock)
open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (shieldExportU1)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (jPkR lrV2)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open SlotIrEval (toWord)
open SlotVerify.Accumulate (modelAcc)
open SlotVerify.Endpoint (project)
open SlotVerify.Routed (compactEndpoint installedRoutesMatch)
open SlotVerify.TableBuilder (projected_jPkR_define)
open SlotVerify.TableBuilder.Native (StageBuilderData blockDefinitionFailure)
open SlotVerify.Whole (InstalledNumbers installedNumbers_jPkR proofOf)
open private jPkR_routed from SlotRoutedCaptured

/-- Complete ordered run with the builder installed at the projected J v2 endpoint rows. -/
theorem installed_table_stage_run {Backend Provider : Type}
    (hashFn : StepHash Backend) (hash : Backend) (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H)
    (provider : block_definition.PublicTableProvider Provider) (builder : block_definition.StageDefinition Provider)
    (entries : Slice slot_step.Entry) (proofs : Slice Proof)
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
    (calls :
      let publicBlock :=
        cast (congrArg (fun c => ZK60.Block.BlockPublic (c.over shieldS0)) cal) blockPublic.pub
      StageCallInputs (stageLoop hashFn hash provider builder entries ⟨true, true⟩ proofs) provider
        ⟨⟨layer.cnA, layer.cnM⟩, inRow, outRow⟩
        (pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock) (shieldShape layer).nG)
        (project (jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val) compactEndpoint inRow outRow)
        t acc seed) :
    let program := stageLoop hashFn hash provider builder entries ⟨true, true⟩ proofs
    let P := jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val
    ∃ out, slots_loop.run program.hashFn program.builderFn t program.hash program.builder program.schedule
      program.entries program.routes program.proofs acc seed = ok out ∧
      modelRun P blockDefinitionFailure program.proofs out =
        jSlotsLoop H P block.val (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha) [] 0
          (program.proofs.val.map proofOf) (modelAcc acc) [] (modelTr t) := by
  let installed := jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val
  let projected := project installed compactEndpoint inRow outRow
  have source := installedNumbers_jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val
  have numbers : InstalledNumbers projected := ⟨source.shapes, source.terms, source.draws, source.columns⟩
  have definition := projected_jPkR_define lrV2 tag previousIn previousOut inRow outRow checkOpening
    publicRun block.val layer blockPublic layerAt blockAt cal
  obtain ⟨out, ran, matched⟩ :=
    table_stage_run_refines hashFn hash H hashAgrees provider builder entries ⟨true, true⟩ proofs
      projected block.val ⟨⟨layer.cnA, layer.cnM⟩, inRow, outRow⟩ _ t acc seed
      numbers rfl stageData incoming outgoing definition entriesMatch exactProofs
      (installedRoutesMatch block) noClaims noHistory canonical calls
  exact ⟨out, ran,
    installed_loop_rows H installed inRow outRow block.val blockDefinitionFailure proofs t acc seed out
      (jPkR_routed lrV2 tag previousIn previousOut checkOpening publicRun block) matched⟩

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.installed_table_stage_run
