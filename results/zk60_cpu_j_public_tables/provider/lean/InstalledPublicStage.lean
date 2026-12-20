import ProviderMatch
import SlotConstInstalledStageLoop

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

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

abbrev InstalledStage := block_definition.StageDefinition public_table_provider.InstalledPublicTables

/-- The remaining run-time condition for reached stages, including room for the actual draws. -/
def StageCounterRoom {Backend : Type} (program : Program Backend InstalledStage) (P : BlockParams)
    (initial : Transcript) (acc : accumulator.Accumulator) (seed : slots_loop.History) : Prop :=
  ∀ (i : Usize) (now : Transcript) (state : accumulator.Accumulator) (history : slots_loop.History)
      (completed : Completed) (inside : i.val < program.entries.length),
    Reached program initial acc seed i now state history completed →
    now.counter.val + program.entries.val[i.val].draw_count.val + 1 +
      ((slotShape P i.val).1 + (slotShape P i.val).2.1) ≤ U64.max

theorem installed_provider_calls {Backend : Type}
    (layer : ShieldLayer) (data : ZK60.Block.BlockPublic (ZK60.RunShape.Shield.shieldShape layer))
    (program : Program Backend InstalledStage) (H : HIn → Dig)
    (hashAgrees : HashAgrees program.hashFn program.hash H)
    (stage : StageInputs) (P : BlockParams) (initial : Transcript)
    (acc : accumulator.Accumulator) (seed : slots_loop.History)
    (entriesMatch : program.entries.val = shieldEntries)
    (placed : InstalledTablesPlaced layer data program.builder.provider)
    (room : StageCounterRoom program P initial acc seed) :
    StageCallInputs program installedProvider stage (installedPublic layer data) P initial acc seed := by
  refine ⟨?_, room⟩
  intro i now state history completed inside draws after live drawn
  let entry := program.entries.val[i.val]
  have present : entry ∈ shieldEntries := entriesMatch ▸ List.getElem_mem inside
  have space : now.counter.val + entry.draw_count.val ≤ U64.max := by
    have cap := room i now state history completed inside live
    change now.counter.val + entry.draw_count.val + 1 +
      ((slotShape P i.val).1 + (slotShape P i.val).2.1) ≤ U64.max at cap
    omega
  have length := native_draw_count program.hashFn program.hash H hashAgrees now after entry.draw_count space draws drawn
  apply native_stage_provider_call layer data program.builder.provider placed stage entry.slot
    (shipped_entry_slot entry present) history draws.deref
  simpa only [alloc.vec.Vec.deref, Slice.from_val, length] using shipped_fold_draw_counts entry present

/-- The installed verifier derives every public table at the reached history and draw buffer. -/
theorem installed_public_table_stage_run {Backend : Type}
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
    (counter : StageCounterRoom (stageLoop hashFn hash installedProvider builder entries ⟨true, true⟩ proofs)
      (project (jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val) compactEndpoint inRow outRow)
      t acc seed) :
    let program := stageLoop hashFn hash installedProvider builder entries ⟨true, true⟩ proofs
    let P := jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val
    ∃ out, slots_loop.run program.hashFn program.builderFn t program.hash program.builder program.schedule
      program.entries program.routes program.proofs acc seed = ok out ∧
      modelRun P blockDefinitionFailure program.proofs out =
        jSlotsLoop H P block.val (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha) [] 0
          (program.proofs.val.map SlotVerify.Whole.proofOf) (modelAcc acc) [] (modelTr t) := by
  let data := cast (congrArg (fun c => ZK60.Block.BlockPublic (c.over shieldS0)) cal) blockPublic.pub
  let program := stageLoop hashFn hash installedProvider builder entries ⟨true, true⟩ proofs
  let P := project (jPkR lrV2 tag previousIn previousOut checkOpening publicRun block.val) compactEndpoint inRow outRow
  have calls := installed_provider_calls layer data program H hashAgrees ⟨⟨layer.cnA, layer.cnM⟩, inRow, outRow⟩
    P t acc seed entriesMatch placed counter
  exact installed_table_stage_run hashFn hash H hashAgrees installedProvider builder entries proofs
    tag previousIn previousOut inRow outRow checkOpening publicRun block layer blockPublic layerAt blockAt cal t acc seed
    incoming outgoing entriesMatch exactProofs noClaims noHistory canonical stageData calls

end SlotVerify.InstalledPublic

#print axioms SlotVerify.InstalledPublic.installed_provider_calls
#print axioms SlotVerify.InstalledPublic.installed_public_table_stage_run
