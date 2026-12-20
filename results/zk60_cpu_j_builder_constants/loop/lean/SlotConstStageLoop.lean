import SlotConstStageBuilder
import SlotConstLoopHistory
import SlotConstStageGeometry
import SlotConstStageStepInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace SlotVerify.Ordered

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig)
open ZK60.Exec.Block
open ZK60.J.Blk (jSlotsLoop)
open SlotIrEval (toWord values)
open SlotVerify.Accumulate (modelAcc ScheduleFits)
open SlotVerify.Capture (Geometry snapshot claimExtents)
open SlotVerify.Routed (BuilderAgreesOnDraws RoutesMatch)
open SlotVerify.Whole (BuiltDefinition DefinitionMatches InstalledNumbers modelDefinition
  definition_draws_refines proofOf captureSchedule)
open SlotVerify.TableBuilder (StageInputs stageProgram shieldSlot programGeometry programClaims shipped_program_geometry
  definition_program_geometry)
open SlotVerify.TableBuilder.Native (StageBuilderData StageProviderCall blockDefinitionFailure native_stage_definition_matches)
open private captureSchedule_fits from SlotWholeExamples

private theorem native_toWord : SlotVerify.TableBuilder.Native.toWord = SlotIrEval.toWord := rfl

def stageLoop {Backend Provider : Type} (hashFn : StepHash Backend) (hash : Backend)
    (provider : block_definition.PublicTableProvider Provider) (builder : block_definition.StageDefinition Provider)
    (entries : Slice slot_step.Entry) (routes : routed_step.Routes) (proofs : Slice Proof) :
    Program Backend (block_definition.StageDefinition Provider) :=
  ⟨hashFn, hash, block_definition.StageDefinition.Insts.Slot_ir_evalSlots_loopBlockDefinitionBuilder provider,
    builder, captureSchedule, entries, routes, proofs⟩

/-- Data supplied at an actual loop call. The verifier constructs the definitions from these calls. -/
structure StageCallInputs {Backend Provider : Type}
    (program : Program Backend (block_definition.StageDefinition Provider))
    (provider : block_definition.PublicTableProvider Provider)
    (stage : StageInputs) (expected : PubTabs) (P : BlockParams)
    (initial : Transcript) (acc : accumulator.Accumulator) (seed : slots_loop.History) : Prop where
  tables : ∀ (i : Usize) (now : Transcript) (state : accumulator.Accumulator) (history : slots_loop.History)
      (completed : Completed) (inside : i.val < program.entries.length)
      (draws : alloc.vec.Vec field.Fp2) (after : Transcript),
    Reached program initial acc seed i now state history completed →
    slot_step.definition_draws program.hashFn now program.hash program.entries.val[i.val].draw_count =
      ok (draws, after) →
    StageProviderCall provider program.builder.provider stage expected program.entries.val[i.val].slot
      history draws.deref
  counter : ∀ (i : Usize) (now : Transcript) (state : accumulator.Accumulator) (history : slots_loop.History)
      (completed : Completed) (inside : i.val < program.entries.length),
    Reached program initial acc seed i now state history completed →
    now.counter.val + program.entries.val[i.val].draw_count.val + 1 +
      ((slotShape P i.val).1 + (slotShape P i.val).2.1) ≤ U64.max

/-- The normal ordered loop uses the exact native table-driven builder. -/
theorem table_stage_run_refines {Backend Provider : Type} (hashFn : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H)
    (provider : block_definition.PublicTableProvider Provider) (builder : block_definition.StageDefinition Provider)
    (entries : Slice slot_step.Entry) (routes : routed_step.Routes) (proofs : Slice Proof)
    (P : BlockParams) (block : Nat) (stage : StageInputs) (expected : PubTabs)
    (t : Transcript) (acc : accumulator.Accumulator) (seed : slots_loop.History)
    (numbers : InstalledNumbers P) (endpoint : P.endpointLogN = 12)
    (stageData : StageBuilderData builder stage P)
    (incoming : stage.ioIn = 128 ∨ stage.ioIn = 130) (outgoing : stage.ioOut = 128)
    (installed : P.define = defineS (stageProgram stage) expected)
    (entriesMatch : entries.val = shieldEntries) (exactProofs : proofs.length = 23)
    (route : RoutesMatch routes block) (noClaims : modelAcc acc = {}) (noHistory : seed.draws.val = [])
    (canonical : HeaderCanonical seed)
    (calls : StageCallInputs (stageLoop hashFn hash provider builder entries routes proofs)
      provider stage expected P t acc seed) :
    let program := stageLoop hashFn hash provider builder entries routes proofs
    ∃ out, slots_loop.run program.hashFn program.builderFn t program.hash program.builder program.schedule
      program.entries program.routes program.proofs acc seed = ok out ∧
      modelRun P blockDefinitionFailure program.proofs out =
        jSlotsLoop H P block (toWord seed.beta) (toWord seed.gamma) (toWord seed.alpha) [] 0
          (program.proofs.val.map proofOf) (modelAcc acc) [] (modelTr t) := by
  let program := stageLoop hashFn hash provider builder entries routes proofs
  have limits : ScheduleLimits program P := shieldLimits program P numbers entriesMatch exactProofs
  have drawBounds (slot : Nat) (inside : slot < program.entries.length) :
      program.entries.val[slot].draw_count.val ≤ 64 := shield_draw_count_bounded _ entriesMatch slot inside
  have drawsRoom (i : Usize) (now : Transcript) (current : accumulator.Accumulator)
      (history : slots_loop.History) (completed : Completed) (inside : i.val < program.entries.length)
      (live : Reached program t acc seed i now current history completed) :
      now.counter.val + program.entries.val[i.val].draw_count.val ≤ U64.max := by
    have room : now.counter.val + program.entries.val[i.val].draw_count.val + 1 +
        ((slotShape P i.val).1 + (slotShape P i.val).2.1) ≤ U64.max :=
      calls.counter i now current history completed inside live
    omega
  have ready : CallsReady program H P block blockDefinitionFailure t acc seed := by
    intro i now current history completed hproof inside live space
    have scheduled : i.val < 23 := exactProofs ▸ hproof
    let entry := program.entries.val[i.val]
    have ordinal : entry.slot.val = i.val := limits.ordinal i.val inside
    have inShield : i.val < shieldEntries.length := by
      rw [← entriesMatch]
      exact inside
    have exactEntry : entry = shieldEntries[i.val]'inShield := by
      simp only [entry, show program.entries.val = shieldEntries from entriesMatch]
    have facts := shieldEntry_numbers P numbers i.val inShield
    have drawCount : entry.draw_count.val = P.draws entry.slot.val := by rw [ordinal, exactEntry]; exact facts.2.1
    have expectedTerms : entry.expected_terms.val = slotTerms P entry.slot.val := by
      rw [ordinal, exactEntry]; exact facts.2.2
    let symbolic := shieldSlot stage i.val
    let g := programGeometry (slotShape P i.val) symbolic
    let claims := programClaims symbolic
    have cert := shipped_program_geometry stage incoming outgoing i.val scheduled
    have proof : g.main < 32 ∧ g.valid i.val ∧ SlotVerify.Capture.AccBounds g claims 14 12 ∧
        SlotVerify.Capture.privateCount g = slotTerms P i.val := by
      simpa only [g, claims, symbolic, slotShape, numbers.shapes, numbers.terms] using cert
    have cap : CapturedBounds P program.schedule entry g claims := by
      refine ⟨?_, proof.1, ?_, proof.2.2.1, ?_,
        ?_, captureSchedule_fits P numbers.shapes,
        ?_, rfl, rfl, numbers.columns, endpoint⟩
      · rw [ordinal]
        rfl
      · simpa only [ordinal] using proof.2.1
      · simpa only [ordinal] using proof.2.2.2
      · simpa only [ordinal] using limits.terms i.val hproof
      · rw [ordinal]
        exact scheduled
    obtain ⟨pastCount, pastSizes⟩ :=
      reached_history_row_sizes program H hashAgrees P t acc seed noHistory limits drawBounds drawsRoom
        i now current history completed live
    have histCanon := reached_history_canonical program t acc seed canonical noHistory
      i now current history completed live
    have wordRun (words : alloc.vec.Vec field.Fp2) (after : Transcript)
        (drawn : slot_step.definition_draws program.hashFn now program.hash entry.draw_count = ok (words, after)) :
        ∃ result,
          (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn).define
            ⟨program.builder, history⟩ entry.slot words.deref = ok result ∧
          DefinitionMatches P entry.slot.val (modelHistory history) (values words.deref)
            (modelDefinition blockDefinitionFailure result) ∧
          ∀ data, result = .Ok data →
            SlotIrEval.modelIr data.core.ir =
              symbolic.ir.map (Sym.eval (modelHistory history) i.val (values words.deref)) := by
      have bound : words.val.length ≤ 64 :=
        (native_draw_count program.hashFn program.hash H hashAgrees now after entry.draw_count
          (drawsRoom i now current history completed inside live) words drawn).trans_le (drawBounds i.val inside)
      have drawCanon := definition_draws_canonical program.hashFn program.hash now entry.draw_count words after drawn
      have currentCanon := histCanon_of_draws history (words.val.map toWord) histCanon drawCanon
      have providerCall := calls.tables i now current history completed inside words after live drawn
      obtain ⟨result, ran, matched, exactIr⟩ :=
        native_stage_definition_matches provider program.builder P stage stageData entry.slot
          (by simpa only [ordinal] using scheduled) history words.deref
          (by simpa only [ordinal] using pastCount.le) pastSizes
          (by simpa [alloc.vec.Vec.deref] using bound)
          (by simpa only [native_toWord, values, alloc.vec.Vec.deref, Slice.from_val] using currentCanon)
          expected providerCall installed
      refine ⟨result, ran, ?_, ?_⟩
      · simpa only [values, native_toWord] using matched
      · intro data accepted
        simpa only [symbolic, ordinal, values, native_toWord] using exactIr data accepted
    have geometry (after : Transcript) (data : SlotVerify.Whole.DefinitionData) (df : SlotDef)
        (actual : BuiltDefinition program.hashFn program.hash
          (slots_loop.AtHistory.Insts.Slot_ir_evalSlot_stepDefinitionBuilder program.builderFn)
          ⟨program.builder, history⟩ H P (modelHistory history) now entry after data df)
        (checked : slotDefChecks P entry.slot.val (modelAcc current) df = .ok ()) :
        snapshot data.core = g ∧ claimExtents data.private_tables.deref = claims := by
      obtain ⟨words, drawn, built⟩ := actual.draws
      obtain ⟨result, ran, _, exactIr⟩ := wordRun words after drawn
      rw [ran] at built
      have ir := exactIr data (Result.ok_injective built)
      obtain ⟨reference, read, modelWords, _, _⟩ :=
        definition_draws_refines program.hashFn program.hash H hashAgrees now entry.draw_count
          (drawsRoom i now current history completed inside live)
      rw [drawn] at read
      rw [← Result.ok_injective read] at modelWords
      have exposed : defineS (stageProgram stage) expected i.val (modelHistory history)
          (values words.deref) = .ok df := by
        have eq := actual.defined
        rw [← drawCount, ← modelWords, ordinal, installed] at eq
        simpa [values, alloc.vec.Vec.deref] using eq
      have defined := (defineS_ok exposed).2
      have tabs : df.tabs = symbolic.tabs.map (TabS.eval (Sym.eval (modelHistory history) i.val
          (values words.deref)) (expected i.val (modelHistory history) (values words.deref))) := congrArg SlotDef.tabs defined
      have hosts : df.hosted = symbolic.hosted.map (fun (j, coefficient) =>
          (j, coefficient.eval (modelHistory history) i.val (values words.deref))) := congrArg SlotDef.hosted defined
      have related : SlotVerify.Whole.DefinitionDataMatches P i.val data df := by simpa only [ordinal] using actual.relation
      exact definition_program_geometry P i.val (modelAcc current) symbolic _ _ data df related tabs hosts ir
        (by simpa only [ordinal] using checked)
    have counter : now.counter.val + entry.draw_count.val + 1 + (g.main + g.extension) ≤ U64.max :=
      calls.counter i now current history completed inside live
    exact definition_step_inputs program H hashAgrees P block blockDefinitionFailure now current history entry
      program.proofs.val[i.val] g claims cap route drawCount expectedTerms
      (fun words after drawn => by
        obtain ⟨result, ran, agreement, _⟩ := wordRun words after drawn
        exact ⟨result, ran, agreement⟩)
      geometry (by simpa only [ordinal] using space) counter
  exact run_refines program H hashAgrees P block blockDefinitionFailure t acc seed limits noClaims noHistory ready

end SlotVerify.Ordered

#print axioms SlotVerify.Ordered.table_stage_run_refines
