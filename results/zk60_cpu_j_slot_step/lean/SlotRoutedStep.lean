import SlotRoutedChecked

set_option autoImplicit false

namespace SlotVerify.Routed

open Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr)
open ZK60.Exec.Block (BlockParams Hist SlotDef slotShape slotTerms slotStep slotDefChecks)
open ZK60.Exec.Slot (slotVerifyW)
open ZK60.J (Lane)
open ZK60.J.Blk (selected routeOk jSlotStep)
open SlotIrEval (values)
open SlotVerify.Accumulate (modelAcc modelPrivate privateTables)
open SlotVerify.Whole (DefinitionData DefinitionDataMatches DefinitionMatches BuiltDefinition AccReady
  modelDefinition proofOf finish modelStepResult definition_draws_refines entry_checks_refine
  checkReason slotStep_using_core)
open private core_shape proofOf_roundtrip from SlotWholeRefinement

private theorem route_refines (P : BlockParams) (slot : Usize) (lane : Option routed_step.Lane)
    (data : DefinitionData) (df : SlotDef) (relation : DefinitionDataMatches P slot.val data df) :
    ∃ good, routed_step.route_checks lane data.private_tables.deref = ok good ∧
      routeDefined (lane.map modelLane) df =
        (if good then .ok () else .error "joint boundary: unexpected block terminal layout") := by
  cases lane with
  | none => exact ⟨true, rfl, rfl⟩
  | some ln =>
    have tables : data.private_tables.deref.val.map modelPrivate = privateTables df.tabs := by
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using relation.claimTables
    refine ⟨routeOk (modelLane ln) df.tabs, ?_, rfl⟩
    simp only [routed_step.route_checks, routes_refine, routeOnPrivate, tables]

private theorem route_projection (lane : Option Lane) :
    (lane.map nativeLane).map modelLane = lane := by
  cases lane with
  | none => rfl
  | some l => cases l <;> rfl

private def nativeDefinition {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (after : Transcript)
    (schedule : accumulator.Schedule) (e : slot_step.Entry) (routes : routed_step.Routes)
    (p : Proof) (acc : accumulator.Accumulator) (draws : WordsVec) : Result NativeResult := do
  let result ← builderFn.define builder e.slot draws.deref
  match result with
  | .Ok data =>
    let lane ← routed_step.selected routes e.slot
    let passes ← routed_step.route_checks lane data.private_tables.deref
    if passes then routed_step.checked_routed hashFn after hash acc schedule e data lane p draws
    else ok (.Err .TerminalLayout, after, acc)
  | .Err reason => ok (.Err (.Step (.Definition reason)), after, acc)

private theorem withDraws {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (t after : Transcript)
    (schedule : accumulator.Schedule) (e : slot_step.Entry) (routes : routed_step.Routes)
    (p : Proof) (acc : accumulator.Accumulator) (draws : WordsVec)
    (drawRun : slot_step.definition_draws hashFn t hash e.draw_count = ok (draws, after)) :
    routed_step.step hashFn builderFn t hash builder schedule e routes p acc =
      nativeDefinition hashFn hash builderFn builder after schedule e routes p acc draws := by
  simp only [routed_step.step, drawRun, bind_ok, nativeDefinition]
  rfl

private theorem native_route_refusal {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder)
    (t after : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry)
    (routes : routed_step.Routes) (p : Proof) (acc : accumulator.Accumulator) (draws : WordsVec)
    (data : DefinitionData) (lane : Option routed_step.Lane)
    (drawRun : slot_step.definition_draws hashFn t hash e.draw_count = ok (draws, after))
    (built : builderFn.define builder e.slot draws.deref = ok (.Ok data))
    (selectedRun : routed_step.selected routes e.slot = ok lane)
    (routeRun : routed_step.route_checks lane data.private_tables.deref = ok false) :
    routed_step.step hashFn builderFn t hash builder schedule e routes p acc = ok (.Err .TerminalLayout, after, acc) := by
  rw [withDraws hashFn hash builderFn builder t after schedule e routes p acc draws drawRun]
  simp only [nativeDefinition, built, selectedRun, routeRun, bind_ok, Bool.false_eq_true, ↓reduceIte]

set_option maxHeartbeats 65000 in
theorem step_refines {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H) (P : BlockParams) (k : Nat) (hist : Hist)
    (t : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (routes : routed_step.Routes)
    (p : Proof) (acc : accumulator.Accumulator)
    (builderAgrees : BuilderAgreesOnDraws hashFn hash builderFn builder names P e hist t)
    (routeAgrees : RoutesMatch routes k)
    (drawCount : e.draw_count.val = P.draws e.slot.val) (drawRoom : t.counter.val + e.draw_count.val ≤ U64.max)
    (expected : e.expected_terms.val = slotTerms P e.slot.val)
    (shift : (slotShape P e.slot.val).1 < UScalarTy.Usize.numBits)
    (geometry : ∀ after data df, BuiltDefinition hashFn hash builderFn builder H P hist t e after data df →
      slotDefChecks P e.slot.val (modelAcc acc) df = .ok () → StepGeometry after data.core acc.scalars.deref)
    (capacity : ∀ after data df v, BuiltDefinition hashFn hash builderFn builder H P hist t e after data df →
      slotDefChecks P e.slot.val (modelAcc acc) df = .ok () →
      (slotVerifyW H (modelSlot data.core) (modelAcc acc).scalars (modelProof p) (modelTr after)).1 =
        .ok (modelOut v) → AccReady P schedule acc e.slot data v p) :
    ∃ out, routed_step.step hashFn builderFn t hash builder schedule e routes p acc = ok out ∧
      modelRoutedResult P e.slot.val names p out =
        jSlotStep H P k e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) := by
  obtain ⟨⟨draws, after⟩, drawRun, drawn, afterTr, _⟩ :=
    definition_draws_refines hashFn hash H hashAgrees t e.draw_count drawRoom
  obtain ⟨built, builderRun, agreement⟩ := builderAgrees draws after drawRun
  let logical := (modelTr t).challengeFp2Vec H (P.draws e.slot.val)
  have sameDraws : values draws.deref = logical.1 := by
    rw [show logical = (modelTr t).challengeFp2Vec H e.draw_count.val by simp only [logical, drawCount]]
    simpa only [values, alloc.vec.Vec.deref, Slice.from_val] using drawn
  have sameTr : modelTr after = logical.2 := by simpa only [logical, ← drawCount] using afterTr
  rw [sameDraws] at agreement
  cases modelBuilt : P.define e.slot.val hist logical.1 with
  | error reason =>
    cases built with
    | Ok data => simp only [DefinitionMatches, modelDefinition, modelBuilt] at agreement
    | Err code =>
      have text : names code = reason := by
        simpa only [DefinitionMatches, modelDefinition, modelBuilt] using agreement
      refine ⟨(.Err (.Step (.Definition code)), after, acc), ?_, ?_⟩
      · rw [withDraws hashFn hash builderFn builder t after schedule e routes p acc draws drawRun]
        simp only [nativeDefinition, builderRun, bind_ok]
      · rw [step_of_refused_definition H P k e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) reason modelBuilt]
        simp only [modelRoutedResult, modelStepResult, Except.map, text]
  | ok df =>
    cases built with
    | Err code => simp only [DefinitionMatches, modelDefinition, modelBuilt] at agreement
    | Ok data =>
      have relation : DefinitionDataMatches P e.slot.val data df := by
        simpa only [DefinitionMatches, modelDefinition, modelBuilt] using agreement
      have actual : BuiltDefinition hashFn hash builderFn builder H P hist t e after data df :=
        ⟨⟨draws, drawRun, builderRun⟩, modelBuilt, relation⟩
      let lane := (selected k e.slot.val).map nativeLane
      have selection : routed_step.selected routes e.slot = ok lane := select_refines routes e.slot k routeAgrees
      have laneEq : lane.map modelLane = selected k e.slot.val := route_projection _
      have routed := step_of_definition H P k e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) df modelBuilt
      obtain ⟨good, routeRun, modelRoute⟩ := route_refines P e.slot lane data df relation
      rw [laneEq] at modelRoute
      cases good with
      | false =>
        refine ⟨(.Err .TerminalLayout, after, acc),
          native_route_refusal hashFn hash builderFn builder t after schedule e routes p acc draws data lane
            drawRun builderRun selection routeRun, ?_⟩
        rw [routed, modelRoute]
        rfl
      | true =>
        have routeFirst :
            jSlotStep H P k e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) =
              finishModel P (selected k e.slot.val) df (modelAcc acc)
                (slotStep H P e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t)) := by
          rw [routed, modelRoute]
          rfl
        obtain ⟨out, checked, projected⟩ :=
          checked_refines hashFn hash H hashAgrees P names after schedule e data df lane p draws acc relation
            expected shift (geometry after data df actual) (fun v => capacity after data df v actual)
        have body := slotStep_using_core H P e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t)
          data df modelBuilt relation
          (fun pass => core_shape data df after P e.slot.val acc relation (geometry after data df actual pass))
        have rawModel : slotStep H P e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) =
            checkedModel H P e.slot.val data df after p draws acc := by
          rw [body]
          unfold checkedModel
          rw [sameDraws, sameTr, proofOf_roundtrip p]
        refine ⟨out, ?_, ?_⟩
        · rw [withDraws hashFn hash builderFn builder t after schedule e routes p acc draws drawRun]
          simp only [nativeDefinition, builderRun, selection, routeRun, checked, bind_ok, ↓reduceIte]
        · rw [projected, laneEq, routeFirst, rawModel]

end SlotVerify.Routed

#print axioms SlotVerify.Routed.step_refines
