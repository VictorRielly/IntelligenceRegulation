import SlotWholeDraws
import SlotWholeSchedule

set_option autoImplicit false

namespace SlotVerify.Whole

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp2)
open ZK60.Exec.Block
open ZK60.Exec.Slot (slotVerifyW SlotOutW)

open SlotIrEval (values toWord)
open SlotVerify.Accumulate
  (modelAcc modelKind modelHosted modelPrivate privateTables FunctionalFits ClaimTablesFit ClaimCapacity mainSlice apply_slot_refines)

abbrev NativeStepResult := core.result.Result slot_step.Accepted slot_step.StepRefusal × Transcript × accumulator.Accumulator

def proofOf (p : Proof) : SlotProof :=
  ⟨(modelProof p).scalar, (modelProof p).rounds, (modelProof p).terms⟩

def modelDefinition (names : U32 → String) (result : core.result.Result DefinitionData U32) : Except String DefinitionData :=
  match result with
  | .Ok data => .ok data
  | .Err reason => .error (names reason)

def BuilderAgrees {Builder : Type} (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder)
    (names : U32 → String) (P : BlockParams) (s : Usize) (hist : Hist) : Prop :=
  ∀ draws, ∃ result, builderFn.define builder s draws = ok result ∧
    DefinitionMatches P s.val hist (values draws) (modelDefinition names result)

/-- The definition and transcript used by this particular call. -/
structure BuiltDefinition {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (H : HIn → Dig)
    (P : BlockParams) (hist : Hist) (t : Transcript) (e : slot_step.Entry)
    (t' : Transcript) (data : DefinitionData) (df : SlotDef) : Prop where
  draws : ∃ words, slot_step.definition_draws hashFn t hash e.draw_count = ok (words, t') ∧
    builderFn.define builder e.slot words.deref = ok (.Ok data)
  defined : P.define e.slot.val hist ((modelTr t).challengeFp2Vec H (P.draws e.slot.val)).1 = .ok df
  relation : DefinitionDataMatches P e.slot.val data df

def modelStepResult (P : BlockParams) (slot : Nat) (names : U32 → String) (proof : Proof)
    (result : NativeStepResult) : Except String (SlotRec × Acc × Tr) :=
  match result.1 with
  | .Err (.Definition code) => .error (names code)
  | .Err (.Verification cause) => .error (coreError slot (P.name slot) (modelSlotRefusal cause))
  | .Err other => .error (checkReason slot other)
  | .Ok r =>
    let v := modelOut r.verified
    let n := (slotShape P slot).1
    .ok (⟨r.draws.val.map toWord, v.c, toWord proof.scalar, v.claimed, v.rhoFull.take n,
      v.rhoFull.drop n, (modelProof proof).terms, v.fin⟩, modelAcc result.2.2, modelTr result.2.1)

/-- Machine and array capacities for the transition after slot verification. -/
structure AccReady (P : BlockParams) (schedule : accumulator.Schedule) (acc : accumulator.Accumulator)
    (slot : Usize) (data : DefinitionData) (v : Verified) (proof : Proof) : Prop where
  fits : FunctionalFits P schedule acc slot data.core.hosted.deref v.challenges.deref
  main : (schedule.shape.val[slot.val]'fits.slotBound).main = data.core.main_rounds
  cut : data.core.main_rounds.val ≤ v.challenges.deref.length
  tables : ClaimTablesFit P schedule data.private_tables.deref (mainSlice v.challenges.deref data.core.main_rounds)
    (v.challenges.deref.drop data.core.main_rounds) proof.terminals.deref
  claims : ClaimCapacity acc.claims data.private_tables.deref.length
  challenges : acc.challenges.length < Usize.max
  scalars : acc.scalars.length < Usize.max

private theorem core_shape (data : DefinitionData) (df : SlotDef) (t : Transcript)
    (P : BlockParams) (s : Nat) (acc : accumulator.Accumulator) (relation : DefinitionDataMatches P s data df)
    (geom : StepGeometry t data.core acc.scalars.deref) :
    (∀ h ∈ df.hosted, h.1 < (modelAcc acc).scalars.length) ∧ 1 ≤ (modelSlot data.core).degree ∧
      ∀ table ∈ (modelSlot data.core).tabs, ZK60.Exec.SlotStep.tableFits (modelSlot data.core).n table := by
  refine ⟨?_, geom.rounds.positive, ?_⟩
  · rw [← relation.hosted]
    intro h mem
    change h ∈ data.core.hosted.val.map _ at mem
    obtain ⟨native, hn, rfl⟩ := List.mem_map.mp mem
    have fit := geom.hosted native hn
    simpa only [SlotVerify.modelHosted, modelAcc, List.length_map, alloc.vec.Vec.deref, Slice.from_val,
      Slice.length] using fit
  · intro tab mem
    change tab ∈ data.core.tables.val.map modelTable at mem
    obtain ⟨native, found, rfl⟩ := List.mem_map.mp mem
    have fit := geom.tableGeometry native found
    cases native <;> exact fit

private theorem runAccumulator (P : BlockParams) (slot : Usize) (df : SlotDef) (data : DefinitionData)
    (acc : accumulator.Accumulator) (schedule : accumulator.Schedule) (proof : Proof) (v : Verified)
    (relation : DefinitionDataMatches P slot.val data df) (ready : AccReady P schedule acc slot data v proof) :
    ∃ next, accumulator.apply_slot acc schedule slot data.kind data.private_tables.deref data.core.hosted.deref
        v.c proof.scalar v.challenges.deref proof.terminals.deref v.mask_value = ok next ∧
      modelAcc next = slotAcc P slot.val (modelAcc acc) df (modelOut v).c (toWord proof.scalar)
        (modelOut v).gVal (modelOut v).rhoFull (modelProof proof).terms := by
  have tables : data.private_tables.deref.val.map modelPrivate = privateTables df.tabs := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using relation.claimTables
  have hosts : SlotVerify.Accumulate.modelHosted data.core.hosted.deref = df.hosted := by
    have exactHosts := relation.hosted
    change data.core.hosted.val.map (fun entry => (entry.1.val, toWord entry.2)) = _ at exactHosts
    simpa only [SlotVerify.Accumulate.modelHosted, alloc.vec.Vec.deref, Slice.from_val] using exactHosts
  have result := apply_slot_refines P df acc schedule slot data.core.main_rounds data.kind data.private_tables.deref
    data.core.hosted.deref v.challenges.deref proof.terminals.deref v.c proof.scalar v.mask_value
    ready.fits ready.main ready.cut relation.kind tables hosts
    ready.tables ready.claims ready.challenges ready.scalars
  simpa only [modelProof, modelOut, values, alloc.vec.Vec.deref, Slice.from_val] using result

private theorem proofOf_roundtrip (p : Proof) : modelProof p = proofWords (proofOf p) := by
  cases p
  rfl

private theorem bind_check_ok {α : Type} (f : Unit → Except String α) :
    (Except.ok () >>= f) = f () := rfl

private def finishNative (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator) (draws : WordsVec) (data : DefinitionData)
    (run : core.result.Result Verified SlotRefusal) (endTr : Transcript) : Result NativeStepResult := do
  match run with
  | .Ok v =>
    let next ← accumulator.apply_slot acc schedule e.slot data.kind data.private_tables.deref
      data.core.hosted.deref v.c p.scalar v.challenges.deref p.terminals.deref v.mask_value
    ok (.Ok ⟨draws, v⟩, endTr, next)
  | .Err reason => ok (.Err (.Verification reason), endTr, acc)

private def checkNative {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (t : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator) (draws : WordsVec) (data : DefinitionData) : Result NativeStepResult := do
  let result ← slot_step.entry_checks e acc data
  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
  match branch with
  | .Continue _ =>
    let (verified, ending) ← slot_ir_eval.verify hashFn hash t data.core acc.scalars.deref p
    finishNative schedule e p acc draws data verified ending
  | .Break residual =>
    let failure ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      slot_step.Accepted (core.convert.FromSame slot_step.StepRefusal) residual
    ok (failure, t, acc)

private def defineNative {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder)
    (t : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator) (draws : WordsVec) : Result NativeStepResult := do
  let result ← builderFn.define builder e.slot draws.deref
  match result with
  | .Ok value => checkNative hashFn hash t schedule e p acc draws value
  | .Err reason => ok (.Err (.Definition reason), t, acc)

private theorem with_draws {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder)
    (t t' : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator) (draws : WordsVec)
    (drawn : slot_step.definition_draws hashFn t hash e.draw_count = ok (draws, t')) :
    slot_step.step hashFn builderFn t hash builder schedule e p acc =
      defineNative hashFn hash builderFn builder t' schedule e p acc draws := by
  simp only [slot_step.step, drawn, bind_ok]
  rfl

private theorem step_refuses_definition {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder)
    (t t' : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator) (d : WordsVec) (reason : U32)
    (drawn : slot_step.definition_draws hashFn t hash e.draw_count = ok (d, t'))
    (defined : builderFn.define builder e.slot d.deref = ok (.Err reason)) :
    slot_step.step hashFn builderFn t hash builder schedule e p acc = ok (.Err (.Definition reason), t', acc) := by
  rw [with_draws hashFn hash builderFn builder t t' schedule e p acc d drawn]
  simp only [defineNative, defined, bind_ok]

private theorem check_returns_refusal {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (t : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator) (draws : WordsVec) (data : DefinitionData) (reason : slot_step.StepRefusal)
    (refused : slot_step.entry_checks e acc data = ok (.Err reason)) :
    checkNative hashFn hash t schedule e p acc draws data = ok (.Err reason, t, acc) := by
  simp only [checkNative, refused, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  change Aeneas.Std.bind (Aeneas.Std.bind (ok reason) (fun why =>
      ok (core.result.Result.Err why : core.result.Result slot_step.Accepted slot_step.StepRefusal)))
    (fun failure => ok (failure, t, acc)) = _
  rw [bind_ok, bind_ok]

private theorem check_returns_core {Backend : Type} (hashFn : StepHash Backend) (hash : Backend)
    (t ending : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator) (draws : WordsVec) (data : DefinitionData) (output : core.result.Result Verified SlotRefusal)
    (checked : slot_step.entry_checks e acc data = ok (.Ok ()))
    (verified : slot_ir_eval.verify hashFn hash t data.core acc.scalars.deref p = ok (output, ending)) :
    checkNative hashFn hash t schedule e p acc draws data = finishNative schedule e p acc draws data output ending := by
  simp only [checkNative, checked, verified, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rfl

set_option maxHeartbeats 60000 in
theorem step_refines {Backend Builder : Type} (hashFn : StepHash Backend) (hash : Backend)
    (builderFn : slot_step.DefinitionBuilder Builder) (builder : Builder) (names : U32 → String)
    (H : HIn → Dig) (hashAgrees : HashAgrees hashFn hash H) (P : BlockParams) (hist : Hist)
    (t : Transcript) (schedule : accumulator.Schedule) (e : slot_step.Entry) (p : Proof)
    (acc : accumulator.Accumulator)
    (builderAgrees : BuilderAgrees builderFn builder names P e.slot hist)
    (drawCount : e.draw_count.val = P.draws e.slot.val) (drawRoom : t.counter.val + e.draw_count.val ≤ U64.max)
    (expected : e.expected_terms.val = slotTerms P e.slot.val)
    (shift : (slotShape P e.slot.val).1 < UScalarTy.Usize.numBits)
    (geometry : ∀ t' data df, BuiltDefinition hashFn hash builderFn builder H P hist t e t' data df →
      slotDefChecks P e.slot.val (modelAcc acc) df = .ok () → StepGeometry t' data.core acc.scalars.deref)
    (capacity : ∀ t' data df v, BuiltDefinition hashFn hash builderFn builder H P hist t e t' data df →
      slotDefChecks P e.slot.val (modelAcc acc) df = .ok () →
      (slotVerifyW H (modelSlot data.core) (modelAcc acc).scalars (modelProof p) (modelTr t')).1 =
        .ok (modelOut v) → AccReady P schedule acc e.slot data v p) :
    ∃ out, slot_step.step hashFn builderFn t hash builder schedule e p acc = ok out ∧
      modelStepResult P e.slot.val names p out =
        slotStep H P e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) := by
  obtain ⟨⟨draws, afterDraws⟩, drawRun, modelDraws, drawTr, _⟩ :=
    definition_draws_refines hashFn hash H hashAgrees t e.draw_count drawRoom
  obtain ⟨built, builderRun, agreement⟩ := builderAgrees draws.deref
  have sameDraws : values draws.deref = ((modelTr t).challengeFp2Vec H (P.draws e.slot.val)).1 := by
    rw [← drawCount]
    simpa only [values, alloc.vec.Vec.deref, Slice.from_val] using modelDraws
  have sameTr : modelTr afterDraws = ((modelTr t).challengeFp2Vec H (P.draws e.slot.val)).2 := by
    rwa [← drawCount]
  rw [sameDraws] at agreement
  cases hd : P.define e.slot.val hist ((modelTr t).challengeFp2Vec H (P.draws e.slot.val)).1 with
  | error reason =>
    cases built with
    | Ok data => simp only [DefinitionMatches, modelDefinition, hd] at agreement
    | Err code =>
      have nameEq : names code = reason := by simpa only [DefinitionMatches, modelDefinition, hd] using agreement
      refine ⟨(.Err (.Definition code), afterDraws, acc),
        step_refuses_definition hashFn hash builderFn builder t afterDraws schedule e p acc draws code drawRun builderRun, ?_⟩
      simp only [modelStepResult, nameEq, slotStep, hd]
      rfl
  | ok df =>
    cases built with
    | Err code => simp only [DefinitionMatches, modelDefinition, hd] at agreement
    | Ok data =>
      have relation : DefinitionDataMatches P e.slot.val data df := by
        simpa only [DefinitionMatches, modelDefinition, hd] using agreement
      have builtHere : BuiltDefinition hashFn hash builderFn builder H P hist t e afterDraws data df :=
        ⟨⟨draws, drawRun, builderRun⟩, hd, relation⟩
      have mainShift : data.core.main_rounds.val < UScalarTy.Usize.numBits := by
        change (modelSlot data.core).n < UScalarTy.Usize.numBits
        rw [relation.main]
        exact shift
      obtain ⟨checks, checkRun, checkResult, onlyValidation⟩ :=
        entry_checks_refine P e df data acc relation expected mainShift
      have base := slotStep_using_core H P e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) data df hd relation
        (fun done => core_shape data df afterDraws P e.slot.val acc relation (geometry afterDraws data df builtHere done))
      cases checks with
      | Err reason =>
        have failed : slotDefChecks P e.slot.val (modelAcc acc) df = .error (checkReason e.slot.val reason) :=
          checkResult.symm
        refine ⟨(.Err reason, afterDraws, acc), ?_, ?_⟩
        · rw [with_draws hashFn hash builderFn builder t afterDraws schedule e p acc draws drawRun]
          simp only [defineNative, builderRun, bind_ok]
          exact check_returns_refusal hashFn hash afterDraws schedule e p acc draws data reason checkRun
        · rw [base, failed]
          cases reason <;> first | rfl | exact False.elim onlyValidation
      | Ok passed =>
        cases passed
        have okay : slotDefChecks P e.slot.val (modelAcc acc) df = .ok () := checkResult.symm
        let fits := geometry afterDraws data df builtHere okay
        obtain ⟨⟨run, ending⟩, runEq, modelEq⟩ := verify_refines hashFn hash H hashAgrees afterDraws data.core acc.scalars.deref p fits
        have prior : values acc.scalars.deref = (modelAcc acc).scalars := by
          simp only [values, modelAcc, alloc.vec.Vec.deref, Slice.from_val]
        rw [prior] at modelEq
        have bridge : (modelResult run, modelTr ending) =
            slotVerifyW H (modelSlot data.core) (modelAcc acc).scalars (proofWords (proofOf p))
              ((modelTr t).challengeFp2Vec H (P.draws e.slot.val)).2 := by
          simpa only [proofOf_roundtrip p, ← sameTr] using modelEq
        rw [okay, bind_check_ok] at base
        have baseEq : slotStep H P e.slot.val hist (proofOf p) (modelAcc acc) (modelTr t) =
            finish P e.slot.val ((modelTr t).challengeFp2Vec H (P.draws e.slot.val)).1 (proofOf p) (modelAcc acc) df
              (modelResult run, modelTr ending) := by
          rw [bridge]
          exact base
        cases run with
        | Err cause =>
          refine ⟨(.Err (.Verification cause), ending, acc), ?_, ?_⟩
          · rw [with_draws hashFn hash builderFn builder t afterDraws schedule e p acc draws drawRun]
            simp only [defineNative, builderRun, bind_ok]
            exact check_returns_core hashFn hash afterDraws ending schedule e p acc draws data (.Err cause) checkRun runEq
          · rw [baseEq]
            rfl
        | Ok v =>
          obtain ⟨next, nextRun, nextEq⟩ := runAccumulator P e.slot df data acc schedule p v relation
            (capacity afterDraws data df v builtHere okay (congrArg Prod.fst modelEq).symm)
          refine ⟨(.Ok ⟨draws, v⟩, ending, next), ?_, ?_⟩
          · rw [with_draws hashFn hash builderFn builder t afterDraws schedule e p acc draws drawRun]
            simp only [defineNative, builderRun, bind_ok]
            rw [check_returns_core hashFn hash afterDraws ending schedule e p acc draws data (.Ok v) checkRun runEq]
            simp only [finishNative, nextRun, bind_ok]
          · rw [baseEq]
            simp only [modelStepResult, finish, modelResult, nextEq, ← sameDraws, values,
              alloc.vec.Vec.deref, Slice.from_val, proofOf, modelProof]

end SlotVerify.Whole

#print axioms SlotVerify.Whole.step_refines
