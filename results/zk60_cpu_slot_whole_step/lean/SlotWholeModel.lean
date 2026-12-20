import SlotAccumulator
import SlotStepBounds

set_option autoImplicit false

namespace SlotVerify.Whole

open ZK60.Exec
open ZK60.Exec.Block (Acc BlockParams Hist SlotDef SlotProof SlotRec Tab slotAcc slotDefChecks slotShape
  slotStep hostedSum tabVals tabVal oneMinusProd labPbSlot labPbScalar labPbTerm)
open ZK60.Exec.Slot (SlotDefW SlotProofW SlotOutW TabV SlotErr claimedW valsGo selW irEvalW
  gValW privCount slotVerifyW slotC slotT1 slotT3 isZero_false)
open slot_ir_eval
open SlotVerify.Accumulate (privateTables modelPrivate modelKind)

def forgetClaim : Tab → TabV
  | .eq point start => .eq start point
  | .pub values => .pub values
  | .priv _ => .priv

abbrev DefinitionData := slot_ir_eval.slot_step.DefinitionData

structure DefinitionDataMatches (P : BlockParams) (slot : Nat) (data : DefinitionData) (df : SlotDef) : Prop where
  ordinal : (modelSlot data.core).slot = slot
  main : (modelSlot data.core).n = (slotShape P slot).1
  extension : (modelSlot data.core).ext = (slotShape P slot).2.1
  degree : (modelSlot data.core).degree = (slotShape P slot).2.2
  terminalTables : (modelSlot data.core).tabs = df.tabs.map forgetClaim
  claimTables : data.private_tables.val.map modelPrivate = privateTables df.tabs
  hosted : (modelSlot data.core).hosted = df.hosted
  kind : modelKind data.kind = P.kind slot
  polynomial : ∀ values, irEvalW (modelSlot data.core).ir values = df.poly values

/-- The native builder adapter implements the model definition on precisely the shared draws. -/
def DefinitionMatches (P : BlockParams) (slot : Nat) (hist : Hist) (draws : List Fp2)
    (result : Except String DefinitionData) : Prop :=
  match result, P.define slot hist draws with
  | .ok data, .ok df => DefinitionDataMatches P slot data df
  | .error native, .error model => native = model
  | _, _ => False

def proofWords (p : SlotProof) : SlotProofW := ⟨p.scalar, p.rounds, p.terms⟩

theorem private_count (tables : List Tab) :
    privCount (tables.map forgetClaim) = (tables.filter Tab.isPriv).length := by
  induction tables with
  | nil => rfl
  | cons table rest ih =>
    cases table <;> simp [privCount, forgetClaim, Tab.isPriv, TabV.isPriv, List.filter_cons] at ih ⊢ <;> omega

theorem hosted_sum (prior : List Fp2) (inputs : List (Nat × Fp2)) (scalar : Fp2)
    (safe : ∀ p ∈ inputs, p.1 < prior.length) :
    hostedSum prior scalar inputs = .ok (claimedW scalar inputs prior) := by
  induction inputs generalizing scalar with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨i, coef⟩
    have bound := safe (i, coef) (List.mem_cons_self)
    simp only [hostedSum, bound, ↓reduceIte, claimedW, List.foldl_cons]
    exact ih _ (fun p hp => safe p (List.mem_cons_of_mem _ hp))

theorem tuples_of_values (factor : Fp2) (rho terms : List Fp2) (tabs : List Tab) :
    ∀ index values, valsGo factor rho terms index (tabs.map forgetClaim) = some values →
      tabVals factor rho terms tabs index = .ok values := by
  induction tabs with
  | nil =>
    intro index values h
    simpa [valsGo, tabVals] using h
  | cons tab rest ih =>
    intro index values h
    cases tab with
    | eq pt start =>
      by_cases fits : start + pt.length ≤ rho.length
      · have eqSize : ((rho.drop start).take pt.length).length = pt.length := by
          rw [List.length_take, List.length_drop, Nat.min_eq_left]
          omega
        simp only [List.map_cons, forgetClaim, valsGo, fits, ↓reduceIte] at h
        obtain ⟨remaining, hrest, val⟩ := Option.map_eq_some_iff.mp h
        simp only [tabVals, tabVal, fits, ↓reduceIte, eqPoint, eqSize, ih _ _ hrest]
        rw [← val]
      · simp [forgetClaim, valsGo, fits] at h
    | pub vector =>
      cases he : evalMleExt vector rho with
      | none => simp [forgetClaim, valsGo, he] at h
      | some v =>
        simp only [List.map_cons, forgetClaim, valsGo, he] at h
        obtain ⟨remaining, hrest, val⟩ := Option.map_eq_some_iff.mp h
        simp only [tabVals, tabVal, he, ih _ _ hrest]
        rw [← val]
    | priv p =>
      cases ht : terms[index]? with
      | none => simp [forgetClaim, valsGo, ht] at h
      | some v =>
        simp only [List.map_cons, forgetClaim, valsGo, ht] at h
        obtain ⟨remaining, hrest, val⟩ := Option.map_eq_some_iff.mp h
        simp only [tabVals, tabVal, ih _ _ hrest, List.getD_eq_getElem?_getD, ht, Option.getD_some]
        rw [← val]

def coreError (s : Nat) (slotName : String) : SlotErr → String
  | .cZero => "zero CFS mask challenge; discard attempt"
  | .termCount => s!"private block: slot {s} terminal count"
  | .sc err => s!"slot {s} [{slotName}]: {err.msg}"
  | .vals => "private block: terminal values"
  | .degenerate => "degenerate terminal mask challenge; discard attempt"

def finish (P : BlockParams) (slot : Nat) (draws : List Fp2) (p : SlotProof) (acc : Acc)
    (df : SlotDef) (result : Except SlotErr SlotOutW × Tr) : Except String (SlotRec × Acc × Tr) :=
  match result with
  | (.error reason, _) => .error (coreError slot (P.name slot) reason)
  | (.ok output, tr) =>
    let main := (slotShape P slot).1
    .ok (⟨draws, output.c, p.scalar, output.claimed, output.rhoFull.take main,
      output.rhoFull.drop main, p.terms, output.fin⟩,
      slotAcc P slot acc df output.c p.scalar output.gVal output.rhoFull p.terms, tr)

def wordSlot (P : BlockParams) (s : Nat) (df : SlotDef) (ir : ZK60.Exec.Slot.Ir Fp2) : SlotDefW :=
  ⟨s, (slotShape P s).1, (slotShape P s).2.1, (slotShape P s).2.2, df.tabs.map forgetClaim, df.hosted, ir⟩

theorem wordSlot_eq (P : BlockParams) (s : Nat) (data : DefinitionData) (df : SlotDef)
    (h : DefinitionDataMatches P s data df) :
    modelSlot data.core = wordSlot P s df (modelSlot data.core).ir := by
  have ordinal := h.ordinal
  have main := h.main
  have ext := h.extension
  have degree := h.degree
  have tabs := h.terminalTables
  have hosts := h.hosted
  generalize modelSlot data.core = d at ordinal main ext degree tabs hosts ⊢
  cases d
  simp only [wordSlot, SlotDefW.mk.injEq]
  exact ⟨ordinal, main, ext, degree, tabs, hosts, trivial⟩

private theorem bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

private theorem bind_error {α β : Type} (reason : String) (f : α → Except String β) :
    (Except.error reason >>= f) = .error reason := rfl

private theorem guard_ok (b : Bool) (message : String) (h : ¬b = true) : Block.exGuard b message = .ok () := by
  rw [Block.exGuard, ite_eq_right h]

private theorem guard_error (b : Bool) (message : String) (h : b = true) :
    Block.exGuard b message = .error message := by
  rw [Block.exGuard, ite_eq_left h]

private def legacyCore (H : HIn → Dig) (P : BlockParams) (s : Nat) (draws : List Fp2)
    (df : SlotDef) (p : SlotProof) (acc : Acc) (ct : Fp2 × Tr) : Except String (SlotRec × Acc × Tr) := do
  Block.exGuard ct.1.isZero "zero CFS mask challenge; discard attempt"
  Block.exGuard (decide (p.terms.length ≠ (df.tabs.filter Tab.isPriv).length)) s!"private block: slot {s} terminal count"
  let claimed ← hostedSum acc.scalars p.scalar df.hosted
  let d := slotShape P s
  let sv := scVerify H claimed d.2.2 (d.1 + d.2.1) p.rounds (ct.2.absorbFp2 H labPbScalar [p.scalar])
  let fr ← Block.scCheck s (P.name s) sv.1
  let rho := fr.2.take d.1
  let es := fr.2.drop d.1
  let values ← tabVals (oneMinusProd es) rho p.terms df.tabs 0
  Block.exGuard (es.any (fun e => e.isZero || decide (e = Fp2.one)))
    "degenerate terminal mask challenge; discard attempt"
  let g := (fr.1.sub (df.poly values)).mul ct.1.inv
  pure (⟨draws, ct.1, p.scalar, claimed, rho, es, p.terms, fr.1⟩,
    slotAcc P s acc df ct.1 p.scalar g fr.2 p.terms, sv.2.absorbFp2 H labPbTerm p.terms)

set_option maxHeartbeats 25000 in
private theorem legacyCore_refines (H : HIn → Dig) (P : BlockParams) (s : Nat) (draws : List Fp2)
    (df : SlotDef) (ir : ZK60.Exec.Slot.Ir Fp2) (p : SlotProof) (acc : Acc) (afterDraws : Tr)
    (poly : ∀ values, irEvalW ir values = df.poly values)
    (host : ∀ h ∈ df.hosted, h.1 < acc.scalars.length) (positive : 1 ≤ (slotShape P s).2.2)
    (fits : ∀ tab ∈ df.tabs.map forgetClaim, ZK60.Exec.SlotStep.tableFits (slotShape P s).1 tab) :
    legacyCore H P s draws df p acc (slotC H (wordSlot P s df ir) afterDraws) =
      finish P s draws p acc df (slotVerifyW H (wordSlot P s df ir) acc.scalars (proofWords p) afterDraws) := by
  let d := wordSlot P s df ir
  let ct := slotC H d afterDraws
  let claimed := claimedW p.scalar df.hosted acc.scalars
  have hc : hostedSum acc.scalars p.scalar df.hosted = .ok claimed := hosted_sum acc.scalars df.hosted p.scalar host
  unfold slotVerifyW legacyCore
  change
    (Block.exGuard ct.1.isZero _ >>= _) =
      finish P s draws p acc df (if ct.1.isZero then _ else _)
  by_cases zero : ct.1.isZero = true
  · rw [guard_error _ _ zero, bind_error, ite_eq_left zero]
    rfl
  rw [guard_ok _ _ zero, bind_ok, ite_eq_right zero]
  have count : privCount d.tabs = (df.tabs.filter Tab.isPriv).length := private_count df.tabs
  by_cases enough : p.terms.length = privCount d.tabs
  · have good : p.terms.length = (df.tabs.filter Tab.isPriv).length := enough.trans count
    have g₁ : ¬decide (p.terms.length ≠ (df.tabs.filter Tab.isPriv).length) = true := by simp [good]
    rw [guard_ok _ _ g₁, bind_ok, hc, bind_ok]
    have g₂ : ¬(proofWords p).terms.length ≠ privCount d.tabs := not_not_intro enough
    rw [ite_eq_right g₂]
    dsimp only
    have sameSc :
        scVerify H (claimedW (proofWords p).scalar (wordSlot P s df ir).hosted acc.scalars)
          (wordSlot P s df ir).degree ((wordSlot P s df ir).n + (wordSlot P s df ir).ext) (proofWords p).rounds
          (slotT3 H (wordSlot P s df ir) (proofWords p) afterDraws) =
        scVerify H claimed (slotShape P s).2.2 ((slotShape P s).1 + (slotShape P s).2.1) p.rounds
          ((slotC H (wordSlot P s df ir) afterDraws).2.absorbFp2 H labPbScalar [p.scalar]) := rfl
    rw [sameSc]
    generalize run : scVerify H claimed (slotShape P s).2.2 ((slotShape P s).1 + (slotShape P s).2.1)
      p.rounds ((slotC H (wordSlot P s df ir) afterDraws).2.absorbFp2 H labPbScalar [p.scalar]) = result
    obtain ⟨rounds, t₄⟩ := result
    cases rounds with
    | error refusal => rfl
    | ok accepted =>
      obtain ⟨fin, rhoFull⟩ := accepted
      let rho := rhoFull.take d.n
      let es := rhoFull.drop d.n
      have accepted : (scVerify H (claimedW (proofWords p).scalar d.hosted acc.scalars) d.degree (d.n + d.ext)
          (proofWords p).rounds (slotT3 H d (proofWords p) afterDraws)).1 = .ok (fin, rhoFull) :=
        congrArg Prod.fst (sameSc.trans run)
      obtain ⟨values, evalValues, _⟩ := ZK60.Exec.SlotStep.slotTerminalValues H d acc.scalars (proofWords p)
        afterDraws fin rhoFull positive fits enough accepted
      have legacyValues : tabVals (oneMinusProd es) rho p.terms df.tabs 0 = .ok values :=
        tuples_of_values _ _ _ _ _ _ evalValues
      simp only [Block.scCheck, bind_ok]
      change (tabVals (oneMinusProd es) rho p.terms df.tabs 0 >>= _) =
          finish P s draws p acc df (match valsGo (selW es) rho p.terms 0 d.tabs with
            | none => _
            | some values => _)
      change valsGo (selW es) rho p.terms 0 d.tabs = some values at evalValues
      rw [legacyValues, bind_ok, evalValues]
      dsimp only
      have degenerateEq : (rhoFull.drop (slotShape P s).1).any
          (fun e => e.isZero || decide (e = Fp2.one)) =
            ZK60.Exec.Slot.degenerate (rhoFull.drop (wordSlot P s df ir).n) := rfl
      rw [degenerateEq]
      by_cases bad : ZK60.Exec.Slot.degenerate (rhoFull.drop (wordSlot P s df ir).n) = true
      · rw [guard_error _ _ bad, bind_error, ite_eq_left bad]
        rfl
      · rw [guard_ok _ _ bad, bind_ok, ite_eq_right bad]
        simp only [finish, gValW]
        have samePoly : irEvalW (wordSlot P s df ir).ir values = df.poly values := poly values
        rw [samePoly]
        rfl
  · have wrong : p.terms.length ≠ (df.tabs.filter Tab.isPriv).length := by rwa [← count]
    have wrongWords : (proofWords p).terms.length ≠ privCount (wordSlot P s df ir).tabs := enough
    rw [guard_error _ _ (by simp [wrong]), bind_error, ite_eq_left wrongWords]
    rfl

private theorem compare_success {α β : Type} (result : Except String α) (left right : α → Except String β)
    (matched : ∀ a, result = .ok a → left a = right a) :
    (result >>= left) = (result >>= right) := by
  cases result with
  | error e => rfl
  | ok a => exact matched a rfl

set_option maxHeartbeats 25000 in
private theorem slotStep_defined_legacy (H : HIn → Dig) (P : BlockParams) (s : Nat) (hist : Hist)
    (p : SlotProof) (acc : Acc) (start : Tr) (df : SlotDef) (ir : ZK60.Exec.Slot.Ir Fp2)
    (defined : P.define s hist (start.challengeFp2Vec H (P.draws s)).1 = .ok df) :
    let dr := start.challengeFp2Vec H (P.draws s)
    slotStep H P s hist p acc start = (slotDefChecks P s acc df >>= fun _ =>
      legacyCore H P s dr.1 df p acc (slotC H (wordSlot P s df ir) dr.2)) := by
  unfold slotStep
  dsimp only
  rw [defined, bind_ok]
  rfl

set_option maxHeartbeats 35000 in
theorem slotStep_using_core (H : HIn → Dig) (P : BlockParams) (s : Nat) (hist : Hist)
    (p : SlotProof) (acc : Acc) (start : Tr) (data : DefinitionData) (df : SlotDef)
    (dfRun : P.define s hist (start.challengeFp2Vec H (P.draws s)).1 = .ok df)
    (builderEq : DefinitionDataMatches P s data df)
    (safe : slotDefChecks P s acc df = .ok () →
      (∀ h ∈ df.hosted, h.1 < acc.scalars.length) ∧ 1 ≤ (modelSlot data.core).degree ∧
      ∀ tab ∈ (modelSlot data.core).tabs, ZK60.Exec.SlotStep.tableFits (modelSlot data.core).n tab) :
    slotStep H P s hist p acc start = (do
      slotDefChecks P s acc df
      finish P s (start.challengeFp2Vec H (P.draws s)).1 p acc df
        (slotVerifyW H (modelSlot data.core) acc.scalars (proofWords p)
          (start.challengeFp2Vec H (P.draws s)).2)) := by
  let dr := start.challengeFp2Vec H (P.draws s)
  let ir := (modelSlot data.core).ir
  have modelEq : modelSlot data.core = wordSlot P s df ir := wordSlot_eq P s data df builderEq
  rw [slotStep_defined_legacy H P s hist p acc start df ir dfRun, modelEq]
  apply compare_success
  intro result checked
  cases result
  obtain ⟨host, positive, fits⟩ := safe checked
  rw [modelEq] at positive fits
  exact legacyCore_refines H P s dr.1 df ir p acc dr.2 builderEq.polynomial host positive fits

end SlotVerify.Whole

#print axioms SlotVerify.Whole.slotStep_using_core
