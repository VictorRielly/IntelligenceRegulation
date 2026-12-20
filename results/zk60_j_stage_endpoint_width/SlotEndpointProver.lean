import ZK60Formal.Lib.SegmentRun.JHonest.ConcreteSlots

set_option autoImplicit false

namespace SlotVerify.Endpoint.Prover

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Exec.StageV (atLog)
open ZK60.J.Blk (ioLane jSlotClaims)
open ZK60.J.Run (jStRoute)
open ZK60.Circuit (GF)
open ZK60.HonestClassify (SlotData ofK polySlotData scProve slotC slotD slotN slotProve slotRho slotSP slotT4)
open ZK60.HonestOpen (MTable)
open ZK60.Lib.SegmentRun.JHonest (jStSlotProve LivePairs PreparedPairSource)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor advance proveLoop)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (checkSelected ownSlotData proveFromPrepared proveOwnedSlot)
open ZK60.Lib.SegmentRun.JHonest.ConcreteSlots
open ZK60.ProtocolClassify (stgPrivVals stgWords)

variable {K : Type} [Field K] [Algebra GF K]
variable (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- In the installed producer, the boundary census uses the logical plane.
The ordinary assignment of that lane disregards its physical claim. -/
def IgnoresBoundary (assign : Cm → Block.ZClaim → K) (tabs : List Tab) : Prop :=
  ∀ p : Priv, Tab.priv p ∈ tabs → (p.cm = .inp ∨ p.cm = .out) →
    ∀ left right : Block.ZClaim, assign p.cm left = assign p.cm right

theorem ordinary_words_width (P : BlockParams) (width : Nat) (assign : Cm → Block.ZClaim → K)
    (rho es : List Fp2) (tabs : List Tab) (ignore : IgnoresBoundary assign tabs) :
    stgPrivVals U hbij (atLog P width) assign rho es tabs =
      stgPrivVals U hbij P assign rho es tabs := by
  induction tabs with
  | nil => rfl
  | cons table rest ih =>
    have ht : IgnoresBoundary assign rest :=
      fun p hp cm left right => ignore p (List.mem_cons_of_mem _ hp) cm left right
    cases table with
    | eq point start => exact ih ht
    | pub values => exact ih ht
    | priv p =>
      simp only [stgPrivVals, ih ht]
      congr 2
      cases cm : p.cm with
      | a | h => simp [buildClaim, rowLog, cm]
      | inp =>
        rw [← cm]
        exact ignore p List.mem_cons_self (Or.inl cm) _ _
      | out =>
        rw [← cm]
        exact ignore p List.mem_cons_self (Or.inr cm) _ _

theorem private_words_width (P : BlockParams) (width : Nat) (assign : Cm → Block.ZClaim → K)
    (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (df : SlotDef)
    (rho es : List Fp2) (ignore : IgnoresBoundary assign df.tabs) :
    privateWords U hbij (atLog P width) assign sel plane pair df rho es =
      privateWords U hbij P assign sel plane pair df rho es := by
  unfold privateWords
  rw [ordinary_words_width U hbij P width assign rho es df.tabs ignore]

theorem slot_polynomial_width (P : BlockParams) (width : Nat) (assign : Cm → Block.ZClaim → K)
    (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (s : Nat) (df : SlotDef)
    (x : Fin (slotN P s) → K) (ignore : IgnoresBoundary assign df.tabs) :
    slotPolynomial U hbij (atLog P width) assign sel plane pair s df x =
      slotPolynomial U hbij P assign sel plane pair s df x := by
  unfold slotPolynomial
  change (match tabVals _ _ (privateWords U hbij (atLog P width) assign sel plane pair df _ _) df.tabs 0 with
    | .ok vals => (df.poly vals).toK U
    | .error _ => 0) = _
  rw [private_words_width U hbij P width assign sel plane pair df _ _ ignore]
  rfl

theorem concrete_slot_callbacks_width (P : BlockParams) (width : Nat) (assign : Hist → Cm → Block.ZClaim → K)
    (select : Nat → Option Lane) (plane : Lane → List Fp) (M : MTable) (pair : Fp2)
    (s : Nat) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2)
    (ignore : IgnoresBoundary (assign hist) df.tabs) :
    let new := slotData U hbij (atLog P width) assign select plane M pair
    let old := slotData U hbij P assign select plane M pair
    new.scalar s hist acc df c = old.scalar s hist acc df c ∧
      new.strat s hist acc df c = old.strat s hist acc df c ∧
      ∀ point, new.terms s hist acc df c point = old.terms s hist acc df c point := by
  have poly : slotPolynomial U hbij (atLog P width) (assign hist) (select s) plane pair s df =
      slotPolynomial U hbij P (assign hist) (select s) plane pair s df :=
    funext fun x => slot_polynomial_width U hbij P width _ _ _ _ _ _ x ignore
  refine ⟨?_, ?_, ?_⟩
  · simp only [slotData, polySlotData, poly]
    rfl
  · simp only [slotData, polySlotData, poly]
    rfl
  · intro point
    exact private_words_width U hbij P width _ _ _ _ df _ _ ignore

/-- Each word of `SlotProof` uses the same scalar, strategy and terminals
at the same challenges when the sampled callback reads agree. -/
theorem emitted_proof_width (H : HIn → Dig) (P : BlockParams) (width s : Nat)
    (Dnew : SlotData (atLog P width)) (Dold : SlotData P)
    (hist : Hist) (acc : Acc) (df : SlotDef) (t : Tr)
    (scalar : Dnew.scalar s hist acc df (slotC H P s t) = Dold.scalar s hist acc df (slotC H P s t))
    (strategy : Dnew.strat s hist acc df (slotC H P s t) = Dold.strat s hist acc df (slotC H P s t))
    (terms : ∀ point,
      Dnew.terms s hist acc df (slotC H P s t) point = Dold.terms s hist acc df (slotC H P s t) point) :
    slotSP H (atLog P width) Dnew s hist acc t df = slotSP H P Dold s hist acc t df := by
  have c : slotC H (atLog P width) s t = slotC H P s t := rfl
  have cut (value : Fp2) : slotT4 H (atLog P width) s t value = slotT4 H P s t value := rfl
  simp only [slotSP, c, scalar, cut, strategy, terms]
  rfl

private def eraseTemporaryClaims (r : SlotProof × SlotRec × Acc × Tr) : SlotProof × SlotRec × Acc × Tr :=
  (r.1, r.2.1, { r.2.2.1 with claims := {} }, r.2.2.2)

private theorem map_branch {α β : Type} (condition : Prop) [Decidable condition]
    (yes no : Except Unit α) (project : α → β) :
    (if condition then yes else no).map project = (if condition then yes.map project else no.map project) := by
  split <;> rfl

private theorem map_refusal {α β : Type} (project : α → β) :
    (Except.error ()).map project = .error () := rfl

set_option maxHeartbeats 20000 in
theorem honest_slot_erased_width (H : HIn → Dig) (P : BlockParams) (width s : Nat)
    (Dnew : SlotData (atLog P width)) (Dold : SlotData P) (hist : Hist) (acc : Acc) (t : Tr)
    (callbacks : ∀ df, P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df →
      Dnew.scalar s hist acc df (slotC H P s t) = Dold.scalar s hist acc df (slotC H P s t) ∧
      Dnew.strat s hist acc df (slotC H P s t) = Dold.strat s hist acc df (slotC H P s t) ∧
      ∀ point, Dnew.terms s hist acc df (slotC H P s t) point = Dold.terms s hist acc df (slotC H P s t) point) :
    (slotProve H (atLog P width) Dnew s hist acc t).map eraseTemporaryClaims =
      (slotProve H P Dold s hist acc t).map eraseTemporaryClaims := by
  cases hdf : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
  | error reason => simp only [slotProve, hdf]
  | ok df =>
    obtain ⟨hs, hd, hw⟩ := callbacks df hdf
    have proofEq := emitted_proof_width H P width s Dnew Dold hist acc df t hs hd hw
    have c : slotC H (atLog P width) s t = slotC H P s t := rfl
    have shape : slotShape (atLog P width) s = slotShape P s := rfl
    have checks : slotDefChecks (atLog P width) s acc df = slotDefChecks P s acc df := rfl
    have rhoEq : slotRho H (atLog P width) Dnew s hist acc t df = slotRho H P Dold s hist acc t df := by
      simp only [slotRho, proofEq]
      rfl
    have transcriptEq (sc : Fp2) :
        scProve H (slotN (atLog P width) s) (Dnew.strat s hist acc df (slotC H P s t))
            (slotT4 H (atLog P width) s t sc) =
          scProve H (slotN P s) (Dold.strat s hist acc df (slotC H P s t)) (slotT4 H P s t sc) := by
      rw [hd]
      rfl
    simp only [slotProve, hdf, shape, c, checks, proofEq, rhoEq, transcriptEq, map_branch, map_refusal]
    apply congrArg (fun tail : Except Unit (SlotProof × SlotRec × Acc × Tr) =>
      if (slotC H P s t).isZero = true then .error ()
      else if ((slotRho H P Dold s hist acc t df).drop (slotShape P s).1).any
          (fun x => x.isZero || decide (x = Fp2.one)) = true then .error ()
      else tail)
    cases slotDefChecks P s acc df with
    | error _ => rfl
    | ok _ =>
      cases hostedSum acc.scalars (slotSP H P Dold s hist acc t df).scalar df.hosted with
      | error _ => rfl
      | ok _ =>
        cases tabVals (oneMinusProd ((slotRho H P Dold s hist acc t df).drop (slotShape P s).1))
          ((slotRho H P Dold s hist acc t df).take (slotShape P s).1)
          (slotSP H P Dold s hist acc t df).terms df.tabs 0 <;> rfl

/-- The verifier keeps only ordinary A/H claims and the routed boundary
record at a slot whose private boundary tables all select that record. -/
def OnlyRouted (sel : Option Lane) (tabs : List Tab) : Prop :=
  ∀ p : Priv, .priv p ∈ tabs → ∀ lane, ioLane p.cm = some lane → sel = some lane

theorem routed_claims_width (P : BlockParams) (width : Nat) (sel : Option Lane)
    (rho es terms : List Fp2) (tabs : List Tab) (n : Nat)
    (claims : Claims4) (records : List (Lane × TermClaim)) (routed : OnlyRouted sel tabs) :
    jSlotClaims (atLog P width) sel rho es terms tabs n claims records =
      jSlotClaims P sel rho es terms tabs n claims records := by
  induction tabs generalizing n claims records with
  | nil => rfl
  | cons tab rest ih =>
    have tail : OnlyRouted sel rest := fun p hp l hl => routed p (List.mem_cons_of_mem _ hp) l hl
    cases tab with
    | eq point start => exact ih n claims records tail
    | pub values => exact ih n claims records tail
    | priv p =>
      cases cm : p.cm with
      | a | h =>
        have same (pt : List Fp2) (cd mc value : Fp2) :
            buildClaim (atLog P width) p pt cd mc value = buildClaim P p pt cd mc value := by
          simp [buildClaim, rowLog, cm]
        cases sel <;> simp [jSlotClaims, ioLane, cm, same, ih, tail]
      | inp =>
        have hs := routed p List.mem_cons_self Lane.input (by simp [cm, ioLane])
        subst sel
        simp only [jSlotClaims, cm, ioLane, ↓reduceIte]
        split <;> first | exact ih _ _ _ tail | rfl
      | out =>
        have hs := routed p List.mem_cons_self Lane.output (by simp [cm, ioLane])
        subst sel
        simp only [jSlotClaims, cm, ioLane, ↓reduceIte]
        split <;> first | exact ih _ _ _ tail | rfl

private def finishStage (P : BlockParams) (sel : Option Lane) (s : Nat) (hist : Hist) (acc : Acc)
    (step : Except Unit (SlotProof × SlotRec × Acc × Tr)) : Except Unit ZK60.Lib.SegmentRun.JHonest.OwnedSlot.SlotRun :=
  match step with
  | .error _ => .error ()
  | .ok (sp, r, acc', t') =>
    match P.define s hist r.draws with
    | .error _ => .error ()
    | .ok df =>
      match jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims [] with
      | .error _ => .error ()
      | .ok (cl, new) => .ok (sp, r, { acc' with claims := cl }, new, t')

private theorem finishStage_erased (P : BlockParams) (sel : Option Lane) (s : Nat) (hist : Hist)
    (acc : Acc) (step : Except Unit (SlotProof × SlotRec × Acc × Tr)) :
    finishStage P sel s hist acc (step.map eraseTemporaryClaims) = finishStage P sel s hist acc step := by
  cases step with
  | error u => rfl
  | ok out =>
    obtain ⟨sp, r, a, t⟩ := out
    rfl

private theorem finishStage_width (P : BlockParams) (width : Nat) (sel : Option Lane) (s : Nat)
    (hist : Hist) (acc : Acc) (step : Except Unit (SlotProof × SlotRec × Acc × Tr))
    (routed : ∀ draws df, P.define s hist draws = .ok df → OnlyRouted sel df.tabs) :
    finishStage (atLog P width) sel s hist acc step = finishStage P sel s hist acc step := by
  cases step with
  | error u => rfl
  | ok out =>
    obtain ⟨sp, r, a, t⟩ := out
    cases hd : P.define s hist r.draws with
    | error e => simp only [finishStage, hd]
    | ok df =>
      simp only [finishStage, hd, routed_claims_width P width sel r.rho r.es r.terms df.tabs 0
        acc.claims [] (routed r.draws df hd)]

private theorem stageProve_eq_finish (H : HIn → Dig) (P : BlockParams) (D : SlotData P)
    (sel : Option Lane) (s : Nat) (hist : Hist) (acc : Acc) (t : Tr) :
    jStSlotProve H P D sel s hist acc t = (match jStRoute H P sel s hist t with
      | .error _ => .error ()
      | .ok _ => finishStage P sel s hist acc (slotProve H P D s hist acc t)) := by
  unfold jStSlotProve
  rfl

set_option maxHeartbeats 30000 in
theorem routed_prover_slot_width (H : HIn → Dig) (P : BlockParams) (width : Nat)
    (sel : Option Lane) (s : Nat) (hist : Hist) (acc : Acc) (t : Tr)
    (Dnew : SlotData (atLog P width)) (Dold : SlotData P)
    (routed : ∀ draws df, P.define s hist draws = .ok df → OnlyRouted sel df.tabs)
    (callbacks : ∀ df, P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df →
      Dnew.scalar s hist acc df (slotC H P s t) = Dold.scalar s hist acc df (slotC H P s t) ∧
      Dnew.strat s hist acc df (slotC H P s t) = Dold.strat s hist acc df (slotC H P s t) ∧
      ∀ point, Dnew.terms s hist acc df (slotC H P s t) point = Dold.terms s hist acc df (slotC H P s t) point) :
    jStSlotProve H (atLog P width) Dnew sel s hist acc t = jStSlotProve H P Dold sel s hist acc t := by
  have route : jStRoute H (atLog P width) sel s hist t = jStRoute H P sel s hist t := rfl
  rw [stageProve_eq_finish, stageProve_eq_finish, route]
  cases jStRoute H P sel s hist t with
  | error e => rfl
  | ok u =>
    change finishStage (atLog P width) sel s hist acc (slotProve H (atLog P width) Dnew s hist acc t) =
      finishStage P sel s hist acc (slotProve H P Dold s hist acc t)
    rw [← finishStage_erased (atLog P width), ← finishStage_erased P,
      honest_slot_erased_width H P width s Dnew Dold hist acc t callbacks]
    exact finishStage_width P width sel s hist acc _ routed

set_option maxHeartbeats 30000 in
theorem consumed_pair_slot_width (H : HIn → Dig) (P : BlockParams) (width s : Nat)
    (Dnew : Fp2 → SlotData (atLog P width)) (Dold : Fp2 → SlotData P)
    (source : PreparedPairSource) (stage : Stage) (lane : Lane)
    (hist : Hist) (acc : Acc) (t : Tr) (pairs : LivePairs) (census : Census)
    (routed : ∀ draws df, P.define s hist draws = .ok df → OnlyRouted (some lane) df.tabs)
    (callbacks : ∀ pair df, P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df →
      (Dnew pair).scalar s hist acc df (slotC H P s t) = (Dold pair).scalar s hist acc df (slotC H P s t) ∧
      (Dnew pair).strat s hist acc df (slotC H P s t) = (Dold pair).strat s hist acc df (slotC H P s t) ∧
      ∀ point, (Dnew pair).terms s hist acc df (slotC H P s t) point =
        (Dold pair).terms s hist acc df (slotC H P s t) point) :
    proveFromPrepared H (atLog P width) Dnew source stage lane s hist acc t pairs census =
      proveFromPrepared H P Dold source stage lane s hist acc t pairs census := by
  let plane := ZK60.Lib.SegmentRun.JHonest.OwnedSlot.sourcePlane source pairs.next
  have run (pair : Fp2) :
      jStSlotProve H (atLog P width) (ownSlotData (atLog P width) Dnew lane plane pair)
        (some lane) s hist acc t =
      jStSlotProve H P (ownSlotData P Dold lane plane pair) (some lane) s hist acc t := by
    apply routed_prover_slot_width H P width (some lane) s hist acc t _ _ routed
    intro df hdf
    obtain ⟨hs, hr, ht⟩ := callbacks pair df hdf
    refine ⟨hs, hr, fun point => ?_⟩
    simp only [ownSlotData, ht]
    rfl
  dsimp only [plane] at run
  have sameCheck (pair : Fp2) (r : ZK60.Lib.SegmentRun.JHonest.OwnedSlot.SlotRun) :
      checkSelected (atLog P width) plane pair lane s hist r = checkSelected P plane pair lane s hist r := rfl
  dsimp only [plane] at sameCheck
  simp only [proveFromPrepared, proveOwnedSlot, run, sameCheck]

/-- A width change is permitted at each slot whose boundary data uses the
installed routed assignment. Slots at the same width need no premise. -/
def PermitsWidthChange (P : BlockParams) (assign : Hist → Cm → Block.ZClaim → K)
    (select : Nat → Option Lane) (before after : Nat → Nat) : Prop :=
  ∀ s, after s = before s ∨
    ∀ hist draws df, P.define s hist draws = .ok df →
      OnlyRouted (select s) df.tabs ∧ IgnoresBoundary (assign hist) df.tabs

set_option maxHeartbeats 35000 in
theorem concrete_advance_width (H : HIn → Dig) (P : BlockParams) (before after : Nat → Nat)
    (assign : Hist → Cm → Block.ZClaim → K) (select : Nat → Option Lane)
    (plane : Lane → List Fp) (M : MTable) (source : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (permits : PermitsWidthChange P assign select before after)
    (s : Nat) (state : SlotCursor) :
    advance H P after select (fun ix => slotData U hbij (atLog P (after ix)) assign select plane M)
        source stage beta gamma alpha s state =
      advance H P before select (fun ix => slotData U hbij (atLog P (before ix)) assign select plane M)
        source stage beta gamma alpha s state := by
  cases permits s with
  | inl same =>
    exact congrArg (fun width =>
      advance H P (fun _ => width) select (fun _ => slotData U hbij (atLog P width) assign select plane M)
        source stage beta gamma alpha s state) same
  | inr permitted =>
    let base := atLog P (before s)
    let hist := histOf beta gamma alpha state.recs
    have callbacks (pair : Fp2) (df : SlotDef)
        (hd : base.define s hist (state.tr.challengeFp2Vec H (base.draws s)).1 = .ok df) :=
      concrete_slot_callbacks_width U hbij base (after s) assign select plane M pair s hist state.acc df
        (slotC H base s state.tr) (permitted hist _ df hd).2
    cases hs : select s with
    | none =>
      have routed (draws : List Fp2) (df : SlotDef) (hd : base.define s hist draws = .ok df) :
          OnlyRouted none df.tabs := hs ▸ (permitted hist draws df hd).1
      have step := routed_prover_slot_width H base (after s) none s hist state.acc state.tr
        (slotData U hbij (atLog base (after s)) assign select plane M Fp2.zero)
        (slotData U hbij base assign select plane M Fp2.zero) routed (callbacks Fp2.zero)
      simp only [advance, hs]
      congr 1
    | some lane =>
      have routed (draws : List Fp2) (df : SlotDef) (hd : base.define s hist draws = .ok df) :
          OnlyRouted (some lane) df.tabs := hs ▸ (permitted hist draws df hd).1
      have step := consumed_pair_slot_width H base (after s) s
        (slotData U hbij (atLog base (after s)) assign select plane M)
        (slotData U hbij base assign select plane M) source stage lane hist state.acc state.tr state.pairs
        state.census routed callbacks
      simp only [advance, hs]
      congr 1

theorem concrete_proveLoop_width (H : HIn → Dig) (P : BlockParams) (before after : Nat → Nat)
    (assign : Hist → Cm → Block.ZClaim → K) (select : Nat → Option Lane)
    (plane : Lane → List Fp) (M : MTable) (source : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (permits : PermitsWidthChange P assign select before after)
    (count s : Nat) (initial : SlotCursor) :
    proveLoop H P after select (fun ix => slotData U hbij (atLog P (after ix)) assign select plane M)
        source stage beta gamma alpha count s initial =
      proveLoop H P before select (fun ix => slotData U hbij (atLog P (before ix)) assign select plane M)
        source stage beta gamma alpha count s initial := by
  induction count generalizing s initial with
  | zero => rfl
  | succ count ih =>
    simp only [proveLoop, concrete_advance_width U hbij H P before after assign select plane M
      source stage beta gamma alpha permits, ih]

end SlotVerify.Endpoint.Prover

#print axioms SlotVerify.Endpoint.Prover.concrete_slot_callbacks_width
#print axioms SlotVerify.Endpoint.Prover.emitted_proof_width
#print axioms SlotVerify.Endpoint.Prover.honest_slot_erased_width
#print axioms SlotVerify.Endpoint.Prover.routed_prover_slot_width
#print axioms SlotVerify.Endpoint.Prover.concrete_proveLoop_width
