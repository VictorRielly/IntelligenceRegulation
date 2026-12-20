import SlotRoutedChecks
import SlotRoutedRecord

set_option autoImplicit false
set_option maxHeartbeats 100000

namespace SlotVerify.Routed

open Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (BlockParams Claims4 Tab maskCoef oneMinusProd rowLog claimPoint buildClaim)
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (ioLane recordOf jSlotClaims)
open ZK60.Exec.Slot (selW)
open SlotIrEval (fromWord toWord toWord_fromWord values next_index slice_read)
open SlotVerify.Accumulate (modelClaims modelPrivate modelCommitment privateTables ClaimTablesFit ClaimCapacity
  build_claim_refines claim_point_refines push_claim_refines nativeRowLog push)
open private coefficient_loop modelLookup from SlotAccClaimLoop

abbrev Records := alloc.vec.Vec (routed_step.Lane × routed_step.TermClaim)

def modelRecords (records : Records) : List (Lane × TermClaim) :=
  records.val.map fun (lane, record) => (modelLane lane, modelRecord record)

abbrev State := accumulator.Claims × Records × Bool

def modelState (state : State) : Except String (Claims4 × List (Lane × TermClaim)) :=
  if state.2.2 then .ok (modelClaims state.1, modelRecords state.2.1)
  else .error "joint boundary: terminal record"

private def pick (lane : Option routed_step.Lane) (commitment : accumulator.Commitment) : Option routed_step.Lane :=
  match lane, commitment with
  | some .Input, .Input => lane
  | some .Output, .Output => lane
  | _, _ => none

private theorem pick_model (lane : Option routed_step.Lane) (commitment : accumulator.Commitment) :
    (pick lane commitment).map modelLane =
      (lane.map modelLane).filter (fun chosen => decide (ioLane (modelCommitment commitment) = some chosen)) := by
  cases lane with
  | none => cases commitment <;> rfl
  | some chosen => cases chosen <;> cases commitment <;> rfl

private theorem pick_refines (lane : Option routed_step.Lane) (commitment : accumulator.Commitment) :
    routed_step.route_table lane commitment = ok (pick lane commitment) := by
  cases lane with
  | none => cases commitment <;> simp [routed_step.route_table, routed_step.lane_of, pick]
  | some chosen =>
    cases chosen <;> cases commitment <;> simp [routed_step.route_table, routed_step.lane_of, routed_step.same_lane, pick]

private def modelTableStep (P : BlockParams) (selected : Option Lane) (table : ZK60.Exec.Block.Priv)
    (point : List Fp2) (cd cm value : Fp2) (claims : Claims4) (records : List (Lane × TermClaim)) :
    Except String (Claims4 × List (Lane × TermClaim)) :=
  match selected.filter (fun chosen => decide (ioLane table.cm = some chosen)) with
  | none => .ok (claims.push table.cm (buildClaim P table point cd cm value), records)
  | some chosen =>
    match recordOf table point cd cm value with
    | none => .error "joint boundary: terminal record"
    | some record => .ok (claims, records ++ [(chosen, record)])

private theorem walk_peel (P : BlockParams) (lane : Option Lane) (rho es terms : List Fp2)
    (table : ZK60.Exec.Block.Priv) (rest : List ZK60.Exec.Block.Priv) (pos : Nat)
    (claims : Claims4) (records : List (Lane × TermClaim)) :
    claimsPrivate P lane rho es terms (table :: rest) pos claims records =
      (do
        let (next, emitted) ← modelTableStep P lane table (claimPoint table rho) (oneMinusProd es)
          (maskCoef es table.extRound) (terms.getD pos Fp2.zero) claims records
        claimsPrivate P lane rho es terms rest (pos + 1) next emitted) := by
  cases lane with
  | none => rfl
  | some chosen =>
    by_cases hit : ioLane table.cm = some chosen
    · simp only [claimsPrivate, modelTableStep, Option.filter, hit, decide_true, ↓reduceIte]
      cases recordOf table (claimPoint table rho) (oneMinusProd es) (maskCoef es table.extRound)
          (terms.getD pos Fp2.zero) <;> rfl
    · simp only [claimsPrivate, modelTableStep, Option.filter, hit, decide_false, ↓reduceIte]
      rfl

private theorem advanceClaims_refines (P : BlockParams) (schedule : accumulator.Schedule)
    (lane : Option routed_step.Lane) (table : accumulator.PrivateTable)
    (point : alloc.vec.Vec field.Fp2) (cd cm value : field.Fp2)
    (claims : accumulator.Claims) (records : Records) (left : Nat)
    (size : point.deref.length = table.log_size.val)
    (widthEq : (nativeRowLog schedule table.commitment).val = rowLog P (modelPrivate table).cm)
    (bounds : SlotVerify.Accumulate.PartBounds table (nativeRowLog schedule table.commitment))
    (claimsRoom : ClaimCapacity claims (left + 1)) (recordRoom : records.length + (left + 1) ≤ Usize.max) :
    ∃ out : State,
      routed_step.emit_claim claims records schedule (pick lane table.commitment) table point cd cm value =
        ok (out.2.2, out.1, out.2.1) ∧
      modelState out = modelTableStep P (lane.map modelLane) (modelPrivate table) (point.val.map toWord)
        (toWord cd) (toWord cm) (toWord value) (modelClaims claims) (modelRecords records) ∧
      ClaimCapacity out.1 left ∧ out.2.1.length + left ≤ Usize.max := by
  have capacity : ClaimCapacity claims left := by
    obtain ⟨a, h, input, output⟩ := claimsRoom
    exact ⟨by omega, by omega, by omega, by omega⟩
  have picked := pick_model lane table.commitment
  change (pick lane table.commitment).map modelLane =
    (lane.map modelLane).filter (fun chosen => decide (ioLane (modelPrivate table).cm = some chosen)) at picked
  unfold modelTableStep
  rw [← picked]
  cases route : pick lane table.commitment with
  | none =>
    let width := nativeRowLog schedule table.commitment
    obtain ⟨claim, built, claimValue⟩ := build_claim_refines P table width point.deref cd cm value bounds widthEq size
    obtain ⟨updated, pushed, room, projected⟩ := push_claim_refines claims table.commitment claim left claimsRoom
    refine ⟨(updated, records, true), ?_, ?_, room, by simpa using show records.length + left ≤ Usize.max by omega⟩
    · cases table with
      | mk commitment slices log coordinates row ext =>
        cases commitment <;>
          simp [routed_step.emit_claim, width, nativeRowLog] at built pushed ⊢ <;>
          simp [built, pushed]
    · have points : values point.deref = point.val.map toWord := by simp only [values, alloc.vec.Vec.deref, Slice.from_val]
      rw [points] at claimValue
      simp only [modelState, Option.map_none, ↓reduceIte, projected, claimValue, modelPrivate]
  | some chosen =>
    obtain ⟨item, built, projected⟩ := record_refines table point cd cm value
    cases item with
    | none =>
      refine ⟨(claims, records, false), by simp only [routed_step.emit_claim, built, bind_ok], ?_, capacity, ?_⟩
      · have refused := projected.symm
        simp only [Option.map_none] at refused
        simp only [Option.map_some, refused, modelState, Bool.false_eq_true, ↓reduceIte]
      · change records.length + left ≤ Usize.max
        omega
    | some record =>
      obtain ⟨next, appended, lis⟩ := push records (chosen, record) (by omega)
      refine ⟨(claims, next, true), by simp only [routed_step.emit_claim, built, appended, bind_ok], ?_, capacity, ?_⟩
      · have taken := projected.symm
        simp only [Option.map_some] at taken
        simp only [Option.map_some, taken, modelState, ↓reduceIte, modelRecords, lis, List.map_append, List.map_singleton]
      · change next.length + left ≤ Usize.max
        simp only [alloc.vec.Vec.length, lis, List.length_append, List.length_singleton]
        change records.length + 1 + left ≤ Usize.max
        omega

private theorem walk_stopped (schedule : accumulator.Schedule) (lane : Option routed_step.Lane)
    (tables : Slice accumulator.PrivateTable) (rho es terms : Slice field.Fp2) (cd : field.Fp2)
    (claims : accumulator.Claims) (records : Records) (i : Usize) :
    routed_step.routed_claims_loop0 claims schedule lane tables rho es terms cd records false i =
      ok (claims, records, false) := by
  unfold routed_step.routed_claims_loop0
  rw [loop]
  by_cases active : i < tables.len <;> simp only [routed_step.routed_claims_loop0.body,
    active, Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem walk (P : BlockParams) (schedule : accumulator.Schedule)
    (lane : Option routed_step.Lane) (tables : Slice accumulator.PrivateTable) (rho es terms : Slice field.Fp2)
    (cd : field.Fp2) (cdValue : toWord cd = oneMinusProd (values es))
    (fits : ClaimTablesFit P schedule tables rho es terms) :
    ∀ (left : Nat) (i : Usize) (claims : accumulator.Claims) (records : Records),
      i.val + left = tables.length → ClaimCapacity claims left → records.length + left ≤ Usize.max →
      ∃ out : State, routed_step.routed_claims_loop0 claims schedule lane tables rho es terms cd records true i =
        ok out ∧ modelState out = claimsPrivate P (lane.map modelLane) (values rho) (values es) (values terms)
          ((tables.val.drop i.val).map modelPrivate) i.val (modelClaims claims) (modelRecords records) := by
  intro left
  induction left with
  | zero =>
    intro i claims records count _ _
    have stop : ¬ i < tables.len := by change ¬ i.val < tables.length; omega
    have empty : tables.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using count.ge)
    refine ⟨(claims, records, true), ?_, by simp [empty, modelState, claimsPrivate]⟩
    unfold routed_step.routed_claims_loop0
    rw [loop]
    simp only [routed_step.routed_claims_loop0.body, stop, ↓reduceIte, bind_ok]
  | succ left ih =>
    intro i claims records count available space
    have active : i.val < tables.length := by omega
    have termIndex : i.val < terms.length := by rw [fits.termCount]; exact active
    let table := tables.val[i.val]
    have member : table ∈ tables.val := List.getElem_mem active
    have extIndex := fits.extension table member
    obtain ⟨j, addJ, jVal⟩ := next_index table.extension_round es.length extIndex es.length_ineq
    have maskLoop := coefficient_loop es j es.val[table.extension_round.val] (by omega)
    let cm := fromWord (maskCoef (values es) table.extension_round.val)
    have maskExact : routed_step.routed_claims_loop0_loop0 es es.val[table.extension_round.val] j = ok cm := by
      change accumulator.append_claims_loop0_loop0 es es.val[table.extension_round.val] j = ok cm
      simpa only [cm, maskCoef, jVal, modelLookup es table.extension_round extIndex] using maskLoop
    have cmValue : toWord cm = maskCoef (values es) (modelPrivate table).extRound := by
      simp only [cm, toWord_fromWord, modelPrivate]
    obtain ⟨point, pointBuilt, pointValue⟩ := claim_point_refines table rho (fits.point table member).2
    have size : point.deref.length = table.log_size.val := by
      have h := congrArg List.length pointValue
      simp only [List.length_map, claimPoint, modelPrivate] at h
      simpa only [alloc.vec.Vec.deref, Slice.from_val, Slice.length, alloc.vec.Vec.length] using
        h.trans (fits.point table member).1
    have width : (nativeRowLog schedule table.commitment).val = rowLog P (modelPrivate table).cm := by
      cases h : table.commitment <;>
        simp [nativeRowLog, rowLog, modelPrivate, modelCommitment, h, fits.logColumns, fits.endpointLog]
    obtain ⟨nextState, emitted, emitModel, nextClaims, nextRecords⟩ :=
      advanceClaims_refines P schedule lane table point cd cm terms.val[i.val] claims records left size width
        (fits.part table member) available space
    obtain ⟨next, increment, nextValue⟩ := next_index i tables.length active tables.length_ineq
    have one :
        routed_step.routed_claims_loop0.body schedule lane tables rho es terms cd claims records true i =
          ok (cont (nextState.1, nextState.2.1, nextState.2.2, next)) := by
      have more : i < tables.len := active
      simp only [routed_step.routed_claims_loop0.body, more, ↓reduceIte, slice_read tables i active, bind_ok]
      change (do
        let seed ← Slice.index_usize es table.extension_round
        let j' ← table.extension_round + 1#usize
        let cm' ← routed_step.routed_claims_loop0_loop0 es seed j'
        let point' ← accumulator.claim_point table rho
        let route ← routed_step.route_table lane table.commitment
        let term ← Slice.index_usize terms i
        let (valid, nextClaims, nextRecords) ← routed_step.emit_claim claims records schedule route table point' cd cm' term
        let next ← i + 1#usize
        ok (cont (nextClaims, nextRecords, valid, next))) = _
      simp only [slice_read es table.extension_round extIndex, addJ, maskExact, pointBuilt, pick_refines,
        slice_read terms i termIndex, emitted, increment, bind_tc_ok]
    have go :
        routed_step.routed_claims_loop0 claims schedule lane tables rho es terms cd records true i =
          routed_step.routed_claims_loop0 nextState.1 schedule lane tables rho es terms cd nextState.2.1 nextState.2.2 next := by
      conv_lhs => unfold routed_step.routed_claims_loop0
      rw [loop]
      simp only [one, bind_ok]
      rfl
    have peel :
        (tables.val.drop i.val).map modelPrivate = modelPrivate table :: (tables.val.drop next.val).map modelPrivate := by
      rw [nextValue, List.drop_eq_getElem_cons active, List.map_cons]
    have pureStep :
        claimsPrivate P (lane.map modelLane) (values rho) (values es) (values terms)
          ((tables.val.drop i.val).map modelPrivate) i.val (modelClaims claims) (modelRecords records) =
          (do
            let (c, rs) ← modelState nextState
            claimsPrivate P (lane.map modelLane) (values rho) (values es) (values terms)
              ((tables.val.drop next.val).map modelPrivate) next.val c rs) := by
      rw [peel, walk_peel, nextValue, emitModel, pointValue, cdValue, cmValue, modelLookup terms i termIndex]
    cases success : nextState.2.2 with
    | false =>
      refine ⟨nextState, ?_, ?_⟩
      · rw [go, success, walk_stopped]
        have stateExpr : (nextState.1, nextState.2.1, false) = nextState := by
          cases nextState with
          | mk c result => cases result; simp_all
        rw [stateExpr]
      · rw [pureStep]
        simp [modelState, success, Bind.bind, Except.bind]
    | true =>
      obtain ⟨out, run, projected⟩ := ih next nextState.1 nextState.2.1 (by omega) nextClaims nextRecords
      refine ⟨out, by rw [go, success]; exact run, ?_⟩
      simpa only [pureStep, modelState, success, ↓reduceIte, Bind.bind, Except.bind] using projected

def finishState (out : State) :
    core.result.Result Records routed_step.RoutedRefusal × accumulator.Claims :=
  if out.2.2 then (.Ok out.2.1, out.1) else (.Err .TerminalRecord, out.1)

theorem routed_claims_refine (P : BlockParams) (schedule : accumulator.Schedule) (lane : Option routed_step.Lane)
    (claims : accumulator.Claims) (tables : Slice accumulator.PrivateTable) (rho es terms : Slice field.Fp2)
    (tabs : List Tab) (tableExact : tables.val.map modelPrivate = privateTables tabs)
    (fits : ClaimTablesFit P schedule tables rho es terms) (room : ClaimCapacity claims tables.length) :
    ∃ out : State, routed_step.routed_claims claims schedule lane tables rho es terms = ok (finishState out) ∧
      modelState out = jSlotClaims P (lane.map modelLane) (values rho) (values es) (values terms)
        tabs 0 (modelClaims claims) [] := by
  let cd := fromWord (oneMinusProd (values es))
  have cdRun : selector es 0#usize = ok cd := by
    simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, cd, oneMinusProd, selW]
      using SlotVerify.selector_refines es 0#usize (by simp)
  have cdEq : toWord cd = oneMinusProd (values es) := toWord_fromWord _
  have unused : (alloc.vec.Vec.new (routed_step.Lane × routed_step.TermClaim)).length + tables.length ≤ Usize.max := by
    change 0 + tables.length ≤ Usize.max
    simpa only [Nat.zero_add] using tables.length_ineq
  obtain ⟨out, walked, eq⟩ := walk P schedule lane tables rho es terms cd cdEq fits tables.length 0#usize claims
    (alloc.vec.Vec.new _) (by simp) room unused
  refine ⟨out, ?_, ?_⟩
  · simp only [routed_step.routed_claims, cdRun, bind_ok, walked, finishState]
    cases out with
    | mk c pair => obtain ⟨rs, valid⟩ := pair; cases valid <;> rfl
  · rw [claimsOnPrivate]
    have empty : modelRecords (alloc.vec.Vec.new _) = [] := rfl
    simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, tableExact, empty] using eq

end SlotVerify.Routed

#print axioms SlotVerify.Routed.advanceClaims_refines
#print axioms SlotVerify.Routed.routed_claims_refine
