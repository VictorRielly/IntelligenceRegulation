import SlotAccParts

set_option autoImplicit false

namespace SlotVerify.Accumulate

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (BlockParams Claims4 Tab maskCoef oneMinusProd rowLog slotClaims)
open SlotIrEval (fromWord toWord toWord_fromWord values next_index slice_read indexed_loop mul_run)

def nativeRowLog (schedule : accumulator.Schedule) : accumulator.Commitment → Std.Usize
  | .A | .H => schedule.log_columns
  | .Input | .Output => schedule.endpoint_log

def ClaimCapacity (claims : accumulator.Claims) (count : Nat) : Prop :=
  claims.a.length + count ≤ Usize.max ∧ claims.h.length + count ≤ Usize.max ∧
  claims.input.length + count ≤ Usize.max ∧ claims.output.length + count ≤ Usize.max

theorem push_claim_refines (claims : accumulator.Claims) (cm : accumulator.Commitment)
    (claim : accumulator.Claim) (following : Nat) (room : ClaimCapacity claims (following + 1)) :
    ∃ out, accumulator.push_claim claims cm claim = ok out ∧ ClaimCapacity out following ∧
      modelClaims out = (modelClaims claims).push (modelCommitment cm) (modelClaim claim) := by
  obtain ⟨a, h, input, output⟩ := room
  cases cm with
  | A =>
    obtain ⟨next, run, hs⟩ := push claims.a claim (by omega)
    refine ⟨{ claims with a := next }, by simp [accumulator.push_claim, run], ?_, ?_⟩
    · have hn : next.length = claims.a.length + 1 := by simp [alloc.vec.Vec.length, hs]
      change next.length + following ≤ Usize.max ∧ claims.h.length + following ≤ Usize.max ∧
        claims.input.length + following ≤ Usize.max ∧ claims.output.length + following ≤ Usize.max
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [modelClaims, modelCommitment, Claims4.push, hs]
  | H =>
    obtain ⟨next, run, hs⟩ := push claims.h claim (by omega)
    refine ⟨{ claims with h := next }, by simp [accumulator.push_claim, run], ?_, ?_⟩
    · have hn : next.length = claims.h.length + 1 := by simp [alloc.vec.Vec.length, hs]
      change claims.a.length + following ≤ Usize.max ∧ next.length + following ≤ Usize.max ∧
        claims.input.length + following ≤ Usize.max ∧ claims.output.length + following ≤ Usize.max
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [modelClaims, modelCommitment, Claims4.push, hs]
  | Input =>
    obtain ⟨next, run, hs⟩ := push claims.input claim (by omega)
    refine ⟨{ claims with input := next }, by simp [accumulator.push_claim, run], ?_, ?_⟩
    · have hn : next.length = claims.input.length + 1 := by simp [alloc.vec.Vec.length, hs]
      change claims.a.length + following ≤ Usize.max ∧ claims.h.length + following ≤ Usize.max ∧
        next.length + following ≤ Usize.max ∧ claims.output.length + following ≤ Usize.max
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [modelClaims, modelCommitment, Claims4.push, hs]
  | Output =>
    obtain ⟨next, run, hs⟩ := push claims.output claim (by omega)
    refine ⟨{ claims with output := next }, by simp [accumulator.push_claim, run], ?_, ?_⟩
    · have hn : next.length = claims.output.length + 1 := by simp [alloc.vec.Vec.length, hs]
      change claims.a.length + following ≤ Usize.max ∧ claims.h.length + following ≤ Usize.max ∧
        claims.input.length + following ≤ Usize.max ∧ next.length + following ≤ Usize.max
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [modelClaims, modelCommitment, Claims4.push, hs]

private theorem modelLookup (xs : Slice field.Fp2) (i : Std.Usize) (hi : i.val < xs.length) :
    (values xs).getD i.val Fp2.zero = toWord xs.val[i.val] := by
  rw [List.getD_eq_getElem, List.getElem_map]
  simpa [values] using hi

private theorem coefficient_loop (es : Slice field.Fp2) (start : Std.Usize) (initial : field.Fp2)
    (fits : start.val ≤ es.length) :
    accumulator.append_claims_loop0_loop0 es initial start =
      ok (fromWord ((values es).drop start.val |>.foldl (fun a e => a.mul (Fp2.one.sub e)) (toWord initial))) := by
  let body := fun (s : field.Fp2 × Std.Usize) => accumulator.append_claims_loop0_loop0.body es s.1 s.2
  let step := fun acc x => Fp2.mul acc (Fp2.one.sub (toWord x))
  let inv := fun (_ : Nat) raw model => raw = fromWord model
  have finish : ∀ raw i, i.val = es.val.length → body (raw, i) = ok (done raw) := by
    intro raw i endAt
    have stop : ¬i < es.len := Nat.not_lt_of_ge endAt.ge
    simp only [body, accumulator.append_claims_loop0_loop0.body, stop, ↓reduceIte]
  have advance : ∀ raw i model (hi : i.val < es.val.length), inv i.val raw model →
      ∃ next j, body (raw, i) = ok (cont (next, j)) ∧ j.val = i.val + 1 ∧ inv j.val next (step model es.val[i.val]) := by
    intro raw i model hi h
    obtain ⟨j, addRun, index⟩ := next_index i es.length hi es.length_ineq
    let value := fromWord (step model es.val[i.val])
    have active : i < es.len := hi
    refine ⟨value, j, ?_, index, rfl⟩
    simp only [body, accumulator.append_claims_loop0_loop0.body, active, ↓reduceIte, slice_read es i hi,
      bind_ok, sub_run, word_one, mul_run, toWord_fromWord, addRun]
    rw [h, toWord_fromWord]
  obtain ⟨result, run, eq⟩ := indexed_loop es.val step body inv finish advance (es.length - start.val)
    initial start (toWord initial) (by change start.val + (es.length - start.val) = es.length; omega) (from_to initial).symm
  rw [eq] at run
  simpa only [values, ← List.map_drop, List.foldl_map, step, body, accumulator.append_claims_loop0_loop0] using run

structure ClaimTablesFit (P : BlockParams) (schedule : accumulator.Schedule) (tables : Slice accumulator.PrivateTable)
    (rho es terms : Slice field.Fp2) : Prop where
  termCount : terms.length = tables.length
  logColumns : schedule.log_columns.val = P.logCols
  endpointLog : schedule.endpoint_log.val = P.endpointLogN
  point : ∀ t ∈ tables.val, t.point.length = t.log_size.val ∧ ∀ c ∈ t.point.val, CoordinateFits rho c
  extension : ∀ t ∈ tables.val, t.extension_round.val < es.length
  part : ∀ t ∈ tables.val, PartBounds t (nativeRowLog schedule t.commitment)

theorem append_claims_refines (P : BlockParams) (claims : accumulator.Claims) (schedule : accumulator.Schedule)
    (tables : Slice accumulator.PrivateTable) (rho es terms : Slice field.Fp2) (dfTabs : List Tab)
    (tableExact : tables.val.map modelPrivate = privateTables dfTabs)
    (fits : ClaimTablesFit P schedule tables rho es terms) (room : ClaimCapacity claims tables.length) :
    ∃ out, accumulator.append_claims claims schedule tables rho es terms = ok out ∧
      modelClaims out = slotClaims P (values rho) (values es) (values terms) dfTabs 0 (modelClaims claims) := by
  let cd := fromWord (oneMinusProd (values es))
  have cdRun : selector es 0#usize = ok cd := by
    simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, cd, oneMinusProd, ZK60.Exec.Slot.selW]
      using selector_refines es 0#usize (by simp)
  have loopRun : ∀ (left : Nat) (start : Std.Usize) (acc : accumulator.Claims),
      start.val + left = tables.length → ClaimCapacity acc left →
      ∃ out, accumulator.append_claims_loop0 acc schedule tables rho es terms cd start = ok out ∧
        modelClaims out = pushMany (values rho) (values es) (values terms) P
          ((tables.val.drop start.val).map modelPrivate) start.val (modelClaims acc) := by
    intro left
    induction left with
    | zero =>
      intro start acc index _
      have stop : ¬start < tables.len := by change ¬start.val < tables.length; omega
      have empty : tables.val.drop start.val = [] := List.drop_eq_nil_of_le (by simpa using index.ge)
      refine ⟨acc, ?_, by simp [empty, pushMany]⟩
      unfold accumulator.append_claims_loop0
      rw [loop]
      simp only [accumulator.append_claims_loop0.body, stop, ↓reduceIte, bind_ok]
    | succ left ih =>
      intro start acc index cap
      have nextTable : start.val < tables.length := by omega
      let table := tables.val[start.val]
      have mem : table ∈ tables.val := List.getElem_mem nextTable
      have nextTerm : start.val < terms.length := by rw [fits.termCount]; exact nextTable
      have nextMask := fits.extension table mem
      obtain ⟨j, jRun, jValue⟩ := next_index table.extension_round es.length nextMask es.length_ineq
      have cmRun := coefficient_loop es j es.val[table.extension_round.val] (by omega)
      let cm := fromWord (maskCoef (values es) table.extension_round.val)
      have cmExact : accumulator.append_claims_loop0_loop0 es es.val[table.extension_round.val] j = ok cm := by
        simpa only [cm, maskCoef, jValue, modelLookup es table.extension_round nextMask] using cmRun
      let logWidth := nativeRowLog schedule table.commitment
      have logWidthExact : logWidth.val = rowLog P (modelPrivate table).cm := by
        cases h : table.commitment <;>
          simp [logWidth, nativeRowLog, rowLog, modelPrivate, modelCommitment, h, fits.logColumns, fits.endpointLog]
      have widthRun : (match table.commitment with
        | .A | .H => ok schedule.log_columns
        | .Input | .Output => ok schedule.endpoint_log) = ok logWidth := by
        cases h : table.commitment <;> simp [h, logWidth, nativeRowLog]
      obtain ⟨point, pointRun, pointValue⟩ := claim_point_refines table rho (fits.point table mem).2
      have pointLen : point.deref.length = table.log_size.val := by
        have hl := congrArg List.length pointValue
        simp only [List.length_map, ZK60.Exec.Block.claimPoint, modelPrivate] at hl
        simpa only [alloc.vec.Vec.deref, Slice.from_val, Slice.length, alloc.vec.Vec.length] using
          hl.trans (fits.point table mem).1
      obtain ⟨claim, buildRun, claimValue⟩ := build_claim_refines P table logWidth point.deref cd cm terms.val[start.val]
        (fits.part table mem) logWidthExact pointLen
      obtain ⟨acc', pushRun, capacity, accValue⟩ := push_claim_refines acc table.commitment claim left cap
      obtain ⟨next, increment, nextValue⟩ := next_index start tables.length nextTable tables.length_ineq
      obtain ⟨out, rest, eq⟩ := ih next acc' (by omega) capacity
      have advance : accumulator.append_claims_loop0.body schedule tables rho es terms cd acc start =
          ok (cont (acc', next)) := by
        have more : start < tables.len := nextTable
        simp only [accumulator.append_claims_loop0.body, more, ↓reduceIte, slice_read tables start nextTable, bind_ok]
        change (do
          let seed ← Slice.index_usize es table.extension_round
          let j' ← table.extension_round + 1#usize
          let cm' ← accumulator.append_claims_loop0_loop0 es seed j'
          let log ← (match table.commitment with
                    | .A | .H => ok schedule.log_columns
                    | .Input | .Output => ok schedule.endpoint_log)
          let pt ← accumulator.claim_point table rho
          let term ← Slice.index_usize terms start
          let claim ← accumulator.build_claim table log pt.deref cd cm' term
          let nextClaims ← accumulator.push_claim acc table.commitment claim
          let i ← start + 1#usize
          ok (cont (nextClaims, i))) = _
        simp only [slice_read es table.extension_round nextMask, jRun, cmExact, widthRun, pointRun,
          slice_read terms start nextTerm, buildRun, pushRun, increment, bind_tc_ok]
      refine ⟨out, ?_, ?_⟩
      · unfold accumulator.append_claims_loop0
        rw [loop]
        simp only [advance, bind_ok]
        exact rest
      · have peel : tables.val.drop start.val = table :: tables.val.drop (start.val + 1) :=
          List.drop_eq_getElem_cons nextTable
        rw [eq, nextValue, peel, List.map_cons, pushMany, accValue, claimValue]
        have pointExact : values point.deref = point.val.map toWord := by
          simp only [values, alloc.vec.Vec.deref, Slice.from_val]
        rw [pointExact, pointValue, modelLookup terms start nextTerm]
        simp only [cd, cm, toWord_fromWord, modelPrivate]
  obtain ⟨out, run, eq⟩ := loopRun tables.length 0#usize claims (by simp) room
  refine ⟨out, by simp only [accumulator.append_claims, cdRun, bind_ok, run], ?_⟩
  rw [slotClaims_private_subsequence]
  simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, tableExact] using eq

end SlotVerify.Accumulate
