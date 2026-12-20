import SlotAccModel

set_option autoImplicit false

namespace SlotVerify.Accumulate

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.Exec.Block (Acc BlockParams Claims4 Coord Priv Tab buildClaim claimPoint fp2U rowLog slotClaims)
open SlotIrEval (toWord fromWord toWord_fromWord values next_index slice_read indexed_loop mul_run)

def CoordinateFits (rho : Slice field.Fp2) : accumulator.Coordinate → Prop
  | .Challenge i | .Complement i => i.val < rho.length
  | .Fixed _ => True

private def pointWord (rho : List Fp2) : Coord → Fp2
  | .rho i => rho.getD i Fp2.zero
  | .flip i => Fp2.one.sub (rho.getD i Fp2.zero)
  | .fixed v => v

private theorem indexed_word (rho : Slice field.Fp2) (i : Std.Usize) (hi : i.val < rho.length) :
    (values rho).getD i.val Fp2.zero = toWord rho.val[i.val] := by
  rw [List.getD_eq_getElem, List.getElem_map]
  simpa [values] using hi

theorem claim_point_refines (table : accumulator.PrivateTable) (rho : Slice field.Fp2)
    (fits : ∀ c ∈ table.point.val, CoordinateFits rho c) :
    ∃ out, accumulator.claim_point table rho = ok out ∧
      out.val.map toWord = claimPoint (modelPrivate table) (values rho) := by
  let coordinates := table.point.val
  let body := fun (s : Vec field.Fp2 × Std.Usize) => accumulator.claim_point_loop.body table rho s.1 s.2
  let compute := fun (prior : List Fp2) c => prior ++ [pointWord (values rho) (modelCoordinate c)]
  let invariant := fun i (out : Vec field.Fp2) expected => out.length = i ∧ out.val.map toWord = expected
  have coordinatesFit : coordinates.length ≤ Usize.max := by
    simpa only [coordinates, alloc.vec.Vec.deref, Slice.from_val] using table.point.deref.length_ineq
  have atEnd : ∀ out index, index.val = coordinates.length → body (out, index) = ok (done out) := by
    intro out index same
    have stop : ¬index < table.point.len := by
      change ¬index.val < table.point.val.length
      exact Nat.not_lt_of_ge same.ge
    simp only [body, accumulator.claim_point_loop.body, stop, ↓reduceIte]
  have advance : ∀ out index expected (hi : index.val < coordinates.length), invariant index.val out expected →
      ∃ next j, body (out, index) = ok (cont (next, j)) ∧ j.val = index.val + 1 ∧
        invariant j.val next (compute expected coordinates[index.val]) := by
    intro out index expected hi inv
    let c := coordinates[index.val]
    let word := fromWord (pointWord (values rho) (modelCoordinate c))
    have wordRun : (match c with
      | .Challenge i => Slice.index_usize rho i
      | .Complement i => do
        let f ← Slice.index_usize rho i
        field.Fp2.sub field.Fp2.ONE f
      | .Fixed v => ok v) = ok word := by
      have h := fits c (List.getElem_mem hi)
      cases hc : c with
      | Challenge i =>
        have bound : i.val < rho.length := by rw [hc] at h; exact h
        simp only [hc, word, modelCoordinate, pointWord, indexed_word rho i bound, slice_read rho i bound, from_to]
      | Complement i =>
        have bound : i.val < rho.length := by rw [hc] at h; exact h
        simp only [hc, word, modelCoordinate, pointWord, indexed_word rho i bound, slice_read rho i bound,
          bind_ok, sub_run, word_one]
      | Fixed v => simp only [hc, word, modelCoordinate, pointWord, from_to]
    obtain ⟨next, pushed, nextContent⟩ := push out word (by
      have hidx := inv.1
      omega)
    obtain ⟨j, increment, jval⟩ := next_index index coordinates.length hi coordinatesFit
    refine ⟨next, j, ?_, jval, ?_⟩
    · have hi' : index < table.point.len := hi
      simp only [body, accumulator.claim_point_loop.body, hi', ↓reduceIte, vec_read table.point index hi, bind_ok]
      let finish := fun (value : field.Fp2) => do
        let result ← alloc.vec.Vec.push out value
        let cursor ← index + 1#usize
        ok (cont (result, cursor) : ControlFlow (Vec field.Fp2 × Std.Usize) (Vec field.Fp2))
      calc
        _ = Aeneas.Std.bind (ok word) finish := congrArg (fun run => Aeneas.Std.bind run finish) wordRun
        _ = ok (cont (next, j)) := by
          simp only [finish, bind_ok, bind_tc_ok, pushed, increment]
    · constructor
      · simp only [alloc.vec.Vec.length, nextContent, List.length_append, List.length_singleton, jval]
        exact congrArg (· + 1) inv.1
      · simp only [nextContent, compute, List.map_append, List.map_singleton, inv.2, word, toWord_fromWord]
        rfl
  obtain ⟨out, runs, _, content⟩ := indexed_loop coordinates compute body invariant atEnd advance
    coordinates.length (alloc.vec.Vec.new field.Fp2) 0#usize [] (by simp) (by exact ⟨rfl, rfl⟩)
  refine ⟨out, runs, ?_⟩
  have fold (xs : List accumulator.Coordinate) (prior : List Fp2) :
      xs.foldl compute prior = prior ++ xs.map (fun c => pointWord (values rho) (modelCoordinate c)) := by
    induction xs generalizing prior with
    | nil => simp
    | cons c cs ih => simp [compute, ih, List.append_assoc]
  rw [content]
  change coordinates.foldl compute [] = _
  rw [fold]
  simp only [List.nil_append, claimPoint, modelPrivate, List.map_map]
  rfl

def pushMany (rho es terms : List Fp2) (P : BlockParams) :
    List Priv → Nat → Claims4 → Claims4
  | [], _, claims => claims
  | p :: ps, i, claims =>
    let claim := buildClaim P p (claimPoint p rho) (ZK60.Exec.Block.oneMinusProd es)
      (ZK60.Exec.Block.maskCoef es p.extRound) (terms.getD i Fp2.zero)
    pushMany rho es terms P ps (i + 1) (claims.push p.cm claim)

theorem slotClaims_private_subsequence (rho es terms : List Fp2) (P : BlockParams)
    (tables : List Tab) (i : Nat) (claims : Claims4) :
    slotClaims P rho es terms tables i claims = pushMany rho es terms P (privateTables tables) i claims := by
  induction tables generalizing i claims with
  | nil => rfl
  | cons table rest ih =>
    cases table <;> simp [slotClaims, privateTables, pushMany, ih]

end SlotVerify.Accumulate
