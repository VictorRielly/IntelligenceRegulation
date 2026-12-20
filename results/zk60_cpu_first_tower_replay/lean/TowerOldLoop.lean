import TowerOldPair

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace TowerColumn

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig MTag Fp2)
open ZK60.B6b.TowerExec (FirstGeo Role OldCol)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 oldColsR)
open CpuMerkleAuthenticate (RustDigest)
open SlotIrEval (next_index slice_read spec_success toWord)
open alloc.vec (Vec)

private def generatorsView (r : core.result.Result (Vec first_column.Generator) old_columns.Refusal) :
    Option (List (Nat × Fp2 × Fp2)) :=
  match r with
  | .Ok v => some (v.val.map generatorView)
  | .Err _ => none

/-- A successful old-column read retains each authenticated generator in sampling order. -/
theorem read_old_columns_refines {Backend : Type} (impl : cpu_merkle_authenticate.MerkleHash Backend)
    (backend : Backend) (H : HIn → Dig) (agrees : CpuMerkleAuthenticate.HashAgrees impl backend H)
    (tags : Role → MTag) (G : FirstGeo) (wire : old_columns.FirstShapes)
    (shape : FirstShapesAgree tags G wire) (aRoot hRoot : RustDigest)
    (point : Slice field.Fp2) (pointLength : point.len = wire.rounds)
    (positions : Slice Usize) (opened : Slice old_columns.OldPair)
    (sameLength : positions.length = opened.length) :
    (do
      let result ← old_columns.read_old_columns impl backend wire aRoot hRoot point positions opened
      ok (generatorsView result)) =
    ok (oldColsR lrV2 H tags G (_root_.toExecDig aRoot) (_root_.toExecDig hRoot) (point.val.map toWord)
      (positions.val.map UScalar.val) (opened.val.map pairView)) := by
  let read := fun q : Nat × OldCol =>
    readPairModel H tags G (_root_.toExecDig aRoot) (_root_.toExecDig hRoot) (point.val.map toWord) q.1 q.2
  let remainingPairs := fun i : Nat =>
    List.zip ((positions.val.drop i).map UScalar.val) ((opened.val.drop i).map pairView)
  have run (rem : Nat) : ∀ (i : Usize) (out : Vec first_column.Generator),
      i.val + rem = positions.length → out.length = i.val →
      ∃ result, old_columns.read_old_columns_loop impl backend wire aRoot hRoot point positions opened out i =
        ok result ∧ generatorsView result =
          ((remainingPairs i.val).mapM read).map (out.val.map generatorView ++ ·) := by
    induction rem with
    | zero =>
      intro i out count _
      have stop : ¬ i < positions.len := by change ¬ i.val < positions.length; omega
      have dropped : positions.val.drop i.val = [] := List.drop_eq_nil_of_le (by change positions.length ≤ i.val; omega)
      refine ⟨.Ok out, ?_, ?_⟩
      swap
      · have noPairs : remainingPairs i.val = [] := by
          change List.zip ((positions.val.drop i.val).map UScalar.val) _ = []
          rw [dropped]
          rfl
        simp [noPairs, generatorsView]
      unfold old_columns.read_old_columns_loop
      rw [loop]
      simp [old_columns.read_old_columns_loop.body, stop]
    | succ rem ih =>
      intro i out count outCount
      have active : i.val < positions.length := by omega
      have live : i < positions.len := active
      have havePair : i.val < opened.length := by omega
      let position := positions.val[i.val]
      let pair := opened.val[i.val]
      have getPos : Slice.index_usize positions i = ok position := slice_read positions i active
      have getPair : Slice.index_usize opened i = ok pair := slice_read opened i havePair
      have head : remainingPairs i.val = (position.val, pairView pair) :: remainingPairs (i.val + 1) := by
        unfold remainingPairs
        rw [List.drop_eq_getElem_cons active, List.drop_eq_getElem_cons havePair]
        rfl
      have readOne := read_pair_refines impl backend H agrees tags G wire shape aRoot hRoot
        point pointLength position pair
      cases executed : old_columns.read_pair impl backend wire aRoot hRoot point position pair using Result.cases with
      | vis e k => simp [executed] at readOne
      | div => simp [executed] at readOne
      | ret outcome =>
        have view : pairResult outcome = read (position.val, pairView pair) := by
          apply Result.ok_injective
          calc
            ok (pairResult outcome) = (do let r ← ok outcome; ok (pairResult r)) := (bind_tc_ok outcome (fun r => ok (pairResult r))).symm
            _ = _ := by simpa only [executed] using readOne
        cases outcome with
        | Err reason =>
          have rejected : read (position.val, pairView pair) = none := view.symm
          refine ⟨.Err reason, ?_, by simp [head, rejected, generatorsView, List.mapM_cons]⟩
          unfold old_columns.read_old_columns_loop
          rw [loop]
          simp [old_columns.read_old_columns_loop.body, live, getPos, getPair, executed,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok g =>
          have available : out.length < Usize.max := by
            have bound : positions.length ≤ Usize.max := positions.length_ineq
            omega
          obtain ⟨extended, pushed, contents⟩ := spec_success (Vec.push_spec out g available)
          obtain ⟨j, inc, jView⟩ := next_index i positions.length active positions.length_ineq
          have newSize : extended.length = j.val := by simp [Vec.length, contents, outCount, jView]
          obtain ⟨result, finish, after⟩ := ih j extended (by omega) newSize
          have readG : read (position.val, pairView pair) = some (generatorView g) := view.symm
          refine ⟨result, ?_, ?_⟩
          · have step : old_columns.read_old_columns_loop.body impl backend wire aRoot hRoot point positions opened out i =
                ok (cont (extended, j)) := by
              simp [old_columns.read_old_columns_loop.body, live, getPos, getPair, executed,
                core.result.Result.Insts.CoreOpsTry.branch, pushed, inc]
            unfold old_columns.read_old_columns_loop
            rw [loop]
            simp only [step, bind_ok]
            exact finish
          · rw [after, jView, head, List.mapM_cons, readG, contents, List.map_append, List.map_singleton]
            cases (remainingPairs (i.val + 1)).mapM read <;> simp [List.append_assoc]
  let empty := Vec.with_capacity first_column.Generator positions.len
  obtain ⟨result, ran, view⟩ := run positions.length 0#usize empty (by simp) rfl
  have length : positions.len = opened.len := UScalar.eq_of_val_eq sameLength
  simp only [old_columns.read_old_columns, length, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  change (do
    let r ← old_columns.read_old_columns_loop impl backend wire aRoot hRoot point positions opened empty 0#usize
    ok (generatorsView r)) = _
  simp only [ran, bind_tc_ok, view, remainingPairs, show (0#usize).val = 0 from rfl, List.drop_zero,
    show empty.val = [] from rfl, List.map_nil, List.nil_append, Option.map_id']
  rfl

#print axioms read_old_columns_refines

end TowerColumn
