import TowerLaterReadColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

namespace TowerLater

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (HIn Dig MTag Fp2)
open ZK60.B6b.TowerExec (Trans Role Opened)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterColsR)
open CpuMerkleAuthenticate (RustDigest)
open SlotIrEval (next_index slice_read spec_success toWord)
open alloc.vec (Vec)

private def generatorsView (r : core.result.Result (Vec first_column.Generator) later_rung.Refusal) :
    Option (List (Nat × Fp2 × Fp2)) :=
  match r with
  | .Ok v => some (v.val.map TowerColumn.generatorView)
  | .Err _ => none

/-- A successful later-column read retains each authenticated generator in sampling order. -/
theorem read_columns_refines {Backend : Type} (impl : cpu_merkle_authenticate.MerkleHash Backend)
    (backend : Backend) (H : HIn → Dig) (agrees : CpuMerkleAuthenticate.HashAgrees impl backend H)
    (tags : Role → MTag) (T : Trans) (wire : later_rung.Transition)
    (shape : TowerColumn.ShapeAgrees tags T.src wire.auth)
    (rows : wire.source.rows = wire.auth.rows) (role : T.src.role = .w2 ∨ T.src.role = .w3)
    (root : RustDigest) (point : Slice field.Fp2) (bits : point.length ≤ Usize.numBits)
    (capacity : 32 + 8 * ((wire.auth.rows.val + 1) * 2) ≤ Usize.max)
    (positions : Slice Usize) (opened : Slice later_rung.Opened)
    (sameLength : positions.length = opened.length) :
    (do
      let result ← later_rung.read_columns impl backend wire root point positions opened
      ok (generatorsView result)) =
    ok (laterColsR lrV2 H tags T (toExecDig root) (point.val.map toWord)
      (positions.val.map UScalar.val) (opened.val.map openedView)) := by
  let read := fun q : Nat × Opened =>
    laterColumnModel H tags T.src (toExecDig root) (point.val.map toWord) q.1 q.2
  let remainingPairs := fun i : Nat =>
    List.zip ((positions.val.drop i).map UScalar.val) ((opened.val.drop i).map openedView)
  have run (rem : Nat) : ∀ (i : Usize) (out : Vec first_column.Generator),
      i.val + rem = positions.length → out.length = i.val →
      ∃ result, later_rung.read_columns_loop impl backend wire root point positions opened out i =
        ok result ∧ generatorsView result =
          ((remainingPairs i.val).mapM read).map (out.val.map TowerColumn.generatorView ++ ·) := by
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
      unfold later_rung.read_columns_loop
      rw [loop]
      simp [later_rung.read_columns_loop.body, stop]
    | succ rem ih =>
      intro i out count outCount
      have active : i.val < positions.length := by omega
      have live : i < positions.len := active
      have havePair : i.val < opened.length := by omega
      let position := positions.val[i.val]
      let pair := opened.val[i.val]
      have getPos : Slice.index_usize positions i = ok position := slice_read positions i active
      have getPair : Slice.index_usize opened i = ok pair := slice_read opened i havePair
      have head : remainingPairs i.val = (position.val, openedView pair) :: remainingPairs (i.val + 1) := by
        unfold remainingPairs
        rw [List.drop_eq_getElem_cons active, List.drop_eq_getElem_cons havePair]
        rfl
      have readOne := read_column_refines impl backend H agrees tags T.src wire.auth shape role point bits capacity root
        position pair
      cases executed : later_rung.read_column impl backend wire.auth root wire.auth.rows point position pair using Result.cases with
      | vis e k => simp [executed] at readOne
      | div => simp [executed] at readOne
      | ret outcome =>
        have view : laterColumnResult outcome = read (position.val, openedView pair) := by
          apply Result.ok_injective
          calc
            ok (laterColumnResult outcome) = (do let r ← ok outcome; ok (laterColumnResult r)) := (bind_tc_ok outcome (fun r => ok (laterColumnResult r))).symm
            _ = _ := by simpa only [executed] using readOne
        cases outcome with
        | Err reason =>
          have rejected : read (position.val, openedView pair) = none := view.symm
          refine ⟨.Err reason, ?_, by simp [head, rejected, generatorsView, List.mapM_cons]⟩
          unfold later_rung.read_columns_loop
          rw [loop]
          simp [later_rung.read_columns_loop.body, live, getPos, getPair, rows, executed,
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
          have readG : read (position.val, openedView pair) = some (TowerColumn.generatorView g) := view.symm
          refine ⟨result, ?_, ?_⟩
          · have step : later_rung.read_columns_loop.body impl backend wire root point positions opened out i =
                ok (cont (extended, j)) := by
              simp [later_rung.read_columns_loop.body, live, getPos, getPair, rows, executed,
                core.result.Result.Insts.CoreOpsTry.branch, pushed, inc]
            unfold later_rung.read_columns_loop
            rw [loop]
            simp only [step, bind_ok]
            exact finish
          · rw [after, jView, head, List.mapM_cons, readG, contents, List.map_append, List.map_singleton]
            cases (remainingPairs (i.val + 1)).mapM read <;> simp [List.append_assoc]
  let empty := Vec.with_capacity first_column.Generator positions.len
  obtain ⟨result, ran, view⟩ := run positions.length 0#usize empty (by simp) rfl
  have length : positions.len = opened.len := UScalar.eq_of_val_eq sameLength
  simp only [later_rung.read_columns, length, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  change (do
    let r ← later_rung.read_columns_loop impl backend wire root point positions opened empty 0#usize
    ok (generatorsView r)) = _
  simp only [ran, bind_tc_ok, view, remainingPairs, show (0#usize).val = 0 from rfl, List.drop_zero,
    show empty.val = [] from rfl, List.map_nil, List.nil_append, Option.map_id']
  rfl

#print axioms read_columns_refines

end TowerLater
