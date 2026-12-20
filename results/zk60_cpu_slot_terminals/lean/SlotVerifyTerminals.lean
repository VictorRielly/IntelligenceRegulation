import SlotVerifyTerminalParts
import SlotVerifyMle

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2 eqPointBody evalMleExt)
open ZK60.Exec.Slot (TabV valsGo selW privCount)
open SlotIrEval (toWord fromWord toWord_fromWord values next_index slice_read mul_run)

def modelTable : Table → TabV
  | .Eq start point => .eq start.val (point.val.map toWord)
  | .Public vector => .pub (vector.val.map toWord)
  | .Private => .priv

/-- The bounds checked by the scheduled slot geometry. -/
def tableFits (main : Nat) : TabV → Prop
  | .eq start point => start + point.length ≤ main
  | .pub values => values.length = 2 ^ main
  | .priv => True

private def readTable (table : Table) (terms challenges : Slice field.Fp2)
    (main : Std.Usize) (sel : field.Fp2) (k : Std.Usize) : Result (Std.Usize × field.Fp2) :=
  match table with
  | .Eq start point => do
    let pointValue ← eq_point point.deref challenges start
    let value ← field.Fp2.mul sel pointValue
    ok (k, value)
  | .Public contents => do
    let publicValue ← eval_public contents.deref challenges main
    let value ← field.Fp2.mul sel publicValue
    ok (k, value)
  | .Private => do
    let value ← Slice.index_usize terms k
    let next ← k + 1#usize
    ok (next, value)

private theorem read_table_refines (table : Table) (terms challenges : Slice field.Fp2)
    (main : Std.Usize) (sel : field.Fp2) (k : Std.Usize) (pointLen : main.val ≤ challenges.length)
    (shape : tableFits main.val (modelTable table))
    (available : (modelTable table).isPriv = true → k.val < terms.length) :
    ∃ next w, readTable table terms challenges main sel k = ok (next, w) ∧
      next.val = k.val + (modelTable table).isPriv.toNat ∧
      ∀ tail, valsGo (toWord sel) ((values challenges).take main.val) (values terms) k.val (modelTable table :: tail) =
        (valsGo (toWord sel) ((values challenges).take main.val) (values terms) next.val tail).map (toWord w :: ·) := by
  have pointWords : ((values challenges).take main.val).length = main.val := by
    rw [List.length_take]
    simp [values, Nat.min_eq_left pointLen]
  cases table with
  | Eq start point =>
    let arg := point.deref
    have len : (values arg).length = arg.length := by simp [values]
    have argSize : arg.length = point.length := by simp [arg, alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length]
    have shape' : start.val + arg.length ≤ main.val := by
      simpa [modelTable, tableFits, argSize] using shape
    let val := eqPointBody (values arg) (((values challenges).drop start.val).take arg.length)
    refine ⟨k, fromWord ((toWord sel).mul val), ?_, by simp [modelTable, TabV.isPriv], ?_⟩
    · have run := eq_point_refines arg challenges start (by omega)
      simp only [arg] at run
      simp only [readTable, run, bind_ok, mul_run, toWord_fromWord, val, arg]
    · intro tail
      have sliceEq : (((values challenges).take main.val).drop start.val).take arg.length =
          ((values challenges).drop start.val).take arg.length := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have argWords : values arg = point.val.map toWord := by simp [arg, values, alloc.vec.Vec.deref]
      simp only [modelTable, valsGo, pointWords, ← argWords, len, shape', ↓reduceIte, sliceEq, val, toWord_fromWord]
  | Public table =>
    let arg := table.deref
    have shape' : arg.length = 2 ^ main.val := by
      simpa [modelTable, tableFits, arg, alloc.vec.Vec.deref, Slice.length] using shape
    have eval := eval_public_refines arg challenges main shape' pointLen
    let val := ZK60.Exec.mleSumExt (values arg) (ZK60.Exec.eqTableMsb ((values challenges).take main.val))
    refine ⟨k, fromWord ((toWord sel).mul val), ?_, by simp [modelTable, TabV.isPriv], ?_⟩
    · simp only [arg] at eval
      simp only [readTable, eval, bind_ok, mul_run, toWord_fromWord, val, arg]
    · intro tail
      have argWords : values arg = table.val.map toWord := by simp [arg, values, alloc.vec.Vec.deref]
      have cube : (values arg).length = 2 ^ main.val := by simpa [values] using shape'
      simp only [modelTable, valsGo, ← argWords, evalMleExt, pointWords, cube, ↓reduceIte, val, toWord_fromWord]
  | Private =>
    have bound : k.val < terms.length := available rfl
    obtain ⟨next, inc, nextVal⟩ := next_index k terms.length bound terms.length_ineq
    let word := terms.val[k.val]
    have modelWord : (values terms)[k.val]? = some (toWord word) := by
      rw [show (values terms) = terms.val.map toWord from rfl, List.getElem?_map, List.getElem?_eq_getElem bound]
      rfl
    refine ⟨next, word, ?_, ?_, ?_⟩
    · simp only [readTable, slice_read terms k bound, inc, bind_ok, word]
    · simpa [modelTable, TabV.isPriv] using nextVal
    · intro tail
      simp only [modelTable, valsGo, modelWord, nextVal]

private theorem terminal_loop_refines (tables : Slice Table) (terms challenges : Slice field.Fp2)
    (main : Std.Usize) (sel : field.Fp2) (pointLen : main.val ≤ challenges.length)
    (shape : ∀ tab ∈ tables.val, tableFits main.val (modelTable tab)) (remaining : Nat) :
    ∀ (out : WordVec) (i k : Std.Usize), i.val + remaining = tables.length → out.length = i.val →
      k.val + privCount ((tables.val.drop i.val).map modelTable) ≤ terms.length →
      ∃ result tail, terminal_values_loop tables terms challenges main sel out i k = ok result ∧
        valsGo (toWord sel) ((values challenges).take main.val) (values terms) k.val
          ((tables.val.drop i.val).map modelTable) = some tail ∧
        result.val.map toWord = out.val.map toWord ++ tail := by
  induction remaining with
  | zero =>
    intro out i k size _ _
    have last : ¬ i < tables.len := by change ¬ i.val < tables.length; omega
    have empty : tables.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    refine ⟨out, [], ?_, by simp [empty, valsGo], by simp⟩
    unfold terminal_values_loop
    rw [loop]
    simp [terminal_values_loop.body, last]
  | succ remaining ih =>
    intro out i k size outLen count
    have more : i < tables.len := by change i.val < tables.length; omega
    let table := tables.val[i.val]
    have tableMember : table ∈ tables.val := List.getElem_mem _
    have read : Slice.index_usize tables i = ok table := slice_read tables i more
    obtain ⟨next, inc, nextVal⟩ := next_index i tables.length more tables.length_ineq
    let tailTables := (tables.val.drop next.val).map modelTable
    have peel : (tables.val.drop i.val).map modelTable = modelTable table :: tailTables := by
      simp only [tailTables, nextVal, List.drop_eq_getElem_cons more, List.map_cons, table]
    have perTable : privCount (modelTable table :: tailTables) =
        (modelTable table).isPriv.toNat + privCount tailTables := by
      unfold privCount
      cases h : (modelTable table).isPriv <;> simp [h, Nat.add_comm]
    have room : (modelTable table).isPriv = true → k.val < terms.length := by
      intro h
      rw [peel, perTable, h] at count
      change k.val + (1 + privCount tailTables) ≤ terms.length at count
      omega
    obtain ⟨k', value, readValue, moved, valuesValue⟩ := read_table_refines table terms challenges main sel k
      pointLen (shape table tableMember) room
    have arrayRoom : out.val.length < Usize.max := by
      change out.length < Usize.max
      have : tables.length ≤ Usize.max := tables.length_ineq
      omega
    obtain ⟨nextOut, push, pushed⟩ := spec_success (alloc.vec.Vec.push_spec out value arrayRoom)
    have newSize : nextOut.length = next.val := by
      change nextOut.val.length = next.val
      simp [pushed, nextVal, ← outLen]
    have nextCount : k'.val + privCount ((tables.val.drop next.val).map modelTable) ≤ terms.length := by
      rw [peel, perTable] at count
      change k'.val + privCount tailTables ≤ terms.length
      omega
    obtain ⟨result, tail, run, modelRun, resultWords⟩ := ih nextOut next k' (by omega) newSize nextCount
    have advance : terminal_values_loop.body tables terms challenges main sel out i k =
        ok (cont (nextOut, next, k')) := by
      simp only [terminal_values_loop.body, more, ↓reduceIte, read, bind_ok]
      change (do
        let (k', value) ← readTable table terms challenges main sel k
        let out' ← alloc.vec.Vec.push out value
        let i' ← i + 1#usize
        ok (cont (out', i', k'))) = _
      simp only [readValue, bind_tc_ok, push, inc]
    refine ⟨result, toWord value :: tail, ?_, ?_, ?_⟩
    · unfold terminal_values_loop
      rw [loop]
      simp only [advance, bind_ok]
      exact run
    · rw [peel, valuesValue, modelRun]
      rfl
    · simp [resultWords, pushed, List.append_assoc]

theorem terminal_values_refines (tables : Slice Table) (terms challenges : Slice field.Fp2)
    (main : Std.Usize) (pointLen : main.val ≤ challenges.length)
    (shape : ∀ tab ∈ tables.val, tableFits main.val (modelTable tab))
    (count : privCount (tables.val.map modelTable) ≤ terms.length) :
    ∃ result, terminal_values tables terms challenges main = ok result ∧
      valsGo (selW ((values challenges).drop main.val)) ((values challenges).take main.val)
        (values terms) 0 (tables.val.map modelTable) = some (result.val.map toWord) := by
  let sel := fromWord (selW ((values challenges).drop main.val))
  let empty := alloc.vec.Vec.with_capacity field.Fp2 tables.len
  have count0 : (0#usize).val + privCount ((tables.val.drop (0#usize).val).map modelTable) ≤ terms.length := by simpa
  obtain ⟨result, tail, run, modelRun, resultWords⟩ := terminal_loop_refines tables terms challenges main sel pointLen shape
    tables.length empty 0#usize 0#usize (by simp) (by rfl) count0
  refine ⟨result, ?_, ?_⟩
  · unfold terminal_values
    rw [selector_refines challenges main pointLen, bind_ok]
    exact run
  · rw [resultWords]
    simpa [sel, empty, alloc.vec.Vec.with_capacity] using modelRun

end SlotVerify

#print axioms SlotVerify.terminal_values_refines
