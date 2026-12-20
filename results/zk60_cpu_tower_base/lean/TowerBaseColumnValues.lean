import TowerBaseColumnWords

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerBase

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord fromWord)
open D102.FieldBridge (toExecFp)
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (generatorAt)

def columnTail (shape : base_check.Shape) (proof : base_check.Proof)
    (lambda : field.Fp2) (wanted : Usize) (column : base_check.Opened) :
    Result (core.result.Result Unit base_check.Refusal) := do
  let data ← (do
    let lo ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) column.data.words 0#usize
    let hi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) column.data.words 1#usize
    field.Fp2.new lo hi)
  let mask ← (do
    let lo ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) column.mask.words 0#usize
    let hi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) column.mask.words 1#usize
    field.Fp2.new lo hi)
  let result ← base_arith.generator_at proof.message.deref proof.pads.deref shape.code_log wanted
  match result with
  | .Ok value =>
    let product ← field.Fp2.mul data lambda
    let combined ← field.Fp2.add product mask
    let differs ← core.cmp.PartialEq.ne.trait_default field.Fp2.Insts.CoreCmpPartialEqFp2 combined value
    if differs then ok (.Err .Terminal) else ok (.Ok ())
  | .Err reason =>
    match reason with
    | .Geometry => ok (.Err .Geometry)
    | .NonCanonical => ok (.Err .NonCanonical)

def columnValueModel (shape : base_check.Shape) (proof : base_check.Proof)
    (lambda : field.Fp2) (wanted : Usize) (column : base_check.Opened) : Option Unit := do
  let value ← generatorAt (proof.message.val.map toWord) (proof.pads.val.map toWord)
    shape.code_log.val wanted.val
  guard (((pairOf column.data.words).mul (toWord lambda)).add (pairOf column.mask.words) = value)
  pure ()

def columnResult (data mask : Fp2) (lambda : field.Fp2) :
    core.result.Result field.Fp2 base_arith.Refusal → core.result.Result Unit base_check.Refusal
  | .Ok value => if (data.mul (toWord lambda)).add mask = toWord value then .Ok () else .Err .Terminal
  | .Err .Geometry => .Err .Geometry
  | .Err .NonCanonical => .Err .NonCanonical

theorem column_tail_normalized (shape : base_check.Shape) (proof : base_check.Proof)
    (lambda : field.Fp2) (wanted : Usize) (column : base_check.Opened)
    (dataLength : column.data.words.length = 2) (maskLength : column.mask.words.length = 2) :
    columnTail shape proof lambda wanted column = (do
      let result ← base_arith.generator_at proof.message.deref proof.pads.deref shape.code_log wanted
      ok (columnResult (pairOf column.data.words) (pairOf column.mask.words) lambda result)) := by
  unfold columnTail
  rw [pair_read _ dataLength, bind_ok, pair_read _ maskLength, bind_ok]
  congr 1
  funext result
  cases result with
  | Ok value =>
    simp only [SlotIrEval.mul_run, SlotIrEval.add_run, bind_ok, ne_refines,
      SlotIrEval.toWord_fromWord, columnResult]
    split <;> simp_all
  | Err reason => cases reason <;> rfl


theorem observe_terminal_guard {A : Type} (predicate : A → Prop)
    [decidable : ∀ x, Decidable (predicate x)] (value : A) :
    observe id (if predicate value then (core.result.Result.Ok () : core.result.Result Unit base_check.Refusal)
      else .Err .Terminal) = (do
      let x ← (some value : Option A)
      guard (predicate x)
      pure ()) := by
  by_cases accepted : predicate value <;> simp [accepted, observe]

theorem column_result_model (data mask : Fp2) (lambda : field.Fp2)
    (result : core.result.Result field.Fp2 base_arith.Refusal) :
    observe id (columnResult data mask lambda result) = (do
      let value ← observeGenerator result
      guard ((data.mul (toWord lambda)).add mask = value)
      pure ()) := by
  cases result with
  | Ok value =>
    exact observe_terminal_guard (fun v => (data.mul (toWord lambda)).add mask = v) (toWord value)
  | Err reason => cases reason <;> rfl

end SlotVerify.TowerBase

#print axioms SlotVerify.TowerBase.column_tail_normalized
#print axioms SlotVerify.TowerBase.column_result_model
