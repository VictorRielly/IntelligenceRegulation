import SlotConstAgreement
import SlotWholeModel
import SlotLayouts.Captured

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 500000

open Aeneas.Std ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot
open SlotLayouts SlotVerify.TableBuilder
open SlotIrEval (fromWord toWord)
open ZK60.Exec.Block.W16R2 (shieldSlots)
open ZK60.Exec.Slot.W16R2 (kindOf)

private def word64 (word : Nat) : Except String U64 :=
  if h : word ≤ UScalar.cMax .U64 then .ok (U64.ofNat word h)
  else .error "word does not fit u64"

private def indexWord (word : Nat) : Except String Usize :=
  if h : word ≤ UScalar.cMax .Usize then .ok (Usize.ofNat word h)
  else .error "index does not fit usize"

private def boundedSlice {α : Type} (values : List α) : Except String (Slice α) :=
  if h : values.length ≤ Usize.max then .ok (Slice.from values h)
  else .error "slice length does not fit usize"

private def publicWords (index : Nat) : List Fp2 :=
  [fp2 (index + 1) 2, fp2 3 (index + 4)]

private def publicInput (program : SlotS) :
    Except String (alloc.vec.Vec (Option (alloc.vec.Vec slot_ir_eval.field.Fp2))) := do
  let count := program.tabs.foldl (fun count table => match table with
    | .pub index => max count (index + 1)
    | _ => count) 0
  let cases := (List.range count).map fun index =>
    let values := (publicWords index).map fromWord
    some (alloc.vec.Vec.from values (by
      simpa [values, publicWords] using (show (2 : Nat) ≤ Usize.max by scalar_tac)))
  if h : cases.length ≤ Usize.max then .ok (alloc.vec.Vec.from cases h)
  else .error "public vector count does not fit usize"

private def publicOutputs : List Tab → List (List Fp2) :=
  List.filterMap fun
    | .pub values => some values
    | _ => none

private def verifierKind (slot : Nat) : slot_ir_eval.accumulator.Kind :=
  match kindOf slot with
  | .priv => .Private
  | .standalone => .Standalone
  | .host => .Host

private def drawBuffer (hist : Hist) (slot : Nat) (draws : List Fp2) :
    Except String (Slice slot_ir_eval.field.Fp2) :=
  boundedSlice ((List.range (23 * 64)).map fun index =>
    fromWord (drawAt hist slot draws (index / 64) (index % 64)))

private def collectTables : List slot_ir_eval.Table → List slot_ir_eval.accumulator.PrivateTable →
    Except String (List Tab)
  | [], [] => .ok []
  | [], _ :: _ => .error "unexpected private claim"
  | .Eq start point :: rest, claims => do
    let tail ← collectTables rest claims
    pure (.eq (point.val.map toWord) start.val :: tail)
  | .Public values :: rest, claims => do
    let tail ← collectTables rest claims
    pure (.pub (values.val.map toWord) :: tail)
  | .Private :: _, [] => .error "missing private claim"
  | .Private :: rest, claim :: claims => do
    let tail ← collectTables rest claims
    pure (.priv (SlotVerify.Accumulate.modelPrivate claim) :: tail)

private def auditSlot (capture : Capture) (index : Nat) :
    Except String (Nat × Nat × Nat × Nat) := do
  let slotWord ← indexWord index
  let ordinal ← word64 index
  let .ok (some chunks) := (readProgram slotWord 0 32).match
    | .error "slot data did not end within the chunk limit"
  if capture.layer == 0 then
    let .ok (.Ok words) := (slot_ir_eval.table_adapter.slot_words slotWord).match
      | .error "extracted Rust could not read the scheduled table"
    unless words.val.map UScalar.val == flatWords chunks do
      throw "Rust joined different words than the checked chunk reader"
  if capture.layer == 0 && index == 0 then
    match (slot_ir_eval.table_adapter.slot_words 23#usize).match with
    | .ok (.Err .MalformedTable) => pure ()
    | _ => throw "slot 23 did not return MalformedTable"
  let stage : StageInputs := ⟨⟨capture.cnA, capture.cnM⟩, capture.ioIn, capture.ioOut⟩
  let program := shieldSlot stage index
  let some observed := capture.slots[index]? | .error "missing native capture"
  let some (main, extension, degree) := shieldSlots[index]? | .error "missing slot geometry"
  let hist := capture.history
  let draws := observed.draws
  let cnA ← word64 capture.cnA
  let cnM ← word64 capture.cnM
  let incoming ← indexWord capture.ioIn
  let outgoing ← indexWord capture.ioOut
  let mainWord ← indexWord main
  let extensionWord ← indexWord extension
  let degreeWord ← indexWord degree
  let inputs : slot_ir_eval.table_builder.Inputs :=
    ⟨fromWord hist.alpha, fromWord hist.beta, fromWord hist.gamma, cnA, cnM⟩
  let layout : slot_ir_eval.table_adapter.StepLayout :=
    ⟨⟨incoming, outgoing⟩, ordinal, ⟨mainWord, extensionWord, degreeWord⟩, verifierKind index⟩
  let provided ← publicInput program
  let buffer ← drawBuffer hist index draws
  if capture.layer == 0 && index == 0 then
    let absent := alloc.vec.Vec.new (Option (alloc.vec.Vec slot_ir_eval.field.Fp2))
    match (slot_ir_eval.table_adapter.define_step slotWord layout inputs buffer absent).match with
    | .ok (.Err .MalformedTable) => pure ()
    | _ => throw "missing public table did not return MalformedTable"
  let result := (slot_ir_eval.table_adapter.define_step slotWord layout inputs buffer provided).match
  let value ← match result with
    | .ok (.Ok value) => .ok value
    | .ok (.Err .MalformedTable) => .error "extracted slot definition reported malformed table"
    | .ok (.Err .ZeroBatchingChallenge) => .error "extracted slot definition reported zero challenge"
    | _ => .error "extracted slot definition execution failed"
  let slot := SlotVerify.modelSlot value.core
  unless (slot.slot, slot.n, slot.ext, slot.degree) == (index, main, extension, degree) do
    throw "slot geometry differs"
  let expectedKind : SlotKind := match kindOf index with
    | .priv => .priv
    | .standalone => .standalone
    | .host => .host
  unless decide (SlotVerify.Accumulate.modelKind value.kind = expectedKind) do
    throw "slot kind differs"
  let tables ← collectTables value.core.tables.val value.private_tables.val
  unless tables.map toTable == observed.tables do
    throw "ordered equality/private tables or public positions differ"
  let expectedPublic := publicOutputs
    (program.tabs.map (TabS.eval (Sym.eval hist index draws) publicWords))
  unless publicOutputs tables == expectedPublic do
    throw "public provider lookup differs"
  let capturedIr := observed.ir.map Coefficient.value
  unless slot.ir.nodes == capturedIr.nodes do
    throw "ordered nodes differ"
  unless slot.ir.terms == capturedIr.terms do
    throw "ordered polynomial terms differ"
  unless slot.hosted == observed.hosted do
    throw "ordered hosted entries differ"
  pure (tables.length, slot.ir.nodes.length, slot.ir.terms.length, expectedPublic.length)

private def audit : IO Unit := do
  unless captures.map Capture.layer == List.range 26 do
    throw (IO.userError "expected the 26 installed calibrations in layer order")
  let mut slots := 0
  let mut tables := 0
  let mut nodes := 0
  let mut terms := 0
  let mut publicLookups := 0
  for capture in captures do
    for index in [:23] do
      match auditSlot capture index with
      | .ok (tableCount, nodeCount, termCount, publicCount) =>
        slots := slots + 1
        tables := tables + tableCount
        nodes := nodes + nodeCount
        terms := terms + termCount
        publicLookups := publicLookups + publicCount
      | .error reason => throw (IO.userError s!"layer {capture.layer}, slot {index}: {reason}")
  IO.println s!"{slots} captured slot-step definitions matched ({tables} tables, {nodes} nodes, {terms} terms, {publicLookups} public lookups)"

#eval audit
