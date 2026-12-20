import SlotConstAgreement
import SlotConstEvalField
import SlotConstEvalInputs
import SlotLayouts.Captured

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 500000

open Aeneas.Std ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot
open SlotLayouts SlotVerify.TableBuilder SlotVerify.TableBuilder.Native

private def tabExprs : TabS → List Sym
  | .eq point _ => point
  | .pub _ => []
  | .priv table => table.coords.filterMap fun
      | .fixed value => some value
      | _ => none

private def nodeExprs : Body Sym → List Sym
  | .affine constant entries => constant :: entries.map Prod.fst
  | .sum terms => terms.map SubTerm.coef

private def exprs (program : SlotS) : List Sym :=
  program.tabs.flatMap tabExprs ++ program.ir.nodes.flatMap nodeExprs ++
    program.ir.terms.map Term.coef ++ program.hosted.map Prod.snd ++ program.nonzero

private def word64 (word : Nat) : Except String U64 := do
  if h : word ≤ UScalar.cMax .U64 then
    pure (U64.ofNat word h)
  else .error "word does not fit u64"

private def expressionSlice (sym : Sym) : Except String (Slice U64) := do
  let words ← (encodeProgram sym).mapM word64
  if h : words.length ≤ Usize.max then pure (Slice.from words h)
  else .error "expression length does not fit usize"

private def auditSlot (capture : Capture) (index : Nat) (fits : index ≤ UScalar.cMax .Usize) :
    Except String Nat := do
  let input : StageInputs := ⟨⟨capture.cnA, capture.cnM⟩, capture.ioIn, capture.ioOut⟩
  let .ok (some chunks) := (readProgram (Usize.ofNat index fits) 0 32).match
    | .error "slot data did not end within the chunk limit"
  let words := flatWords chunks
  let some template := decodeSlot {input with calibration := calibrationMarker} words
    | .error "slot template did not decode"
  let some actual := decodeSlot input words
    | .error "calibrated slot did not decode"
  let some observed := capture.slots[index]? | .error "missing native capture"
  let hist := capture.history
  let draws := observed.draws
  let buffer := filledDrawBuffer hist index draws
  let cnA ← word64 input.calibration.cnA
  let cnM ← word64 input.calibration.cnM
  let args : slot_table_eval.Inputs :=
    ⟨fromWord hist.alpha, fromWord hist.beta, fromWord hist.gamma, cnA, cnM⟩
  let templateExprs := exprs template
  let actualExprs := exprs actual
  unless templateExprs.length = actualExprs.length do
    throw "calibration changed the expression count"
  for (templateSym, actualSym) in templateExprs.zip actualExprs do
    let code ← expressionSlice templateSym
    let .ok (some value) := (slot_table_eval.evaluate code args buffer).match
      | .error "extracted numeric evaluator refused"
    unless toWord value == actualSym.eval hist index draws do
      throw "numeric evaluator differs from the captured program"
  pure actualExprs.length

private def audit : IO Unit := do
  unless captures.map Capture.layer == List.range 26 do
    throw (IO.userError "expected the 26 installed calibrations in layer order")
  let mut total := 0
  for capture in captures do
    let mut subtotal := 0
    for h : index in [:23] do
      have lt : index < 23 := h.2.1
      have fits : index ≤ UScalar.cMax .Usize :=
        Nat.le_trans (by omega) (by decide : 22 ≤ UScalar.cMax .Usize)
      match auditSlot capture index fits with
      | .ok count => subtotal := subtotal + count
      | .error reason => throw (IO.userError s!"layer {capture.layer}, slot {index}: {reason}")
    unless subtotal == 1157 do
      throw (IO.userError s!"layer {capture.layer}: unexpected expression count {subtotal}")
    total := total + subtotal
  IO.println s!"{total} captured expression values across the 26 blocks matched"

#eval audit
