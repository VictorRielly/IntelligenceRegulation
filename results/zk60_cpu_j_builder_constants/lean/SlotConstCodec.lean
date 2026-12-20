import ZK60Formal.BlockDefineW16Shield

set_option autoImplicit false

namespace SlotVerify.TableBuilder

open ZK60.Exec.Block
open ZK60.Exec.Block.DefW16 (cfgShieldU1 progW16)
open ZK60.Exec.Slot (Factor SubTerm Body Term Ir)

def encodeList {α : Type} (encode : α → List Nat) (xs : List α) : List Nat :=
  xs.length :: xs.flatMap encode

def encodeWord (n : Nat) : List Nat := [n]

def encodeBool (b : Bool) : Nat := if b then 1 else 0

structure Calibration where
  cnA : Nat
  cnM : Nat

structure StageInputs where
  calibration : Calibration
  ioIn : Nat
  ioOut : Nat

/-- Out-of-profile inputs used only to identify the calibration expressions when generating the table. -/
def calibrationMarker : Calibration := ⟨70000001, 70000002⟩

def encodeProgram : Sym → List Nat
  | .one => [0]
  | .negOne => [1]
  | .zero => [2]
  | .base v =>
    if v = 2 * (calibrationMarker.cnA : Int) then [16]
    else if v = 2 * (calibrationMarker.cnM : Int) then [17]
    else [3, encodeBool (decide (v < 0)), v.natAbs]
  | .p16 k => [4, k]
  | .p256 k => [5, k]
  | .u64 n => [6, n]
  | .alpha => [7]
  | .beta => [8]
  | .gtag n => [9, n]
  | .dr slot index => [10, slot, index]
  | .add a b => encodeProgram a ++ encodeProgram b ++ [11]
  | .sub a b => encodeProgram a ++ encodeProgram b ++ [12]
  | .mul a b => encodeProgram a ++ encodeProgram b ++ [13]
  | .neg a => encodeProgram a ++ [14]
  | .pow a n => encodeProgram a ++ [15, n]

def encodeSym (sym : Sym) : List Nat :=
  let program := encodeProgram sym
  program.length :: program

def encodeCoord : CoordS → List Nat
  | .rho i => [0, i]
  | .flip i => [1, i]
  | .fixed value => 2 :: encodeSym value

def encodeCm : Cm → Nat
  | .a => 0
  | .h => 1
  | .inp => 2
  | .out => 3

def encodeTab : TabS → List Nat
  | .eq pt start => [0, start] ++ encodeList encodeSym pt
  | .pub index => [1, index]
  | .priv table => [2, encodeCm table.cm, table.log] ++
      (match table.cm with | .inp | .out => [] | _ => [table.maskRow]) ++ [table.extRound] ++
      encodeList (fun (offset, imag) => [offset, encodeBool imag]) table.slices ++ encodeList encodeCoord table.coords

def encodeFactor : Factor → List Nat
  | .tab index => [0, index]
  | .node index => [1, index]

def encodeSub (term : SubTerm Sym) : List Nat :=
  encodeSym term.coef ++ encodeList encodeFactor term.factors

def encodeBody : Body Sym → List Nat
  | .affine constant entries => 0 :: encodeSym constant ++
      encodeList (fun (coef, index) => index :: encodeSym coef) entries
  | .sum terms => 1 :: encodeList encodeSub terms

def encodeTerm (term : Term Sym) : List Nat :=
  encodeSym term.coef ++ encodeList encodeWord term.wrapper ++ encodeList encodeFactor term.inner

def encodeSlot (slot : SlotS) : List Nat :=
  encodeList encodeTab slot.tabs ++ encodeList encodeBody slot.ir.nodes ++ encodeList encodeTerm slot.ir.terms ++
    encodeList (fun (index, coef) => index :: encodeSym coef) slot.hosted ++ encodeList encodeSym slot.nonzero

abbrev Reader (α : Type) := List Nat → Option (α × List Nat)

instance : Monad Reader where
  pure x := fun words => some (x, words)
  bind read next := fun words => do
    let (x, rest) ← read words
    next x rest

def reject {α : Type} : Reader α := fun _ => none

def word : Reader Nat
  | [] => none
  | n :: rest => some (n, rest)

def readBool : Reader Bool := do
  match ← word with
  | 0 => pure false
  | 1 => pure true
  | _ => reject

def repeatRead {α : Type} (parse : Reader α) : Nat → Reader (List α)
  | 0 => pure []
  | n + 1 => do
    let head ← parse
    let tail ← repeatRead parse n
    pure (head :: tail)

def readList {α : Type} (parse : Reader α) : Reader (List α) := do
  repeatRead parse (← word)

inductive Instr where
  | push (value : Sym)
  | add
  | sub
  | mul
  | neg
  | pow (exponent : Nat)

def readInstr (calibration : Calibration) : Reader Instr := do
  let opcode ← word
  match opcode with
  | 0 => pure (.push .one)
  | 1 => pure (.push .negOne)
  | 2 => pure (.push .zero)
  | 3 =>
    let neg ← readBool
    let magnitude ← word
    pure (.push (.base (if neg then -(Int.ofNat magnitude) else Int.ofNat magnitude)))
  | 4 => pure (.push (.p16 (← word)))
  | 5 => pure (.push (.p256 (← word)))
  | 6 => pure (.push (.u64 (← word)))
  | 7 => pure (.push .alpha)
  | 8 => pure (.push .beta)
  | 9 => pure (.push (.gtag (← word)))
  | 10 => pure (.push (.dr (← word) (← word)))
  | 11 => pure .add
  | 12 => pure .sub
  | 13 => pure .mul
  | 14 => pure .neg
  | 15 => pure (.pow (← word))
  | 16 => pure (.push (.base (2 * (calibration.cnA : Int))))
  | 17 => pure (.push (.base (2 * (calibration.cnM : Int))))
  | _ => reject

def execInstr : Instr → List Sym → Option (List Sym)
  | .push value, stack => some (value :: stack)
  | .add, b :: a :: stack => some (.add a b :: stack)
  | .sub, b :: a :: stack => some (.sub a b :: stack)
  | .mul, b :: a :: stack => some (.mul a b :: stack)
  | .neg, a :: stack => some (.neg a :: stack)
  | .pow n, a :: stack => some (.pow a n :: stack)
  | _, _ => none

def runProgram (calibration : Calibration) : Nat → List Nat → List Sym → Option Sym
  | _, [], [value] => some value
  | 0, _, _ => none
  | fuel + 1, words, stack => do
    let (ins, rest) ← readInstr calibration words
    let next ← execInstr ins stack
    runProgram calibration fuel rest next

def readSym (calibration : Calibration) : Reader Sym
  | size :: rest =>
    let (program, tail) := rest.splitAt size
    if program.length = size then do
      let value ← runProgram calibration size program []
      some (value, tail)
    else none
  | [] => none

def readCoordWith (readExpr : Reader Sym) : Reader CoordS := do
  match ← word with
  | 0 => pure (.rho (← word))
  | 1 => pure (.flip (← word))
  | 2 => pure (.fixed (← readExpr))
  | _ => reject

def readCm : Reader Cm := do
  match ← word with
  | 0 => pure .a
  | 1 => pure .h
  | 2 => pure .inp
  | 3 => pure .out
  | _ => reject

def readTabWith (stage : StageInputs) (readExpr : Reader Sym) : Reader TabS := do
  match ← word with
  | 0 =>
    let start ← word
    pure (.eq (← readList readExpr) start)
  | 1 => pure (.pub (← word))
  | 2 =>
    let cm ← readCm
    let log ← word
    let maskRow ← match cm with
      | .inp => pure stage.ioIn
      | .out => pure stage.ioOut
      | _ => word
    let extRound ← word
    let slices ← readList (do pure (← word, ← readBool))
    let coords ← readList (readCoordWith readExpr)
    pure (.priv ⟨cm, slices, log, coords, maskRow, extRound⟩)
  | _ => reject

def readFactor : Reader Factor := do
  match ← word with
  | 0 => pure (.tab (← word))
  | 1 => pure (.node (← word))
  | _ => reject

def readSubWith (readExpr : Reader Sym) : Reader (SubTerm Sym) := do
  pure ⟨← readExpr, ← readList readFactor⟩

def readBodyWith (readExpr : Reader Sym) : Reader (Body Sym) := do
  match ← word with
  | 0 =>
    let constant ← readExpr
    let entries ← readList (do
      let index ← word
      pure (← readExpr, index))
    pure (.affine constant entries)
  | 1 => pure (.sum (← readList (readSubWith readExpr)))
  | _ => reject

def readTermWith (readExpr : Reader Sym) : Reader (Term Sym) := do
  pure ⟨← readExpr, ← readList word, ← readList readFactor⟩

def readSlotWith (stage : StageInputs) (readExpr : Reader Sym) : Reader SlotS := do
  let tabs ← readList (readTabWith stage readExpr)
  let nodes ← readList (readBodyWith readExpr)
  let terms ← readList (readTermWith readExpr)
  let hosted ← readList (do pure (← word, ← readExpr))
  let nonzero ← readList readExpr
  pure ⟨tabs, ⟨nodes, terms⟩, hosted, nonzero⟩

abbrev readCoord (calibration : Calibration) : Reader CoordS := readCoordWith (readSym calibration)

abbrev readTab (stage : StageInputs) : Reader TabS := readTabWith stage (readSym stage.calibration)

abbrev readSub (calibration : Calibration) : Reader (SubTerm Sym) := readSubWith (readSym calibration)

abbrev readBody (calibration : Calibration) : Reader (Body Sym) := readBodyWith (readSym calibration)

abbrev readTerm (calibration : Calibration) : Reader (Term Sym) := readTermWith (readSym calibration)

def readSlot (stage : StageInputs) : Reader SlotS := readSlotWith stage (readSym stage.calibration)

def decodeSlot (stage : StageInputs) (words : List Nat) : Option SlotS := do
  let (slot, rest) ← readSlot stage words
  if rest.isEmpty then some slot else none

def shieldSlot (stage : StageInputs) (index : Nat) : SlotS :=
  (progW16 (cfgShieldU1 stage.calibration.cnA stage.calibration.cnM) stage.ioIn stage.ioOut).getD index SlotS.empty

end SlotVerify.TableBuilder
