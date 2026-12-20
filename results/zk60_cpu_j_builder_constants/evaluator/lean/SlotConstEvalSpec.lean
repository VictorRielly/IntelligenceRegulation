import SlotConstCodec

set_option autoImplicit false

namespace SlotVerify.TableBuilder

open ZK60.Exec ZK60.Exec.Block

def execValue (hist : Hist) (slot : Nat) (draws : List Fp2) :
    Instr → List Fp2 → Option (List Fp2)
  | .push value, stack => some (value.eval hist slot draws :: stack)
  | .add, b :: a :: stack => some (a.add b :: stack)
  | .sub, b :: a :: stack => some (a.sub b :: stack)
  | .mul, b :: a :: stack => some (a.mul b :: stack)
  | .neg, a :: stack => some (a.neg :: stack)
  | .pow exponent, a :: stack => some (zpowW a exponent :: stack)
  | _, _ => none

def runValues (calibration : Calibration) (hist : Hist) (slot : Nat) (draws : List Fp2) :
    Nat → List Nat → List Fp2 → Option Fp2
  | _, [], [value] => some value
  | 0, _, _ => none
  | fuel + 1, words, stack => do
    let (ins, rest) ← readInstr calibration words
    let next ← execValue hist slot draws ins stack
    runValues calibration hist slot draws fuel rest next

private theorem execValue_map (hist : Hist) (slot : Nat) (draws : List Fp2)
    (ins : Instr) (stack : List Sym) :
    execValue hist slot draws ins (stack.map (Sym.eval hist slot draws)) =
      (execInstr ins stack).map (List.map (Sym.eval hist slot draws)) := by
  cases ins <;> cases stack with
  | nil => rfl
  | cons x tail => cases tail <;> rfl

theorem runValues_refines (calibration : Calibration) (hist : Hist) (slot : Nat) (draws : List Fp2)
    (fuel : Nat) (words : List Nat) (stack : List Sym) :
    runValues calibration hist slot draws fuel words (stack.map (Sym.eval hist slot draws)) =
      (runProgram calibration fuel words stack).map (Sym.eval hist slot draws) := by
  induction fuel generalizing words stack with
  | zero =>
    cases words with
    | nil => cases stack with
      | nil => rfl
      | cons x tail => cases tail <;> rfl
    | cons => rfl
  | succ fuel ih =>
    cases words with
    | nil => cases stack with
      | nil => rfl
      | cons x tail => cases tail <;> rfl
    | cons word words =>
      simp only [runValues, runProgram]
      cases hr : readInstr calibration (word :: words) with
      | none => rfl
      | some step =>
        rcases step with ⟨ins, remaining⟩
        change (execValue hist slot draws ins (stack.map (Sym.eval hist slot draws))).bind
            (runValues calibration hist slot draws fuel remaining) =
          ((execInstr ins stack).bind (runProgram calibration fuel remaining)).map
            (Sym.eval hist slot draws)
        rw [execValue_map]
        cases hs : execInstr ins stack with
        | none => rfl
        | some next => exact ih remaining next

theorem execValue_eq_of_execInstr (hist : Hist) (slot : Nat) (draws : List Fp2)
    (ins : Instr) (stack next : List Sym) (applied : execInstr ins stack = some next) :
    execValue hist slot draws ins (stack.map (Sym.eval hist slot draws)) =
      some (next.map (Sym.eval hist slot draws)) := by
  rw [execValue_map, applied, Option.map_some]

#print axioms runValues_refines

end SlotVerify.TableBuilder
