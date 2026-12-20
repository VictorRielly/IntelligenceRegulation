import SlotConstCodec

set_option autoImplicit false

namespace SlotVerify.TableBuilder

open ZK60.Exec.Block
open ZK60.Exec.Slot (Factor Body Term Ir)

-- The later operand of a binary operation needs one stack cell for the earlier result.
def operandStack : Sym → Nat
  | .add a b | .sub a b | .mul a b => max (operandStack a) (1 + operandStack b)
  | .neg a | .pow a _ => operandStack a
  | _ => 1

def operandFits (slot : Nat) : Sym → Bool
  | .p16 ordinal => ordinal < 4
  | .p256 ordinal => ordinal < 8
  | .dr source index => source ≤ slot && source < 23 && index < 64
  | .add a b | .sub a b | .mul a b => operandFits slot a && operandFits slot b
  | .neg a => operandFits slot a
  | .pow a exponent => exponent ≤ 64 && operandFits slot a
  | _ => true

def expressionFits (slot : Nat) (s : Sym) : Bool :=
  operandStack s ≤ 16 && operandFits slot s

def tableFits (slot : Nat) : TabS → Bool
  | .eq point _ => point.all (expressionFits slot)
  | .priv p => p.coords.all (fun coord => match coord with
      | .fixed sym => expressionFits slot sym
      | _ => true)
  | .pub _ => true

def factorFits (tables nodes : Nat) : Factor → Bool
  | .tab index => index < tables
  | .node index => index < nodes

def nodeFits (slot tables nodes : Nat) : Body Sym → Bool
  | .affine constant entries =>
    expressionFits slot constant && entries.all (fun (coef, idx) => expressionFits slot coef && idx < tables)
  | .sum terms =>
    terms.all (fun term => expressionFits slot term.coef && term.factors.all (factorFits tables nodes))

def termFits (slot tables nodes : Nat) (term : Term Sym) : Bool :=
  expressionFits slot term.coef && term.wrapper.all (· < tables) && term.inner.all (factorFits tables nodes)

def slotFits (slot : Nat) (s : SlotS) : Bool :=
  s.tabs.all (tableFits slot) &&
  s.ir.nodes.zipIdx.all (fun (node, ix) => nodeFits slot s.tabs.length ix node) &&
  s.ir.terms.all (termFits slot s.tabs.length s.ir.nodes.length) &&
  s.hosted.all (fun (prev, coef) => prev < slot && expressionFits slot coef) &&
  s.nonzero.all (expressionFits slot)

end SlotVerify.TableBuilder
