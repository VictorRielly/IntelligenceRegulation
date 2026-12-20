import ZK60Formal.BlockDefineSym
import SlotConstEvalField

set_option autoImplicit false

namespace SlotVerify.TableBuilder.Native

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.Slot
open slot_table_eval

def modelCommitment : definition.CommitmentSource → Cm
  | .Activation => .a
  | .Helper => .h
  | .Incoming => .inp
  | .Outgoing => .out

def modelCoordinate : definition.TableCoordinate field.Fp2 → Coord
  | .Challenge index => .rho index.val
  | .Complement index => .flip index.val
  | .Fixed word => .fixed (toWord word)

def modelTable : definition.ResolvedTable → Tab
  | .Eq start point => .eq (point.val.map toWord) start.val
  | .Public values => .pub (values.val.map toWord)
  | .Private table => .priv
      ⟨modelCommitment table.commitment,
        table.slices.val.map (fun (offset, imag) => (offset.val, if imag then fp2U else Fp2.one)),
        table.log_size.val, table.point.val.map modelCoordinate,
        table.mask_row.val, table.extension_round.val⟩

def modelFactor : definition.FactorRef → Factor
  | .Table index => .tab index.val
  | .Node index => .node index.val

def modelNode : definition.Node field.Fp2 → Body Fp2
  | .Affine constant terms => .affine (toWord constant)
      (terms.val.map fun (coeff, table) => (toWord coeff, table.val))
  | .Sum terms => .sum (terms.val.map fun term =>
      ⟨toWord term.coefficient, term.factors.val.map modelFactor⟩)

def modelTerm (term : definition.Term field.Fp2) : Term Fp2 :=
  ⟨toWord term.coefficient, term.wrapper.val.map (·.val), term.factors.val.map modelFactor⟩

def modelIr (result : definition.Definition) : Ir Fp2 :=
  ⟨result.nodes.val.map modelNode, result.terms.val.map modelTerm⟩

def modelHosted (result : definition.Definition) : List (Nat × Fp2) :=
  result.hosted.val.map fun (slot, coeff) => (slot.val, toWord coeff)

end SlotVerify.TableBuilder.Native
