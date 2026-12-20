import SlotConstCodec
import SlotWholeModel

set_option autoImplicit false

namespace SlotVerify.TableBuilder

open ZK60.Exec ZK60.Exec.Block DefW16

def stageProgram (stage : StageInputs) : List SlotS :=
  progW16 (cfgShieldU1 stage.calibration.cnA stage.calibration.cnM) stage.ioIn stage.ioOut

/-- The condition is local to the public-table families actually used by the
slot. Each family can discharge its own indices. Neither private tables nor
public families absent from this slot contribute a premise. -/
def PublicTablesAgree (stage : StageInputs) (slot : Nat) (provided expected : PubTabs) : Prop :=
  ∀ hist draws table, TabS.pub table ∈ (shieldSlot stage slot).tabs →
    provided slot hist draws table = expected slot hist draws table

private theorem public_tables_eq (stage : StageInputs) (slot : Nat) (hist : Hist) (draws : List Fp2)
    (provided expected : PubTabs) (agrees : PublicTablesAgree stage slot provided expected) :
    (shieldSlot stage slot).tabs.map (TabS.eval (Sym.eval hist slot draws) (provided slot hist draws)) =
      (shieldSlot stage slot).tabs.map (TabS.eval (Sym.eval hist slot draws) (expected slot hist draws)) := by
  apply List.map_congr_left
  intro table member
  cases table with
  | eq => rfl
  | priv => rfl
  | pub table => simp only [TabS.eval, agrees hist draws table member]

theorem defineS_public_tables (stage : StageInputs) (slot : Nat) (hist : Hist) (draws : List Fp2)
    (provided expected : PubTabs) (agrees : PublicTablesAgree stage slot provided expected) :
    defineS (stageProgram stage) provided slot hist draws =
      defineS (stageProgram stage) expected slot hist draws := by
  have program : (stageProgram stage).getD slot SlotS.empty = shieldSlot stage slot := rfl
  simp only [defineS, program, public_tables_eq stage slot hist draws provided expected agrees]

/-- A builder for its concrete provider also meets the installed definition
contract once the public tables used by this slot agree. -/
theorem definitionMatches_public (P : BlockParams) (stage : StageInputs) (slot : Nat)
    (hist : Hist) (draws : List Fp2) (provided expected : PubTabs)
    (result : Except String SlotVerify.Whole.DefinitionData)
    (installed : P.define = defineS (stageProgram stage) expected)
    (agrees : PublicTablesAgree stage slot provided expected) :
    SlotVerify.Whole.DefinitionMatches { P with define := defineS (stageProgram stage) provided }
      slot hist draws result ↔
    SlotVerify.Whole.DefinitionMatches P slot hist draws result := by
  unfold SlotVerify.Whole.DefinitionMatches
  dsimp only
  rw [installed, defineS_public_tables stage slot hist draws provided expected agrees]
  cases result <;> cases defineS (stageProgram stage) expected slot hist draws <;> try rfl
  constructor <;> intro aligned <;>
    exact ⟨aligned.ordinal, aligned.main, aligned.extension, aligned.degree,
      aligned.terminalTables, aligned.claimTables, aligned.hosted, aligned.kind, aligned.polynomial⟩


end SlotVerify.TableBuilder

#print axioms SlotVerify.TableBuilder.defineS_public_tables
#print axioms SlotVerify.TableBuilder.definitionMatches_public
