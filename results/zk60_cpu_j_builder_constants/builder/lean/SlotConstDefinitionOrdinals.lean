import SlotConstModel

set_option autoImplicit false

namespace SlotVerify.TableBuilder

open ZK60.Exec.Block DefW16

def publicIndices : List TabS → List Nat :=
  List.filterMap fun
    | .pub index => some index
    | _ => none

theorem numTabs_publicIndices (aBase hBase ioIn ioOut : Nat) (tables : List TabS)
    (a h p : Nat) :
    publicIndices (numTabs aBase hBase ioIn ioOut a h p tables) =
      List.range' p (publicIndices tables).length := by
  induction tables generalizing a h p with
  | nil => rfl
  | cons table tail ih =>
    cases table with
    | eq _ _ =>
      exact ih a h p
    | priv table =>
      exact ih (a + if table.cm = Cm.a then 1 else 0)
        (h + if table.cm = Cm.h then 1 else 0) p
    | pub index =>
      change p :: publicIndices (numTabs aBase hBase ioIn ioOut a h (p + 1) tail) =
        List.range' p ((publicIndices tail).length + 1)
      rw [ih, List.range'_succ]

/-- The ordinal schedule uses each supplied vector once in this slot. -/
theorem shieldPublicIndices (stage : StageInputs) (slot : Nat) (scheduled : slot < 23) :
    ∃ count, publicIndices (shieldSlot stage slot).tabs = List.range' 0 count := by
  rw [shieldSlot_numbered stage slot scheduled]
  unfold numSlot
  rw [numTabs_publicIndices]
  exact ⟨_, rfl⟩

end SlotVerify.TableBuilder

#print axioms SlotVerify.TableBuilder.shieldPublicIndices
