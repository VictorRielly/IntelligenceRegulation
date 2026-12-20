import SlotConstDefinitionOrdinals
import SlotLoopInstalled

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 1100000

namespace SlotVerify.InstalledPublic

open Aeneas.Std slot_ir_eval
open ZK60.Exec.Block DefW16
open SlotVerify.TableBuilder
open SlotVerify.Ordered (shieldEntries)

def publicCount : Nat → Nat
  | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 10 | 11 | 12 | 13 | 17 | 20 => 1
  | 15 | 16 | 18 => 2
  | 14 => 3
  | 19 => 25
  | _ => 0

theorem shipped_public_ordinals (stage : StageInputs) (slot : Nat) (scheduled : slot < 23) :
    publicIndices (shieldSlot stage slot).tabs = List.range (publicCount slot) := by
  interval_cases slot
  all_goals first
    | rw [shieldSlot_fixed stage _ (by decide) (by decide)]
      unfold numSlot
      rw [numTabs_publicIndices]
      rfl
    | rw [shieldSlot_numbered stage 14 (by decide), rawSlot_shieldU1_14_eq]
      unfold numSlot
      rw [numTabs_publicIndices]
      rfl

def foldDrawCountOK (slot count : Nat) : Bool :=
  match slot with
  | 5 | 10 | 13 => decide (19 ≤ count)
  | 6 | 7 => decide (count = 10)
  | 11 => decide (21 ≤ count)
  | 12 => decide (14 ≤ count)
  | _ => true

theorem shipped_fold_draw_counts (entry : slot_step.Entry) (member : entry ∈ shieldEntries) :
    foldDrawCountOK entry.slot.val entry.draw_count.val = true := by
  have entriesOk : shieldEntries.all (fun e => foldDrawCountOK e.slot.val e.draw_count.val) = true :=
    by decide +kernel
  exact List.all_eq_true.mp entriesOk entry member

theorem shipped_entry_slot (entry : slot_step.Entry) (member : entry ∈ shieldEntries) :
    entry.slot.val < 23 := by
  have entriesOk : shieldEntries.all (fun e => decide (e.slot.val < 23)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp entriesOk entry member)

theorem shipped_public_count : ((List.range 23).map publicCount).sum = 47 := by decide +kernel

end SlotVerify.InstalledPublic

#print axioms SlotVerify.InstalledPublic.shipped_public_ordinals
#print axioms SlotVerify.InstalledPublic.shipped_fold_draw_counts
#print axioms SlotVerify.InstalledPublic.shipped_public_count
