import TowerWireFirstFactor

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TowerWire

open ZK60.B6b.TowerExec
open ZK60.Exec (HIn Dig MTag)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver
open ZK60.Lib.SegmentRun.JHonest
open private BlockFirstWire.geometry from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

theorem option_bind_congr_reached {A B : Type} (first : Option A) (left right : A → Option B)
    (same : ∀ value, first = some value → left value = right value) :
    first.bind left = first.bind right := by
  cases ran : first with
  | none => rfl
  | some value => exact same value ran

theorem option_guard_bind {A : Type} (condition : Prop) [Decidable condition] (body : Option A) :
    (do guard condition; body) = (if condition then body else none) := by
  by_cases holds : condition <;> simp [guard, holds]

theorem magic_bind {A : Type} (expected bytes : List UInt8) (next : List UInt8 → Option A) :
    (do let rest ← magicModel expected bytes; next rest) = (do
      let (version, rest) ← rdTake 8 bytes
      guard (version = expected)
      next rest) := by
  cases ran : rdTake 8 bytes with
  | none => simp only [magicModel, ran, Bind.bind, Option.bind]
  | some pair =>
    rcases pair with ⟨version, rest⟩
    dsimp only
    by_cases same : version = expected <;> simp [magicModel, ran, guard, same]

theorem first_after_header_lists (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot root : Dig) (fold : FoldP) (header : List UInt8) (positions : List Nat)
    (bytes : List UInt8) (counts : G.a.checks = G.h.checks)
    (count : positions.length = G.a.checks) :
    firstAfterHeaderModel H tags G aRoot hRoot root fold header positions bytes = (do
      let (aPayload, rest) ← rdTake (BlockFirstWire.payloadExtent G.a positions) bytes
      let (hPayload, ending) ← rdTake (BlockFirstWire.payloadExtent G.h positions) rest
      guard (ending = [])
      let a ← (expandR lrV2 H (tags G.a.role) (BlockFirstWire.geometry G.a) aRoot (header ++ aPayload)).toOption
      let h ← (expandR lrV2 H (tags G.h.role) (BlockFirstWire.geometry G.h) hRoot (header ++ hPayload)).toOption
      firstListsModel G root fold positions a h) := by
  unfold firstAfterHeaderModel
  apply congrArg (Option.bind (rdTake (BlockFirstWire.payloadExtent G.a positions) bytes))
  funext pair
  rcases pair with ⟨aPayload, rest⟩
  dsimp only
  apply congrArg (Option.bind (rdTake (BlockFirstWire.payloadExtent G.h positions) rest))
  funext pair
  rcases pair with ⟨hPayload, ending⟩
  dsimp only
  rw [option_guard_bind]
  split
  · exact first_expanded_lists H tags G aRoot hRoot root fold positions header aPayload hPayload counts count
  · rfl

theorem first_read_model_eq (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (bytes : List UInt8) :
    firstReadModel H tags G aRoot hRoot bytes =
      firstDecodeR lrV2 H tags G aRoot hRoot bytes := by
  unfold firstReadModel firstDecodeR
  rw [option_guard_bind]
  by_cases counts : G.a.checks = G.h.checks
  · rw [if_pos counts, if_pos counts]
    rw [magic_bind]
    apply congrArg (Option.bind (rdTake 8 bytes))
    funext pair
    rcases pair with ⟨version, rest⟩
    dsimp only
    rw [option_guard_bind, option_guard_bind]
    split
    · apply congrArg (Option.bind (rdDig rest))
      funext pair
      rcases pair with ⟨root, rest⟩
      dsimp only
      apply congrArg (Option.bind (rdFold G.k rest))
      funext pair
      rcases pair with ⟨fold, rest⟩
      dsimp only
      apply congrArg (Option.bind (rdTake (G.a.checks * 8) rest))
      funext pair
      rcases pair with ⟨header, rest⟩
      dsimp only
      apply option_bind_congr_reached
      intro pair parsed
      rcases pair with ⟨positions, ending⟩
      dsimp only
      have count : positions.length = G.a.checks := rdMany_length _ _ _ _ _ parsed
      rw [option_guard_bind]
      split
      · simpa only [firstListsModel] using
          first_after_header_lists H tags G aRoot hRoot root fold header positions rest counts count
      · rfl
    · rfl
  · simp only [counts, ↓reduceIte]

end SlotVerify.TowerWire

#print axioms SlotVerify.TowerWire.option_bind_congr_reached
#print axioms SlotVerify.TowerWire.option_guard_bind
#print axioms SlotVerify.TowerWire.magic_bind
#print axioms SlotVerify.TowerWire.first_after_header_lists
#print axioms SlotVerify.TowerWire.first_read_model_eq
