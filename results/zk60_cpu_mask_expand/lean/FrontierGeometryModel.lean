import ZK60Formal.Lib.SegmentRun.JHonest.OutWire

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierGeometry

def extent (cap count rows depth : Nat) : Except String (Nat × Nat) :=
  if count = 0 ∨ rows = 0 ∨ 30 < depth then .error "unsupported tree geometry" else
  let payload := rows * 8 + 32
  if cap < payload then .error "column too large" else
  let n := count * (8 + payload + 32 * depth)
  if cap < n then .error "opening too large" else .ok (payload, n)

def steps (cap count rows depth : Nat) : Except String (Nat × Nat) :=
  if count = 0 ∨ rows = 0 ∨ 30 < depth then .error "unsupported tree geometry" else
  let words := rows * 8
  if cap < words then .error "column too large" else
  let payload := words + 32
  if cap < payload then .error "column too large" else
  let record := payload + (8 + 32 * depth)
  if cap < record then .error "opening too large" else
  let n := count * record
  if cap < n then .error "opening too large" else .ok (payload, n)

theorem steps_eq_extent (cap count rows depth : Nat) :
    steps cap count rows depth = extent cap count rows depth := by
  by_cases bad : count = 0 ∨ rows = 0 ∨ 30 < depth
  · simp only [steps, extent, bad, ↓reduceIte]
  have countPositive : 0 < count := by omega
  have recordEq : rows * 8 + 32 + (8 + 32 * depth) = 8 + (rows * 8 + 32) + 32 * depth := by omega
  by_cases payloadLarge : cap < rows * 8 + 32
  · simp only [steps, extent, bad, payloadLarge, ↓reduceIte]
    split <;> rfl
  have wordsFit : ¬ cap < rows * 8 := by omega
  simp only [steps, extent, bad, wordsFit, payloadLarge, ↓reduceIte, recordEq]
  by_cases recordLarge : cap < 8 + (rows * 8 + 32) + 32 * depth
  · have aboveRecord : 8 + (rows * 8 + 32) + 32 * depth ≤
        count * (8 + (rows * 8 + 32) + 32 * depth) := by
      simpa only [one_mul] using Nat.mul_le_mul_right
        (8 + (rows * 8 + 32) + 32 * depth) (show 1 ≤ count by omega)
    have totalLarge : cap < count * (8 + (rows * 8 + 32) + 32 * depth) := by omega
    simp only [recordLarge, totalLarge, ↓reduceIte]
  · simp only [recordLarge, ↓reduceIte]

theorem extent_64 (count rows depth : Nat) :
    (extent (2^64 - 1) count rows depth).map Prod.snd =
      ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit count rows depth := by
  have large (n : Nat) : (2^64 - 1 < n) = (2^64 ≤ n) := propext (by omega)
  unfold extent ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit
  simp only [large]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem accepted_bounds (cap count rows depth payload total : Nat)
    (accepted : extent cap count rows depth = .ok (payload, total)) :
    0 < count ∧ 0 < rows ∧ depth ≤ 30 ∧ payload = rows * 8 + 32 ∧
      total = count * (8 + payload + 32 * depth) ∧ total ≤ cap ∧
      count ≤ total ∧ count * (1 + 2 * depth) ≤ total := by
  unfold extent at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · rename_i supported
    split at accepted
    · cases accepted
    · split at accepted
      · cases accepted
      · rename_i totalFits
        have values := Except.ok.inj accepted
        have p : payload = rows * 8 + 32 := (congrArg Prod.fst values).symm
        have t : total = count * (8 + payload + 32 * depth) := by
          simpa only [p] using (congrArg Prod.snd values).symm
        have countBound : count ≤ total := by
          rw [t]
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left count
            (show 1 ≤ 8 + payload + 32 * depth by omega)
        have nodesBound : count * (1 + 2 * depth) ≤ total := by
          rw [t]
          exact Nat.mul_le_mul_left count (by omega)
        have bounded : total ≤ cap := by
          rw [t, p]
          exact Nat.le_of_not_gt totalFits
        exact ⟨by omega, by omega, by omega, p, t, bounded, countBound, nodesBound⟩

end SlotVerify.FrontierGeometry

#print axioms SlotVerify.FrontierGeometry.steps_eq_extent
#print axioms SlotVerify.FrontierGeometry.extent_64
#print axioms SlotVerify.FrontierGeometry.accepted_bounds
