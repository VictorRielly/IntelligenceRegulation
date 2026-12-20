import FrontierReadModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.FrontierPayload

open ZK60.Exec ZK60.Exec.Block
open ZK60.Circuit (gP)

def canonicalRest : Nat → List UInt8 → Except String (List UInt8)
  | 0, wire => .ok wire
  | n + 1, wire =>
    if 8 ≤ wire.length then
      if leNat (wire.take 8) < gP then canonicalRest n (wire.drop 8)
      else .error "noncanonical column word"
    else .error truncMsg

def readerTail {A : Type} : Except String (A × List UInt8) → Except String (List UInt8)
  | .ok (_, rest) => .ok rest
  | .error e => .error (if e = noncanonMsg then "noncanonical column word" else e)

theorem ofLE64_take_value (wire : List UInt8) (present : 8 ≤ wire.length) :
    (ofLE64 (wire.take 8)).toNat = leNat (wire.take 8) := by
  have size : (wire.take 8).length = 8 := List.length_take_of_le present
  have bound : leNat (wire.take 8) < 2^64 := by
    simpa only [size, show (256 : Nat)^8 = 2^64 by decide +kernel] using leNat_lt (wire.take 8)
  rw [ofLE64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]

theorem rdFp_eq (wire : List UInt8) :
    rdFp wire = if 8 ≤ wire.length then
      if leNat (wire.take 8) < gP then .ok (⟨ofLE64 (wire.take 8)⟩, wire.drop 8)
      else .error noncanonMsg
    else .error truncMsg := by
  by_cases present : 8 ≤ wire.length
  · simp [rdFp, Rd.bnd, rdU64, rdBytes, List.length_take, present, Rd.ret,
      ofLE64_take_value wire present]
    split <;> rfl
  · have short : min 8 wire.length ≠ 8 := by omega
    simp [rdFp, Rd.bnd, rdU64, rdBytes, List.length_take, present, short]

theorem canonicalRest_rdMany (n : Nat) (wire : List UInt8) :
    canonicalRest n wire = readerTail ((rdMany rdFp n) wire) := by
  induction n generalizing wire with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalRest, rdMany, Rd.bnd, rdFp_eq]
    by_cases present : 8 ≤ wire.length
    · simp only [present, ↓reduceIte]
      by_cases canonical : leNat (wire.take 8) < gP
      · simp only [canonical, ↓reduceIte]
        rw [ih]
        cases tailRun : rdMany rdFp n (wire.drop 8) <;> simp [readerTail, Rd.ret]
      · simp [canonical, readerTail]
    · simp [present, readerTail, truncMsg, noncanonMsg]

theorem canonicalRest_consumes (n : Nat) (wire rest : List UInt8)
    (accepted : canonicalRest n wire = .ok rest) :
    rest = wire.drop (8 * n) ∧ 8 * n ≤ wire.length := by
  induction n generalizing wire with
  | zero =>
    have eq : wire = rest := Except.ok.inj accepted
    simp [eq]
  | succ n ih =>
    simp only [canonicalRest] at accepted
    split at accepted
    · rename_i present
      split at accepted
      · obtain ⟨tail, room⟩ := ih (wire.drop 8) accepted
        constructor
        · simpa only [List.drop_drop, Nat.mul_succ, Nat.add_comm] using tail
        · rw [List.length_drop] at room
          omega
      · cases accepted
    · cases accepted

end SlotVerify.FrontierPayload

#print axioms SlotVerify.FrontierPayload.ofLE64_take_value
#print axioms SlotVerify.FrontierPayload.rdFp_eq
#print axioms SlotVerify.FrontierPayload.canonicalRest_rdMany
#print axioms SlotVerify.FrontierPayload.canonicalRest_consumes
