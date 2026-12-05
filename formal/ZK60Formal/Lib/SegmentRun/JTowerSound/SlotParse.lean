/-
D102 step 7, lane J7 tower soundness, the claims reader by option (A) (finding 2026-12-05T05:26:19Z), piece A1
(session 13): **J's slot operations parse uniquely.**

The first rung's bind states the tower's claims, which J's slot loop computes from the slot proofs and the
transcript. Option (A) reads them from the header chain through a choice of any output consistent with it; that the
choice returns the executable's claims rests on the operations determining the slot proofs. Here, at the operation
level:

* `le64_inj`, `fp2Bytes_length`, `fp2Bytes_inj`, `fp2s_inj` (the byte encodings are injective; `Fp.toBytes = le64 v`
  needs no canonicity);
* `scOps_term_inj`: the sumcheck rounds' operations followed by the `pb-term` absorb determine the rounds, the term
  bytes and what follows (`sc-round` and `pb-term` labels differ);
* `MHead` (`M`'s operations start with one squeeze then the `mask-q` absorb, `mStps`), `slot_ne_mhead` (a slot's
  operations never start like `M`'s: `squeeze^{draws}` then `pb-slot`);
* **`fullOps_inj`**: J's slot operations followed by `M`'s determine the slot proofs and `M`'s operations.

No probability bound. Witness `nonVacuity`: the parse's label premise is met (`pb-term` differs from `sc-round`), and
`le64` separates `0` and `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecBlockFS
import ZK60Formal.ExecBlockVerify
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Exec
open ZK60.Exec.Block

section SlotParse

/-- `le64` is injective. -/
theorem le64_inj {a b : UInt64} (h : le64 a = le64 b) : a = b := by
  have h' := congrArg leNat h
  rw [leNat_le64, leNat_le64] at h'
  exact UInt64.toNat_inj.mp h'

/-- An `Fp2` is sixteen bytes. -/
theorem fp2Bytes_length (a : Fp2) : a.toBytes.length = 16 := by
  simp [Fp2.toBytes, Fp.toBytes, le64_length]

/-- `Fp2.toBytes` is injective (no canonicity needed). -/
theorem fp2Bytes_inj {a b : Fp2} (h : a.toBytes = b.toBytes) : a = b := by
  obtain ⟨⟨a0⟩, ⟨a1⟩⟩ := a
  obtain ⟨⟨b0⟩, ⟨b1⟩⟩ := b
  simp only [Fp2.toBytes, Fp.toBytes] at h
  obtain ⟨h0, h1⟩ := List.append_inj h (by rw [le64_length, le64_length])
  rw [le64_inj h0, le64_inj h1]

/-- A list of `Fp2`s is determined by its bytes. -/
theorem fp2s_inj : ∀ {xs ys : List Fp2}, xs.flatMap Fp2.toBytes = ys.flatMap Fp2.toBytes → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    have h' := congrArg List.length h
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_append, List.length_nil, fp2Bytes_length] at h'
    omega
  | x :: xs, [], h => by
    have h' := congrArg List.length h
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_append, List.length_nil, fp2Bytes_length] at h'
    omega
  | x :: xs, y :: ys, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h0, h1⟩ := List.append_inj h (by rw [fp2Bytes_length, fp2Bytes_length])
    rw [fp2Bytes_inj h0, fp2s_inj h1]

/-- **The sumcheck rounds then `pb-term` parse uniquely.** -/
theorem scOps_term_inj : ∀ (rs rs' : List (List Fp2)) (b b' : List UInt8) (M M' : List Op),
    scOps rs ++ (Op.absorb labPbTerm b :: M) = scOps rs' ++ (Op.absorb labPbTerm b' :: M') →
      rs = rs' ∧ b = b' ∧ M = M'
  | [], [], b, b', M, M', h => by
    simp only [scOps, List.flatMap_nil, List.nil_append, List.cons.injEq, Op.absorb.injEq] at h
    exact ⟨rfl, h.1.2, h.2⟩
  | [], r :: rs, b, b', M, M', h => by
    simp only [scOps, List.flatMap_nil, List.flatMap_cons, List.nil_append, List.cons_append, List.cons.injEq,
      Op.absorb.injEq] at h
    exact absurd h.1.1 (by decide)
  | r :: rs, [], b, b', M, M', h => by
    simp only [scOps, List.flatMap_nil, List.flatMap_cons, List.nil_append, List.cons_append, List.cons.injEq,
      Op.absorb.injEq] at h
    exact absurd h.1.1 (by decide)
  | r :: rs, r' :: rs', b, b', M, M', h => by
    simp only [scOps, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, Op.absorb.injEq] at h
    obtain ⟨⟨-, hr⟩, -, h'⟩ := h
    have ih := scOps_term_inj rs rs' b b' M M' h'
    exact ⟨by rw [fp2s_inj hr, ih.1], ih.2⟩

/-- **`M`'s operations start with one squeeze, then the `mask-q` absorb** (`mStps`). -/
def MHead (M : List Op) : Prop := ∃ b rest, M = Op.squeeze :: Op.absorb labMaskQ b :: rest

/-- **A slot's operations never start like `M`'s**: `squeeze^{draws}` then the `pb-slot` absorb. -/
theorem slot_ne_mhead (n : ℕ) (x : List UInt8) (R M : List Op) (hM : MHead M) :
    drawOps n ++ (Op.absorb labPbSlot x :: R) ≠ M := by
  obtain ⟨b, rest, rfl⟩ := hM
  intro h
  rcases n with _ | _ | n
  · simp [drawOps] at h
  · have h2 := (List.cons.inj (List.cons.inj h).2).1
    exact absurd (Op.absorb.inj h2).1 (by decide)
  · simp [drawOps, List.replicate_succ] at h

/-- **J's slot operations followed by `M`'s parse uniquely**: they determine the slot proofs and `M`'s operations. -/
theorem fullOps_inj (P : BlockParams) : ∀ (j : ℕ) (sps sps' : List SlotProof) (M M' : List Op), MHead M → MHead M' →
    fullOps P j sps ++ M = fullOps P j sps' ++ M' → sps = sps' ∧ M = M'
  | _, [], [], M, M', _, _, h => by
    simp only [fullOps, List.nil_append] at h
    exact ⟨rfl, h⟩
  | j, [], sp' :: sps', M, M', hM, _, h => by
    simp only [fullOps, slotPreOps, List.nil_append, List.append_assoc, List.cons_append] at h
    exact absurd h.symm (slot_ne_mhead _ _ _ M hM)
  | j, sp :: sps, [], M, M', _, hM', h => by
    simp only [fullOps, slotPreOps, List.nil_append, List.append_assoc, List.cons_append] at h
    exact absurd h (slot_ne_mhead _ _ _ M' hM')
  | j, sp :: sps, sp' :: sps', M, M', hM, hM', h => by
    simp only [fullOps, slotPreOps, termOp, List.append_assoc, List.cons_append, List.nil_append] at h
    have h1 := List.append_cancel_left h
    simp only [List.cons.injEq, Op.absorb.injEq] at h1
    obtain ⟨-, -, ⟨-, hs⟩, h2⟩ := h1
    obtain ⟨hr, ht, h3⟩ := scOps_term_inj _ _ _ _ _ _ h2
    obtain ⟨hps, hMM⟩ := fullOps_inj P (j + 1) sps sps' M M' hM hM' h3
    have hsc := fp2s_inj hs
    simp only [List.cons.injEq, and_true] at hsc
    refine ⟨?_, hMM⟩
    obtain ⟨sc, rd, tm⟩ := sp
    obtain ⟨sc', rd', tm'⟩ := sp'
    dsimp only at hsc hr ht
    rw [hsc, hr, fp2s_inj ht, hps]

end SlotParse

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.SlotParse

open ZK60.Exec ZK60.Exec.Block ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): the parse's label premise is met (the `pb-term` label differs
from the sumcheck rounds' `sc-round`, so `scOps_term_inj`'s mixed cases are refuted), and `le64` separates `0` and `1`
(`le64_inj`'s conclusion is not vacuous). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := labPbTerm ≠ scLabel
  honestAccepts _ := le64 0 ≠ le64 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), (by decide : labPbTerm ≠ scLabel), (by decide : le64 0 ≠ le64 1)⟩

end ZK60.Lib.SegmentRun.JTowerSound.SlotParse
