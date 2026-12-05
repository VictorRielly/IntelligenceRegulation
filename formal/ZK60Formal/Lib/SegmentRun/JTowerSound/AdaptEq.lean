/-
D102 step 7, lane J7 tower soundness, bridge B4 eighth piece (D63, profile J `w16b6j-dev-v1`): **the adaptive heads
ARE a given head list when the next-item function reproduces it** (the faithfulness step of record item 3 (a)/(d)).

`first_fs_adapt` (`FirstAdapt.lean`) bounds the chain of the adaptive heads `adaptHeads .. H nxt (A₀.run H) n []`.
The inclusion of J's acceptance event into that event needs the converse direction of `adaptHeads_next`: when the
verifier's executable run determines a head list `hs` (from the prover's output and the oracle) and `nxt`, applied to
the chain of every proper prefix of `hs`, returns the next head of `hs` (and `none` after the last one when fewer than
`n` heads are used), the adaptive heads are exactly `hs`.

* **`adaptHeads_eq`**: from a chain `τ`, under the prefix condition `hpre` and the stop condition `hstop`;
* **`adaptHeads_eq_nil`**: the same from the empty chain (the form `first_fs_adapt` reads).

No probability bound. Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstAdapt

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound

section AdaptEq

variable {It Q D α : Type} (C : ChainEnc It Q D) (S : Steps It)

/-- **The adaptive heads are `hs`** when `nxt` chooses `hs`'s `i`-th head on the chain of its first `i` heads, and
stops (`none`) on the chain of all of them if fewer than `n` heads are used. -/
theorem adaptHeads_eq (H : Q → D) (nxt : α → List (It × D) → Option It) (o : α) :
    ∀ (hs : List It) (n : ℕ) (τ : List (It × D)), hs.length ≤ n →
    (∀ i (hi : i < hs.length), nxt o (C.chainFrom H τ ((hs.take i).flatMap S.items)) = some hs[i]) →
    (hs.length < n → nxt o (C.chainFrom H τ (hs.flatMap S.items)) = none) →
    adaptHeads C S H nxt o n τ = hs
  | [], 0, τ, _, _, _ => rfl
  | [], n + 1, τ, _, _, hstop => by
    have h := hstop (Nat.succ_pos n)
    simp only [List.flatMap_nil, ChainEnc.chainFrom] at h
    simp [adaptHeads, h]
  | h :: t, 0, τ, hl, _, _ => absurd hl (by simp)
  | h :: t, n + 1, τ, hl, hpre, hstop => by
    have h0 := hpre 0 (by simp)
    simp only [List.take_zero, List.flatMap_nil, ChainEnc.chainFrom, List.getElem_cons_zero] at h0
    have ih := adaptHeads_eq H nxt o t n (C.chainFrom H τ (S.items h)) (by simpa using hl)
      (fun i hi => by
        have := hpre (i + 1) (by simp; omega)
        rwa [List.take_succ_cons, List.flatMap_cons, C.chainFrom_append, List.getElem_cons_succ] at this)
      (fun hlt => by
        have := hstop (by simp; omega)
        rwa [List.flatMap_cons, C.chainFrom_append] at this)
    unfold adaptHeads
    rw [h0]
    simp only [ih]

/-- **From the empty chain** (the form `first_fs_adapt`'s event reads). -/
theorem adaptHeads_eq_nil (H : Q → D) (nxt : α → List (It × D) → Option It) (o : α) (hs : List It) (n : ℕ)
    (hl : hs.length ≤ n)
    (hpre : ∀ i (hi : i < hs.length), nxt o (C.chainFrom H [] ((hs.take i).flatMap S.items)) = some hs[i])
    (hstop : hs.length < n → nxt o (C.chainFrom H [] (hs.flatMap S.items)) = none) :
    adaptHeads C S H nxt o n [] = hs :=
  adaptHeads_eq C S H nxt o hs n [] hl hpre hstop

end AdaptEq

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.AdaptEq

open ZK60.Sound ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.JTowerSound.Adapt

/-- The component's non-vacuity (gate convention): on `Adapt.lean`'s chain (steps of one item, `nxt` choosing `true`
while the chain has fewer than two entries) and the all-`false` oracle, the prefix and stop conditions hold for the
list `[true, true]` at `n = 3`, and the adaptive heads are that list; the list `[true]` violates the stop
condition (the choice does not stop after one head). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (∀ i (hi : i < [true, true].length),
      nvNxt () (nvC.chainFrom (fun _ => false) [] (([true, true].take i).flatMap nvS.items)) = some [true, true][i])
    ∧ nvNxt () (nvC.chainFrom (fun _ => false) [] ([true, true].flatMap nvS.items)) = none
  honestAccepts _ := adaptHeads nvC nvS (fun _ => false) nvNxt () 3 [] = [true, true]
    ∧ nvNxt () (nvC.chainFrom (fun _ => false) [] ([true].flatMap nvS.items)) ≠ none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hpre : ∀ i (hi : i < [true, true].length),
      nvNxt () (nvC.chainFrom (fun _ => false) [] (([true, true].take i).flatMap nvS.items)) = some [true, true][i] := by
    intro i hi
    rcases i with _ | _ | i
    · rfl
    · rfl
    · simp at hi
  have hstop : nvNxt () (nvC.chainFrom (fun _ => false) [] ([true, true].flatMap nvS.items)) = none := rfl
  refine ⟨(), ⟨hpre, hstop⟩, adaptHeads_eq_nil nvC nvS (fun _ => false) nvNxt () [true, true] 3 (by decide) hpre
    (fun _ => hstop), ?_⟩
  decide

end ZK60.Lib.SegmentRun.JTowerSound.AdaptEq
