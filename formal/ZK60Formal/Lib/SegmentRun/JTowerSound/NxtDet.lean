/-
D102 step 7, lane J7 tower soundness, bridge B4 ninth piece (D63, profile J `w16b6j-dev-v1`): **the next-head
function of a prefix-stable head program** (record item 3 (a), the generic half of `nxtJ`).

`first_fs_adapt` (`FirstAdapt.lean`) bounds the chain of the adaptive heads `adaptHeads .. H nxt (A₀.run H) n []`, and
`adaptHeads_eq_nil` (`AdaptEq.lean`) identifies them with a given head list `hs` once `nxt` reproduces `hs` head by
head. J's verifier is naturally a HEAD PROGRAM `hf o τ`: the whole list of heads it would emit, computed from the
prover's output `o` and the digests it reads off the chain `τ` (the chain's last digest is the transcript state, its
squeeze digests are the challenges). This module turns any head program into a next-head function:

* `itemsLen`, `itemsLen_succ`, **`itemsLen_lt`**: the item count of a head prefix is strictly increasing (every step
  has at least one item), so a chain's items fix the number of heads it carries;
* `headIdx`, **`headIdx_eq`**: the number of heads of `L` whose items are a given item list (unique);
* **`nxtOf`**: the next head of a head program: run it on the chain so far, find how many of its heads the chain
  already carries, return the following one;
* **`adaptHeads_of_stable`**: the adaptive heads of `nxtOf hf` ARE `hs` when the head program is PREFIX-STABLE on
  `hs`: run on the chain of `hs`'s first `i` heads, it agrees with `hs` on its first `i + 1` heads (`hst`, for every
  `i ≤ |hs|`; at `i = |hs|` it says the program stops there). This is the property J's verifier has by construction:
  its `i`-th head is computed from digests of earlier heads only.
* `stable_const`: a head program that reads no digest is prefix-stable on its own output.

No probability bound. Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.AdaptEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound

section NxtDet

variable {It Q D α : Type} (C : ChainEnc It Q D) (S : Steps It)

/-- The number of items of the first `i` heads of `L`. -/
def itemsLen (L : List It) (i : ℕ) : ℕ := ((L.take i).flatMap S.items).length

theorem itemsLen_succ (L : List It) (i : ℕ) (h : i < L.length) :
    itemsLen S L (i + 1) = itemsLen S L i + S.wd L[i] := by
  unfold itemsLen
  rw [List.take_succ_eq_append_getElem h, List.flatMap_append, List.length_append]
  simp [S.items_length]

/-- **The item count of a head prefix is strictly increasing.** -/
theorem itemsLen_lt (L : List It) (j : ℕ) : ∀ i, j < i → i ≤ L.length → itemsLen S L j < itemsLen S L i
  | 0, hji, _ => absurd hji (Nat.not_lt_zero _)
  | i + 1, hji, hi => by
    rw [itemsLen_succ S L i (by omega)]
    have hw := S.wd_pos L[i]
    rcases Nat.lt_or_ge j i with hj | hj
    · have := itemsLen_lt L j i hj (by omega)
      omega
    · rw [show j = i by omega]
      omega

/-- Two head prefixes of `L` with the same items have the same length. -/
theorem itemsLen_inj (L : List It) (i i' : ℕ) (hi : i ≤ L.length) (hi' : i' ≤ L.length)
    (h : (L.take i).flatMap S.items = (L.take i').flatMap S.items) : i = i' := by
  have hl : itemsLen S L i = itemsLen S L i' := by unfold itemsLen; rw [h]
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd hl (Nat.ne_of_lt (itemsLen_lt S L i i' hlt hi'))
  · exact heq
  · exact absurd hl.symm (Nat.ne_of_lt (itemsLen_lt S L i' i hgt hi))

open Classical in
/-- **How many heads of `L` the items `its` carry** (`none`: `its` is no head prefix of `L`). -/
noncomputable def headIdx (L : List It) (its : List It) : Option ℕ :=
  if h : ∃ i, i ≤ L.length ∧ (L.take i).flatMap S.items = its then some (Nat.find h) else none

theorem headIdx_eq (L : List It) (i : ℕ) (hi : i ≤ L.length) :
    headIdx S L ((L.take i).flatMap S.items) = some i := by
  classical
  have hex : ∃ i', i' ≤ L.length ∧ (L.take i').flatMap S.items = (L.take i).flatMap S.items := ⟨i, hi, rfl⟩
  unfold headIdx
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  exact congrArg some (itemsLen_inj S L _ i hs.1 hi hs.2)

/-- **The next head of a head program** `hf`: run it on the chain so far, count the heads the chain carries, return
the following head (`none`: the chain is not a head prefix of the program's output, or the program has stopped). -/
noncomputable def nxtOf (hf : α → List (It × D) → List It) (o : α) (τ : List (It × D)) : Option It :=
  (headIdx S (hf o τ) (τ.map Prod.fst)).bind (fun i => (hf o τ)[i]?)

/-- The program agrees with `hs` on its first `i + 1` heads ⇒ `nxtOf` returns `hs[i]?` on the chain of `hs`'s first
`i` heads. -/
theorem nxtOf_at (H : Q → D) (hf : α → List (It × D) → List It) (o : α) (hs : List It) (i : ℕ)
    (hi : i ≤ hs.length)
    (hst : (hf o (C.chainFrom H [] ((hs.take i).flatMap S.items))).take (i + 1) = hs.take (i + 1)) :
    nxtOf S hf o (C.chainFrom H [] ((hs.take i).flatMap S.items)) = hs[i]? := by
  set L := hf o (C.chainFrom H [] ((hs.take i).flatMap S.items)) with hL
  have hfst : (C.chainFrom H [] ((hs.take i).flatMap S.items)).map Prod.fst = (hs.take i).flatMap S.items :=
    ChainEnc.chainFrom_nil_map_fst C H _
  have htk : L.take i = hs.take i := by
    have := congrArg (List.take i) hst
    rwa [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_succ i)] at this
  have hlen : i ≤ L.length := by
    have := congrArg List.length htk
    rw [List.length_take, List.length_take, Nat.min_eq_left hi] at this
    omega
  unfold nxtOf
  rw [← hL, hfst, ← htk, headIdx_eq S L i hlen, Option.bind_some]
  rcases Nat.lt_or_ge i hs.length with hlt | hge
  · have h1 : (L.take (i + 1))[i]? = (hs.take (i + 1))[i]? := by rw [hst]
    rwa [List.getElem?_take_of_lt (Nat.lt_succ_self i), List.getElem?_take_of_lt (Nat.lt_succ_self i)] at h1
  · have hie : i = hs.length := le_antisymm hi hge
    have hLs : L.take (hs.length + 1) = hs := by rw [← hie, hst, hie, List.take_of_length_le (by omega)]
    have hLl : L.length ≤ hs.length := by
      by_contra hc
      have := congrArg List.length hLs
      rw [List.length_take, Nat.min_eq_left (by omega)] at this
      omega
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **The adaptive heads of a prefix-stable head program are its heads**: `hs` has at most `n` heads and, for every
`i ≤ |hs|`, the program run on the chain of `hs`'s first `i` heads agrees with `hs` on its first `i + 1` heads. -/
theorem adaptHeads_of_stable (H : Q → D) (hf : α → List (It × D) → List It) (o : α) (hs : List It) (n : ℕ)
    (hl : hs.length ≤ n)
    (hst : ∀ i, i ≤ hs.length →
      (hf o (C.chainFrom H [] ((hs.take i).flatMap S.items))).take (i + 1) = hs.take (i + 1)) :
    adaptHeads C S H (nxtOf S hf) o n [] = hs := by
  refine adaptHeads_eq_nil C S H (nxtOf S hf) o hs n hl (fun i hi => ?_) (fun _ => ?_)
  · rw [nxtOf_at C S H hf o hs i hi.le (hst i hi.le), List.getElem?_eq_getElem hi]
  · have h := nxtOf_at C S H hf o hs hs.length le_rfl (hst _ le_rfl)
    rw [List.take_length] at h
    rw [h, List.getElem?_eq_none le_rfl]

/-- A head program that reads no digest is prefix-stable on its own output. -/
theorem stable_const (H : Q → D) (hs : List It) (o : α) :
    ∀ i, i ≤ hs.length →
      ((fun (_ : α) (_ : List (It × D)) => hs) o (C.chainFrom H [] ((hs.take i).flatMap S.items))).take (i + 1)
        = hs.take (i + 1) :=
  fun _ _ => rfl

end NxtDet

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.NxtDet

open ZK60.Sound ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.JTowerSound.Adapt

/-- The fixture's head program: the head `true`, then (once the chain carries a digest) a head equal to the first
digest: it READS a digest, as J's verifier reads its challenges. -/
def nvHf (_ : Unit) (τ : List (Bool × Bool)) : List Bool :=
  match τ with
  | [] => [true]
  | e :: _ => [true, e.2]

/-- The component's non-vacuity (gate convention): on `Adapt.lean`'s chain (one item per step) and the all-`false`
oracle, the digest-reading program `nvHf` is prefix-stable on `[true, false]` (its second head is the first head's
digest `false`), and the adaptive heads of `nxtOf nvHf` at `n = 3` are `[true, false]`; the list `[true, true]` is NOT
prefix-stable (at `i = 1` the program's second head is the digest `false`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ i, i ≤ [true, false].length →
    (nvHf () (nvC.chainFrom (fun _ => false) [] (([true, false].take i).flatMap nvS.items))).take (i + 1)
      = [true, false].take (i + 1)
  honestAccepts _ := adaptHeads nvC nvS (fun _ => false) (nxtOf nvS nvHf) () 3 [] = [true, false]
    ∧ (nvHf () (nvC.chainFrom (fun _ => false) [] (([true, true].take 1).flatMap nvS.items))).take 2
      ≠ [true, true].take 2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hst : ∀ i, i ≤ [true, false].length →
      (nvHf () (nvC.chainFrom (fun _ => false) [] (([true, false].take i).flatMap nvS.items))).take (i + 1)
        = [true, false].take (i + 1) := by
    intro i hi
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · simp at hi
  exact ⟨(), hst, adaptHeads_of_stable nvC nvS (fun _ => false) nvHf () [true, false] 3 (by decide) hst, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.NxtDet
