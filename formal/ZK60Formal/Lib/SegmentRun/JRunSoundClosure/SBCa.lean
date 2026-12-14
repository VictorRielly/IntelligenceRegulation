/-
Profile J v2 (D109), lane J7b, the census data `co` at `SBCo.J7CenOpW` (the coordinator's ruling of about 12:21Z),
part 4a: **the census window's prover and its chains** (`ArCen`, `fkCen`, `hAdvA`, `qaLater`, `hArCen`, `hqL`,
`chsCen`, `hchsCen`, `ℓCen`, `hℓCen`, `nVCen`, `hnVCen`).

The census window reads only the prover's frames: its prover is the frames prover itself.

* **`hAdvA_S`**: `advF A = (advF A).bind (fun o => OC.ret (id o))` (`ArCen := advF A`, `fkCen := id`);
* **`hArCen_S`**: `advF A` keeps the prover's budget (`qaLater := qa`, so `hqL` is `le_rfl`);
* **`chsS`**, **`hchsS`**: one chain per prover output, the window's root with its own heads (`hchsCen` by membership
  and `List.prefix_refl`);
* **`hdT`**, **`hdT_len`**: the heads cut to `n` items (so the chain lengths are bounded for `hℓCen` / `hnVCen`);
  **`hℓS`**, **`hnVS`**: the bounds at `ℓCen := nH`, `nVCen := nH + 1` from a per-output item bound `hhb`.

No premise carries a conclusion; no probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the cut heads of a three-element list at `n = 2` have length `2`;
failure control: they do not have length `3`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VLogF
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvJointA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunFS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBCa

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (ocBind_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC (bind_ret_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (fLen)

/-! ## 1. The window's prover -/

section Prover

variable {L : ℕ} {σ : Type}

/-- **`hAdvA` at the frames prover** (`ArCen := advF A`, `fkCen := id`). -/
theorem hAdvA_S (A : OC (QB L) Dig (σ × List (List UInt8))) :
    advF A = (advF A).bind (fun o => OC.ret (id o)) :=
  (ocBind_ret (advF A)).symm

/-- **`hArCen` at the frames prover**: it keeps the prover's budget. -/
theorem hArCen_S (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa) :
    (advF A).Bounded qa :=
  bind_ret_bounded hA (fun o => o.2)

end Prover

/-! ## 2. The chains: the window's root with its own heads -/

section Chains

variable {ι It α : Type}

/-- One chain per prover output: the root `c` with the heads `hd o`. -/
def chsS (c : ι) (hd : α → List It) (o : α) : List (ι × List It) := [(c, hd o)]

/-- **`hchsCen`**: the chain list holds the window's root with heads extending the window's heads. -/
theorem hchsS (c : ι) (hd : α → List It) (o : α) : ∃ h0, (c, h0) ∈ chsS c hd o ∧ hd o <+: h0 :=
  ⟨hd o, List.mem_singleton.mpr rfl, List.prefix_refl _⟩

/-- **`hℓCen`** from a per-output item bound. -/
theorem hℓS (S : Steps It) (c : ι) (hd : α → List It) (nH : ℕ)
    (hhb : ∀ o, ((hd o).flatMap S.items).length ≤ nH) :
    ∀ o, ∀ q ∈ chsS c hd o, (q.2.flatMap S.items).length ≤ nH := by
  intro o q hq
  rw [chsS, List.mem_singleton] at hq
  subst hq
  exact hhb o

/-- **`hnVCen`** from a per-output item bound: `fLen ≤ nH + 1`. -/
theorem hnVS (S : Steps It) (c : ι) (hd : α → List It) (nH : ℕ)
    (hhb : ∀ o, ((hd o).flatMap S.items).length ≤ nH) :
    ∀ o, fLen S (chsS c hd o) ≤ nH + 1 := by
  intro o
  simp only [fLen, chsS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact Nat.add_le_add_right (hhb o) 1

/-- Heads cut to `n` items. -/
def hdT (n : ℕ) (hd : α → List It) (o : α) : List It := (hd o).take n

theorem hdT_len (n : ℕ) (hd : α → List It) (o : α) : (hdT n hd o).length ≤ n := List.length_take_le _ _

end Chains

/-! ## Non-vacuity -/

/-- The cut heads of `[0, 1, 2]` at `n = 2` have length `2`; failure control: not `3`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2
  honestAccepts n := (hdT n (fun _ : Unit => [0, 1, 2]) ()).length = 2
    ∧ (hdT n (fun _ : Unit => [0, 1, 2]) ()).length ≠ 3

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBCa
