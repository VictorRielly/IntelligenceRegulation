/-
D102 step 7, lane J7 closure, item 3 (the verifier's charge `Bv` of the final assembly): **a listed chain whose items
are a prefix of an EARLIER listed chain's on the same root is charged nothing**, so the windows' listing `chs` adds
nothing to `Bv` once each of its chains is an item prefix of a chain of the replay listing `rep`.

* `vSumFrom_pfx_zero`: a chain hashed from `τ` with every step's charge `0` whenever `τ`'s items followed by the step's
  item are a prefix of a fixed list `P`, and `τ`'s items followed by the chain's items a prefix of `P`, is charged `0`;
* `eR_pfx_zero`: `RunFS.eR` vanishes on every step of a chain whose items are a prefix of an earlier listed chain's on
  the same root (the repeat rule);
* **`vTotF_pfx_zero`**: a listing every chain of which is such a prefix of a chain in `prev` is charged `0`;
* **`vTotF_pfx`**: `vTotF … [] (l₁ ++ l₂) = vTotF … [] l₁` when every chain of `l₂` is an item prefix of a chain of
  `l₁` on the same root;
* **`hB_pfx`**: `FinJ4.jrun_JH4`'s `hB` at `Bv := BR` from a bound `BR` on the replay listing's own charge and the
  prefix premise for the windows' listing: the windows' chains then cost nothing beyond the replay's.

Why (item 3 of this lane's plan; the coordinator's 12:17:22Z ruling (4)): `CBFor2.bv_le` gives `Bv = (nR + nV)·εmax`,
which charges EVERY item of every listed chain `εmax`; the true charge is per window and per sub-protocol round
(`WinCs.csE`). The prefix route keeps the true charge: `Bv` is the replay listing's charge, whose run chain is charged
once. No premise carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `ForestJ.fxForest` with a one-window family charging `1` per step,
the one-item chain listed twice is charged `1` (`fxBv_dup`, through `vTotF_pfx`); failure fixture `fxBv_one`: listed
once it is charged `1`, not `0`, so without an earlier prefix chain the charge is paid. No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChgJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VPos
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BvJ

open ZK60.Sound
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins eF eR vTotF ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (vTotF_append)
open scoped ENNReal

section Pfx

variable {W ι It Q D α : Type} [Fintype W]

/-- A chain hashed from `τ` is charged `0` when every step whose items so far are a prefix of `P` is charged `0` and
the chain stays inside `P`. -/
theorem vSumFrom_pfx_zero (C : ChainEnc It Q D) (e : List (It × D) → It → ℝ≥0∞) (H : Q → D) (P : List It)
    (he : ∀ τ it, τ.map Prod.fst ++ [it] <+: P → e τ it = 0) :
    ∀ (its : List It) (τ : List (It × D)), τ.map Prod.fst ++ its <+: P → C.vSumFrom e H τ its = 0
  | [], _, _ => rfl
  | it :: its, τ, h => by
    rw [ChainEnc.vSumFrom]
    have h1 : τ.map Prod.fst ++ [it] <+: P :=
      List.IsPrefix.trans ⟨its, by rw [List.append_assoc, List.singleton_append]⟩ h
    have h2 : (τ ++ [(it, H (C.link (C.lastD H τ) it))]).map Prod.fst ++ its <+: P := by
      rw [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
      exact h
    rw [he τ it h1, vSumFrom_pfx_zero C e H P he its _ h2, zero_add]

/-- **The repeat rule**: a step of a chain whose items are a prefix of an earlier listed chain's on the same root is
charged `0`. -/
theorem eR_pfx_zero (S : Steps It) (Wd : Wins W ι It Q D α) (prev : List (ι × List It)) (p : ι × List It)
    (hp : ∃ q ∈ prev, q.1 = p.1 ∧ p.2.flatMap S.items <+: q.2.flatMap S.items) (τ : List (It × D)) (it : It)
    (h : τ.map Prod.fst ++ [it] <+: p.2.flatMap S.items) : eR S Wd prev p.1 τ it = 0 := by
  obtain ⟨q, hq, hq1, hq2⟩ := hp
  unfold eR
  split_ifs with hc
  · rfl
  · exact absurd ⟨q, hq, hq1, h.trans hq2⟩ hc

/-- **A listing whose every chain is an item prefix of an earlier listed chain on the same root is charged `0`.** -/
theorem vTotF_pfx_zero (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D) :
    ∀ (l prev : List (ι × List It)),
      (∀ p ∈ l, ∃ q ∈ prev, q.1 = p.1 ∧ p.2.flatMap S.items <+: q.2.flatMap S.items) → vTotF C S Wd H prev l = 0
  | [], _, _ => rfl
  | p :: rest, prev, h => by
    rw [vTotF]
    have hp := h p List.mem_cons_self
    have h0 : (C.toEnc p.1).vSumFrom (eR S Wd prev p.1) H [] (p.2.flatMap S.items) = 0 :=
      vSumFrom_pfx_zero (C.toEnc p.1) (eR S Wd prev p.1) H (p.2.flatMap S.items)
        (fun τ it hτ => eR_pfx_zero S Wd prev p hp τ it hτ) _ [] (by simp)
    have hr : vTotF C S Wd H (prev ++ [p]) rest = 0 := by
      refine vTotF_pfx_zero C S Wd H rest (prev ++ [p]) (fun p' hp' => ?_)
      obtain ⟨q, hq, hq1, hq2⟩ := h p' (List.mem_cons_of_mem _ hp')
      exact ⟨q, List.mem_append_left _ hq, hq1, hq2⟩
    rw [h0, hr, zero_add]

/-- **The second listing costs nothing** when each of its chains is an item prefix of a chain of the first on the same
root. -/
theorem vTotF_pfx (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α) (H : Q → D)
    (l₁ l₂ : List (ι × List It))
    (h : ∀ p ∈ l₂, ∃ q ∈ l₁, q.1 = p.1 ∧ p.2.flatMap S.items <+: q.2.flatMap S.items) :
    vTotF C S Wd H [] (l₁ ++ l₂) = vTotF C S Wd H [] l₁ := by
  rw [vTotF_append, List.nil_append, vTotF_pfx_zero C S Wd H l₂ l₁ h, add_zero]

/-- **`hB` from the replay listing's own charge**: if every chain the windows list is an item prefix of a chain of the
replay listing on the same root, the total charge is the replay listing's, so any bound `BR` on that is `Bv`. -/
theorem hB_pfx (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins W ι It Q D α)
    (rep : (Q → D) → List (ι × List It)) (chs : α → List (ι × List It)) (o : (Q → D) → α) (BR : ℝ≥0∞)
    (hpfx : ∀ G, ∀ p ∈ chs (o G), ∃ q ∈ rep G, q.1 = p.1 ∧ p.2.flatMap S.items <+: q.2.flatMap S.items)
    (hBR : ∀ G, vTotF C S Wd G [] (rep G) ≤ BR) :
    ∀ G, vTotF C S Wd G [] (rep G ++ chs (o G)) ≤ BR := fun G => by
  rw [vTotF_pfx C S Wd G (rep G) (chs (o G)) (hpfx G)]
  exact hBR G

end Pfx

/-! ## Non-vacuity -/

section NonVac

open ZK60 ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF fxForest)
open ZK60.Lib (oneSteps oneSteps_items)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (fxItV)

/-- The fixture's window family: one window on the fixture forest's root, every step in it, charged `1`. -/
def fxWdB : Wins Unit Unit (ItF (fun _ => false) (· = none) 64) (QB 64) Dig Unit where
  root _ := ()
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ _ _ := 1

/-- **Failure fixture**: the one-item chain listed once is charged `1`, not `0`: without an earlier prefix chain the
charge is paid. -/
theorem fxBv_one (H : QB 64 → Dig) : vTotF fxForest (oneSteps _) fxWdB H [] [((), [fxItV])] = 1 := by
  classical
  rw [vTotF, vTotF, List.flatMap_cons, List.flatMap_nil, List.append_nil, oneSteps_items, ChainEnc.vSumFrom,
    ChainEnc.vSumFrom, add_zero, add_zero]
  simp [eR, eF, fxWdB]

/-- **Witness**: listed twice, it is charged `1` (`vTotF_pfx`: the second listing is a prefix of the first). -/
theorem fxBv_dup (H : QB 64 → Dig) :
    vTotF fxForest (oneSteps _) fxWdB H [] ([((), [fxItV])] ++ [((), [fxItV])]) = 1 := by
  rw [vTotF_pfx fxForest (oneSteps _) fxWdB H _ _
    (fun p hp => ⟨p, by simpa using hp, rfl, List.prefix_refl _⟩)]
  exact fxBv_one H

/-- The component's non-vacuity (gate convention): the duplicate listing costs what the single one does
(`fxBv_dup`), and the single listing's charge is not `0` (`fxBv_one`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 64 → Dig
  premises _ := True
  honestAccepts H :=
    vTotF fxForest (oneSteps _) fxWdB H [] ([((), [fxItV])] ++ [((), [fxItV])]) = 1
      ∧ vTotF fxForest (oneSteps _) fxWdB H [] [((), [fxItV])] ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, trivial, fxBv_dup _, by rw [fxBv_one]; exact one_ne_zero⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BvJ
