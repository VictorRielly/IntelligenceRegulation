/-
D102 step 7, J7 closure B (item 3 of session 6, the coordinator's notes on the fixtures): **instance witnesses for the
bounded run-rule windows and joint witnesses for the `CBKind` / `CBKindJ` / `CBWd` premises**.

* `bWd` / `bUWd`: the one-window families whose fields are exactly `CBBRB.IsBWinRB`'s / `CBBURB.IsBUWinRB`'s data
  equations at a root `c`; **`bWd_is`**, **`bUWd_is`**: they ARE instances whenever `st c` is the key's start (at J:
  every forest root `ForestJ.forestJ_start`); failure fixtures **`bWd_root_fail`** / **`bUWd_root_fail`**: at a root
  with another start they are not (the root field is load-bearing);
* **`fxOK_bRB`**, **`fxOK_bURB`**: `CBWd.winOK_bRB` / `winOK_bURB` with EVERY premise instantiated together (empty
  schedules: `hsk`, `hR`, `hε`, `hrel`, `hwin` vacuous, `hstab0` by `allSt_nil`; `hoff` at `off := fun _ => o`; the
  window from `bWd_is` / `bUWd_is`), so the per-window facts are jointly inhabited at a bounded window;
* **`fxJ_kind`**: the structural premises of `CBKind.cbM_ev` / `cbDef_ev` / `cbLk_ev` / `cbSc_ev` and `CBKindJ`'s
  covers together: the window (`bWd_is`), `hoff` (`rfl`), and at every oracle the run prover's output and log
  (`hrun`, `hlog`, from `CBKind.cbRet_run` / `cbRet_log` at `(bi k).A := Ap.bind (ret ∘ f)`); the union kinds
  (Rel, IO) likewise with `bUWd_is` (**`fxJ_kindU`**). The remaining premises of those theorems are the event's own
  hypotheses (`hok`, `hsh`, `hnr`, `hE`), met exactly when the event fires.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty schedules' stability (`allSt_nil`) at `Unit` digests; failure
fixture `fx_root_fail`: `Option` roots with different keys differ, so `bWd_root_fail` applies. No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBWd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CBFix

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.J.Blk
open ZK60.B6b.TowerExec (NIt NItB nestEncB rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (csInB IsBWinRB headsRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind (cbRet_run cbRet_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK winOK_bRB winOK_bURB)
open scoped ENNReal

/-- **Empty schedules are stable**: no sub-state to read. -/
theorem allSt_nil {D : Type} (W : UInt64 → ℕ) (τ τ' : List (TItem × D)) :
    allSt W ([] : List (CSub D)) τ ↔ allSt W ([] : List (CSub D)) τ' :=
  ⟨fun _ _ _ h => absurd h (by simp), fun _ _ _ h => absurd h (by simp)⟩

section Inst

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH sI eI : ℕ)
variable {ι α : Type} (c : ι) (εmax : ℝ≥0∞) (f : α → JOut)

/-- **The bounded block window's data at root `c`** (one window). -/
noncomputable def bWd (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) :
    Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csInB sI eI
  St _ := gSt (RlF R Ks L kB) sI (fun x => Wf (x + o)) cs (toTF R Ks L off o)
  s _ := sH
  heads _ := fun a => headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f a)
  e _ := csE (fun x => Wf (x + o)) sk εmax (toTF R Ks L off o)

/-- **The bounded union window's data at root `c`** (one window, `n` schedules). -/
noncomputable def bUWd (n : ℕ) (cs : ℕ → List (QB L × Dig) → List (CSub Dig)) (sk : ℕ → List CSk) :
    Wins Unit ι (ItF R Ks L) (QB L) Dig α where
  root _ := c
  inW _ := csInB sI eI
  St _ := fun P τ => ∃ i < n, gSt (RlF R Ks L kB) sI (fun x => Wf (x + o)) (cs i) (toTF R Ks L off o) P τ
  s _ := sH
  heads _ := fun a => headsRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI (f a)
  e _ := fun τ it => ∑ i ∈ Finset.range n, csE (fun x => Wf (x + o)) (sk i) εmax (toTF R Ks L off o) τ it

variable (st : ι → QB L) (domain : List UInt8) (hL : (startMsg domain).length ≤ L)

/-- **`IsBWinRB` instance witness.** -/
theorem bWd_is (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (cs : List (QB L × Dig) → List (CSub Dig)) (sk : List CSk) :
    IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax
      (bWd R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI c εmax f cs sk) f () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

/-- **`IsBUWinRB` instance witness.** -/
theorem bUWd_is (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (n : ℕ) (cs : ℕ → List (QB L × Dig) → List (CSub Dig))
    (sk : ℕ → List CSk) :
    IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax
      (bUWd R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI c εmax f n cs sk) f () :=
  ⟨hc, rfl, rfl, rfl, rfl, rfl⟩

/-- **Failure fixture for the block window**: at a root with another start it is not an instance. -/
theorem bWd_root_fail (hne : st c ≠ (kB, ⟨startMsg domain, hL⟩)) (cs : List (QB L × Dig) → List (CSub Dig))
    (sk : List CSk) :
    ¬ IsBWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax
      (bWd R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI c εmax f cs sk) f () :=
  fun h => hne h.root_eq

/-- **Failure fixture for the union window**. -/
theorem bUWd_root_fail (hne : st c ≠ (kB, ⟨startMsg domain, hL⟩)) (n : ℕ)
    (cs : ℕ → List (QB L × Dig) → List (CSub Dig)) (sk : ℕ → List CSk) :
    ¬ IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax
      (bUWd R Ks pr kB hk off o Wf hW hW64 Zh sH sI eI c εmax f n cs sk) f () :=
  fun h => hne h.root_eq

/-- **`winOK_bRB` with every premise instantiated together** (empty schedules, `off := fun _ => o`). -/
theorem fxOK_bRB (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hs : decodeLink (startMsg domain) = none) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L (fun _ => o) Wf hW hW64)
      (bWd R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI c εmax f (fun _ => []) []) εmax eI () :=
  winOK_bRB (hs := hs) hinj hst (fun _ => rfl) (fun _ _ h => absurd h List.not_mem_nil)
    (fun _ _ h => absurd h List.not_mem_nil) (fun _ _ h => absurd h List.not_mem_nil) rfl
    (fun _ _ h => absurd h List.not_mem_nil) (fun _ _ _ _ _ _ _ _ _ _ _ => allSt_nil _ _ _)
    (bWd_is R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI c εmax f st domain hL hc _ _)

/-- **`winOK_bURB` with every premise instantiated together** (empty schedules, `off := fun _ => o`). -/
theorem fxOK_bURB (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hs : decodeLink (startMsg domain) = none) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (n : ℕ) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L (fun _ => o) Wf hW hW64)
      (bUWd R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI c εmax f n (fun _ _ => []) (fun _ => []))
      ((n : ℝ≥0∞) * εmax) eI () :=
  winOK_bURB (hs := hs) hinj hst (fun _ _ _ => rfl) (fun _ _ _ _ h => absurd h List.not_mem_nil)
    (fun _ _ _ _ h => absurd h List.not_mem_nil) (fun _ _ _ _ h => absurd h List.not_mem_nil) rfl
    (fun _ _ _ _ h => absurd h List.not_mem_nil) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => allSt_nil _ _ _)
    (bUWd_is R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI c εmax f st domain hL hc n _ _)

/-- **The block kinds' structural premises together** (`CBKind`'s event theorems, `CBKindJ`'s covers): the window,
`hoff`, and at every oracle the run prover `Ap.bind (ret ∘ f)`'s output and log (`hrun`, `hlog`). -/
theorem fxJ_kind (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (cs : List (QB L × Dig) → List (CSub Dig))
    (sk : List CSk) (Ap : OC (QB L) Dig α) :
    IsBWinRB R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI st domain hL cs sk εmax
        (bWd R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI c εmax f cs sk) f ()
      ∧ (fun _ : Option Dig => o) kB = o
      ∧ ∀ G : QB L → Dig, (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G)
        ∧ ((Ap.bind (fun a => OC.ret (f a))).runLog G).2 = (Ap.runLog G).2 :=
  ⟨bWd_is R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI c εmax f st domain hL hc cs sk, rfl,
    fun G => ⟨cbRet_run Ap f G, cbRet_log Ap f G⟩⟩

/-- **The union kinds' structural premises together** (Rel, IO). -/
theorem fxJ_kindU (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (n : ℕ) (cs : ℕ → List (QB L × Dig) → List (CSub Dig))
    (sk : ℕ → List CSk) (Ap : OC (QB L) Dig α) :
    IsBUWinRB R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI st domain hL n cs sk εmax
        (bUWd R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI c εmax f n cs sk) f ()
      ∧ (fun _ : Option Dig => o) kB = o
      ∧ ∀ G : QB L → Dig, (Ap.bind (fun a => OC.ret (f a))).run G = f (Ap.run G)
        ∧ ((Ap.bind (fun a => OC.ret (f a))).runLog G).2 = (Ap.runLog G).2 :=
  ⟨bUWd_is R Ks pr kB hk (fun _ => o) o Wf hW hW64 Zh sH sI eI c εmax f st domain hL hc n cs sk, rfl,
    fun G => ⟨cbRet_run Ap f G, cbRet_log Ap f G⟩⟩

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- The empty schedules' stability at `Unit` digests. -/
theorem fx_allSt (τ τ' : List (TItem × Unit)) :
    allSt (fun _ => 1) ([] : List (CSub Unit)) τ ↔ allSt (fun _ => 1) ([] : List (CSub Unit)) τ' :=
  allSt_nil _ τ τ'

/-- **Failure fixture**: roots with different keys differ, so `bWd_root_fail`'s premise is met there. -/
theorem fx_root_fail : ((none : Option Unit), (0 : ℕ)) ≠ (some (), 0) := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ τ τ' : List (TItem × Unit),
    allSt (fun _ => 1) ([] : List (CSub Unit)) τ ↔ allSt (fun _ => 1) ([] : List (CSub Unit)) τ'
  honestAccepts _ := ((none : Option Unit), (0 : ℕ)) ≠ (some (), 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fx_allSt, fx_root_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CBFix
