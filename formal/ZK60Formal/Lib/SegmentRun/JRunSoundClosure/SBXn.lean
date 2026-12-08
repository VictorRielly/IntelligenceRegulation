/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): **the draws-free census
first-rung statement reader** for the later chain at a reader `xF` (`SBXj`, `SBXk`, `SBXl`).

The joint bind's draws are made on the outer transcript (`bindJoint`), so the tower's header carries no bind round
(`SBCx`); its first-rung statement is the header before the bind window, and the bind's weighted terms are read from
the prover's LOG by the claim terms (`SBLr.tsRdS`):

* **`childXH a₁ W hdr`**: `some (hdr.take a₁, 0)` when the header's first `a₁` entries are whole steps, else `none`;
  `childXH_take` (at a window `a₁ ≤ a` the statement at `hdr.take a` is the one at `hdr`);
* **`tsLC A C sJ pA`**: the census claim terms at a log, `SBLr.tsRdS` at the statement's header (`[]` without one);
* **`tsFrozenG_census`**: `SBXj.TsFrozenG` at `childXH a₁` and `tsLC` for every anchor position `pA < a₁`
  (`SBLr.tsRdS_frozen`): the frozen-terms premise of `SBXl.hLaterJ_ASLG` holds with no further premise.

No premise carries a conclusion. No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on a whole-step header the reader returns the header's first `a₁`
entries; failure control: on a header ending inside a squeeze step (`tRem ≠ some 0`) it returns `none`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXj
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J Ks_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLr (tsRdS tsRdS_frozen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj (TsFrozenG)

/-! ## 1. The reader -/

section Rd

variable {K Qc : Type} [Zero K]

/-- **The draws-free first-rung statement**: the header's first `a₁` entries (whole steps), zero draws. -/
def childXH (a₁ : ℕ) (W : UInt64 → ℕ) (hdr : List (TItem × Dig)) : Option (List (TItem × Dig) × (Qc → K)) :=
  if tRem W (hdr.take a₁) = some 0 then some (hdr.take a₁, fun _ => 0) else none

/-- At a window `a₁ ≤ a` the statement of `hdr.take a` is the statement of `hdr`. -/
theorem childXH_take (a₁ a : ℕ) (W : UInt64 → ℕ) (hdr : List (TItem × Dig)) (ha : a₁ ≤ a) :
    childXH (K := K) (Qc := Qc) a₁ W (hdr.take a) = childXH a₁ W hdr := by
  unfold childXH
  rw [List.take_take, Nat.min_eq_left ha]

/-- **The statement on a whole-step header**: `some (hdr.take a₁, 0)`. -/
theorem childXH_some (a₁ : ℕ) (W : UInt64 → ℕ) (hdr : List (TItem × Dig)) (ht : tRem W (hdr.take a₁) = some 0) :
    childXH (K := K) (Qc := Qc) a₁ W hdr = some (hdr.take a₁, fun _ => 0) := by
  unfold childXH
  rw [if_pos ht]

/-- A returned statement is the header's first `a₁` entries. -/
theorem childXH_fst {a₁ : ℕ} {W : UInt64 → ℕ} {hdr : List (TItem × Dig)} {xθ : List (TItem × Dig) × (Qc → K)}
    (h : childXH a₁ W hdr = some xθ) : xθ.1 = hdr.take a₁ := by
  unfold childXH at h
  split_ifs at h
  cases h
  rfl

end Rd

/-! ## 2. The census claim terms and their freezing -/

section Ts

variable {L : ℕ} {ι : Type} {K Qc : Type}

/-- **The census claim terms at a log**: the census reader `SBLr.tsRdS` at the statement's header. -/
def tsLC {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp) (pA : ℕ)
    (P : List (QB L × Dig)) (xθ : List (TItem × Dig) × (Qc → K)) : List WTerm :=
  (tsRdS A C sJ pA P xθ.1).getD []

variable [Field K] [Fintype K] [DecidableEq K]

/-- **THE CENSUS TERMS ARE FROZEN** at the draws-free reader `childXH a₁`, for every anchor position `pA < a₁`. -/
theorem tsFrozenG_census {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp)
    (pA a₁ : ℕ) (hp : pA < a₁) (Wc : UInt64 → ℕ) {ι' : Type} (st : ι' → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) :
    TsFrozenG (K := K) (Qc := Qc) (xF := childXH a₁ Wc) (tsLC A C sJ pA) Wf R_J Ks_J off st hinj hst hW hW64 a₁ := by
  intro c H P P' τ qs hc hq hpre Lr hLr hlen X xθ hX hx
  have hXe : X = Lr.take X.length := List.prefix_iff_eq_take.mp hX
  have h1 : xθ.1 = Lr.take (min a₁ X.length) := by
    rw [childXH_fst hx]
    nth_rewrite 1 [hXe]
    rw [List.take_take]
  have hfr := tsRdS_frozen A C sJ pA a₁ hp st hinj hst off Wf hW hW64 c H P P' τ qs hc hq hpre Lr hLr hlen
    (min a₁ X.length)
  show (tsRdS A C sJ pA P' xθ.1).getD [] = (tsRdS A C sJ pA P xθ.1).getD []
  rw [h1, hfr]

end Ts

/-! ## Non-vacuity -/

/-- The fixture headers: an absorb (a whole step); an absorb then a squeeze of a width-2 step (unfinished). -/
def sbxnHdr : List (TItem × Dig) := [(.absorb [1] [7], zeroDig)]

def sbxnHdr2 : List (TItem × Dig) := [(.absorb [1] [7], zeroDig), (.squeeze 0, zeroDig)]

/-- **On a whole-step header the reader returns its first `a₁` entries; on an unfinished step it returns `none`.** -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises a₁ := a₁ = 1
  honestAccepts a₁ :=
    (childXH (K := ℚ) (Qc := Unit) a₁ (fun _ => 1) sbxnHdr).map Prod.fst = some sbxnHdr
    ∧ childXH (K := ℚ) (Qc := Unit) (a₁ + 1) (fun _ => 2) sbxnHdr2 = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn
