/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the census data, part 1: **a concrete census window `WdCen` on
J's joint later rungs, its one-chain listing, and the bound `hBle` (`BCen ≤ 2^25` units)**.

* **`potSk_le`**: a skeleton's potential `Σ n_k·ε_k` is at most `(Σ n_k)·c` when every `ε_k ≤ c`;
* **`vTotF_one_le`**: on a one-window family whose error is `csE … sk …`, the charge of a one-chain listing is at most
  `potSk sk` (`RepJ.vTotF_le_win` with `ChgPotJ.cW_le_pot`);
* **`ljCsF_rounds`**: J's later-rungs schedule (`LaterFamJ.ljCsF`) has `rowVars₂ + rowVars₃ + 8` rounds in all (W2 and
  W3 rungs `k + 3` each, split head `k + 2` and BAT `1`; BASE `2`, split `1 + 1`), whatever the log;
* `ljSk_eps`: every member's error is at most `εmax` when `ljCapL ≤ εmax` (`LaterPlug.ljSix_eps`);
* **`potSk_ljCsF_le`**: the schedule's potential is at most `(rowVars₂ + rowVars₃ + 8)·εmax`;
* **`wCenJ`** (`WdTwJ.wK2` at `ljCsF`, the census bundle's `IsLWinK2` shape, `wCenJ_is`), **`chsCenJ`** (one chain:
  the window's root and heads), `chsCenJ_heads` (the bundle's `hchsCen`), `chsCenJ_len` / `chsCenJ_fLen` (`hℓCen`
  at `nH`, `hnVCen` at `nH + 1`, from `hhbCen`), **`wCenJ_bnd`** (the bundle's `hBCen` at `BCen := bCenJ s2 s3 εmax`);
* **`hBle_J`**: at J's joint shapes (`rowVars` `6` and `5`: `19` rounds) and `εmax ≤ capLJ` units (the census
  bundle's `hεmax`), `bCenJ ≤ bLJ = 2^25` units: `19·831351 = 15795669 ≤ 33554432`.

Premises (public facts or the census bundle's own fields, none carrying a conclusion): `ljCapL … ≤ εmax` (`hcap`),
`εmax ≤ capLJ·uJ` (`hεmax`), the root start `st c = (kB, …)`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `19·capLJ ≤ bLJ` with `0 < 19·capLJ`; failure fixture `fxRounds_fail`:
`41` rounds at the cap exceed `2^25` units (the round count is load-bearing). The bound is not a new probability
bound: it sums the members' existing per-round errors.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdTwJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChgPotJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ConstJT
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterPlug
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterJointJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenWinJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF vTotF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs (csE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (vTotF_le_win)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgPotJ (potSk cW_le_pot)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (wK2 wK2_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (capLJ bLJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL ljSix_eps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ)
open scoped ENNReal

/-! ## 1. Potentials and one-chain listings -/

/-- **A skeleton's potential under a common cap**: `Σ n_k·ε_k ≤ (Σ n_k)·c`. -/
theorem potSk_le (sk : List CSk) (c : ℝ≥0∞) (h : ∀ k ∈ sk, k.ε ≤ c) :
    potSk sk ≤ (((sk.map (fun k => k.R.n)).sum : ℕ) : ℝ≥0∞) * c := by
  induction sk with
  | nil => simp [potSk]
  | cons k sk ih =>
    have hk := h k List.mem_cons_self
    have ih' := ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    unfold potSk at ih' ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact add_le_add (mul_le_mul_right hk _) ih'

section One

variable {ι It Q D α : Type} [Fintype D] [Nonempty D] [DecidableEq D]

/-- **A one-chain listing on a one-window `csE` family is charged at most the skeleton's potential.** -/
theorem vTotF_one_le (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins Unit ι It Q D α) (H : Q → D)
    (p : ι × List It) (Wr : UInt64 → ℕ) (sk : List CSk) (εmax : ℝ≥0∞) (toT : It → TItem)
    (he : ∀ τ it, Wd.e () τ it = csE Wr sk εmax toT τ it) :
    vTotF C S Wd H [] [p] ≤ potSk sk := by
  have h := vTotF_le_win C S Wd H [p] (fun _ => potSk sk) (fun w => by
    cases w
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact cW_le_pot C S Wd H () p Wr sk εmax toT he)
  simpa using h

end One

/-! ## 2. J's later-rungs schedule: rounds and potential -/

section Sched

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {L : ℕ} {γ : Type} (Adv : OC (QB L) Dig γ)
  (xVr : List (QB L × Dig) → Dig → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (xur : List (QB L × Dig) → Dig → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
  (xVn : List (QB L × Dig) → Dig → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (xun : List (QB L × Dig) → Dig → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
  (xDn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dDn : Fin (2 ^ sB.codeLog) → K)
  (xMn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)

/-- J's later-rungs schedule at the log `P`. -/
local notation "ljV" => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3
  b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn

/-- **The schedule's round counts**: W2 head and BAT, W3 head and BAT, BASE head and tail. -/
theorem ljCsF_ns (P : List (QB L × Dig)) :
    ((ljV P).map CSub.sk).map (fun k => k.R.n)
      = [s2.rowVars + 2, (s2.rowVars + 3) - (s2.rowVars + 2), s3.rowVars + 2, (s3.rowVars + 3) - (s3.rowVars + 2),
        1, 2 - 1] := rfl

/-- **The schedule has `rowVars₂ + rowVars₃ + 8` rounds in all**, whatever the log. -/
theorem ljCsF_rounds (P : List (QB L × Dig)) :
    (((ljV P).map CSub.sk).map (fun k => k.R.n)).sum = s2.rowVars + s3.rowVars + 8 := by
  rw [ljCsF_ns]
  simp only [List.sum_cons, List.sum_nil]
  omega

/-- **Every member's error is at most `εmax`** when the schedule's cap is. -/
theorem ljSk_eps (εmax : ℝ≥0∞) (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (P : List (QB L × Dig)) :
    ∀ k ∈ (ljV P).map CSub.sk, k.ε ≤ εmax := by
  intro k hk
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
  exact (ljSix_eps U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk _ nttLog _ eB hqB A eA aB
    hasMsgB labB _ relB aP hmP labP _ _ _ _ _ _ c hc).trans hcap

/-- The census charge allowance: `(rowVars₂ + rowVars₃ + 8)·εmax`. -/
noncomputable def bCenJ (s2 s3 : Shp) (εmax : ℝ≥0∞) : ℝ≥0∞ := ((s2.rowVars + s3.rowVars + 8 : ℕ) : ℝ≥0∞) * εmax

/-- **The schedule's potential is at most `bCenJ`.** -/
theorem potSk_ljCsF_le (εmax : ℝ≥0∞) (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (P : List (QB L × Dig)) :
    potSk ((ljV P).map CSub.sk) ≤ bCenJ s2 s3 εmax := by
  have h := potSk_le _ εmax
    (ljSk_eps U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
      eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn εmax hcap P)
  rwa [ljCsF_rounds] at h

/-! ## 3. The census window and its listing -/

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {α : Type} (c : ι) (kB : Option Dig) (εmax : ℝ≥0∞) (sHd : ℕ) (hd : α → List (ItF R Ks L))

/-- **The census window** (`WdCen`): the two-start keyed window of J's later-rungs schedule at root `c`. -/
noncomputable def wCenJ : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  wK2 c kB off Wf (fun P => ljV P) ((ljV []).map CSub.sk) εmax sHd (a2 - 1) hd

/-- **The census listing** (`chsCen`): one chain, the window's root and heads. -/
def chsCenJ (o : α) : List (ι × List (ItF R Ks L)) := [(c, hd o)]

/-- **The census window has the census bundle's shape** (`hwinCen`). -/
theorem wCenJ_is (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsLWinK2 R Ks st kB domain hL off Wf (fun P => ljV P) ((ljV []).map CSub.sk) εmax sHd (a2 - 1)
      (wCenJ U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA
        aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd hd)
      hd () :=
  wK2_is c kB off Wf _ _ εmax sHd (a2 - 1) hd st domain hL hc

/-- **The bundle's `hchsCen`.** -/
theorem chsCenJ_heads : ∀ o, ∃ h0,
    ((wCenJ U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA
      aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd
      hd).root (), h0) ∈ chsCenJ R Ks c hd o ∧
    (wCenJ U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA
      aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd
      hd).heads () o <+: h0 :=
  fun o => ⟨hd o, List.mem_singleton_self _, List.prefix_refl _⟩

/-- **The bundle's `hℓCen` at `ℓCen := nH`**, from the heads bound (`hhbCen`). -/
theorem chsCenJ_len (nH : ℕ) (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ nH) :
    ∀ o, ∀ q ∈ chsCenJ R Ks c hd o, (q.2.flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ nH := by
  intro o q hq
  rw [chsCenJ, List.mem_singleton] at hq
  subst hq
  exact hhb o

/-- **The bundle's `hnVCen` at `nVCen := nH + 1`.** -/
theorem chsCenJ_fLen (nH : ℕ) (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ nH) :
    ∀ o, RunFS.fLen (stepsF R Ks L off Wf hW hW64) (chsCenJ R Ks c hd o) ≤ nH + 1 := by
  intro o
  simp only [RunFS.fLen, chsCenJ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have := hhb o
  omega

/-- **The bundle's `hBCen` at `BCen := bCenJ s2 s3 εmax`.** -/
theorem wCenJ_bnd (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) :
    ∀ (G : QB L → Dig) o, vTotF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wCenJ U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA
        aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd hd)
      G [] (chsCenJ R Ks c hd o) ≤ bCenJ s2 s3 εmax := by
  intro G o
  exact (vTotF_one_le (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) _ G (c, hd o) Wf
    ((ljV []).map CSub.sk) εmax _ (fun _ _ => rfl)).trans
    (potSk_ljCsF_le U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB
      hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn εmax hcap [])

end Sched

/-! ## 4. `hBle` at J's joint shapes -/

theorem jointRounds : s2J.rowVars + s3J.rowVars + 8 = 19 := by decide

/-- **`hBle` AT J**: `bCenJ s2J s3J εmax ≤ 2^25` units when `εmax ≤ capLJ` units (`19·831351 = 15795669`). -/
theorem hBle_J (εmax : ℝ≥0∞) (hε : εmax ≤ ((capLJ : ℕ) : ℝ≥0∞) * uJ) :
    bCenJ s2J s3J εmax ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ := by
  unfold bCenJ
  rw [jointRounds]
  calc ((19 : ℕ) : ℝ≥0∞) * εmax ≤ ((19 : ℕ) : ℝ≥0∞) * (((capLJ : ℕ) : ℝ≥0∞) * uJ) := mul_le_mul_right hε _
    _ = ((19 * capLJ : ℕ) : ℝ≥0∞) * uJ := by rw [Nat.cast_mul, mul_assoc]
    _ ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ := mul_le_mul_left (Nat.cast_le.2 (by norm_num [capLJ, bLJ])) _

/-! ## Non-vacuity -/

/-- `19` rounds at the cap fit `2^25` units with room, and the allowance is positive. -/
theorem fxRounds : 19 * capLJ ≤ bLJ ∧ 0 < 19 * capLJ := by norm_num [capLJ, bLJ]

/-- **Failure fixture**: `41` rounds at the cap exceed `2^25` units (the round count is load-bearing). -/
theorem fxRounds_fail : ¬ (41 * capLJ ≤ bLJ) := by norm_num [capLJ, bLJ]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 19 * capLJ ≤ bLJ ∧ 0 < 19 * capLJ
  honestAccepts _ := ¬ (41 * capLJ ≤ bLJ)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxRounds, fxRounds_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenWinJ
