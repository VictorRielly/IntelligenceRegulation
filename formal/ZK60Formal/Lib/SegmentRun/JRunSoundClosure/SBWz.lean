/-
Profile J v2 (D109), lane J7b, the census data `co` at S (`SBCz.J7CenOpZ`), the census window's combinatorics that do
not depend on its heads (ruling (a) on FINDING J7b-hd1: the heads will be the guarded lifted step heads of the census
replay's recorded operations; everything here is generic in the heads `hd`).

* **`ljZ_ns`**, **`ljZ_rounds`**: the log-read later-rungs schedule `SBXj.ljCsFLG` has the round counts of
  `LaterFamJ.ljCsF` (`rowVars₂ + rowVars₃ + 8` in all, whatever the log);
* **`ljZ_eps`**, **`potSk_ljZ_le`**: every member's error is at most `εmax` when the schedule's cap is, so the
  skeleton's potential is at most `CenWinJ.bCenJ s2 s3 εmax`;
* **`wCenZ`** (the census window: `WdTwJ.wK2` at `ljCsFLG`, skeleton the schedule's at the empty log, entry start
  `a2 - 1`), **`wCenZ_is`** (`IsLWinK2`, the bundle's `hwinCen` shape), **`wCenZ_heads`** (`hchsCen` at the one-chain
  listing `CenWinJ.chsCenJ`; `hℓCen`, `hnVCen` are `CenWinJ.chsCenJ_len` / `chsCenJ_fLen`);
* **`sum_le_len`**, **`wCenZ_bndL`**: the charge of ANY listing `l` is at most `|l|·bCenJ`; **`wCenZ_bnd`** (one
  chain: the bundle's `hBCen` at `BCen := bCenJ s2 s3 εmax`) and **`wCenZ_bnd2`** (two chains: the census chain listed
  as a replay chain AND as the window's chain, ruling (a));
* **`hBle2_J`**: at J's joint shapes and `εmax ≤ capLJ` units, `2·bCenJ ≤ bLJ = 2^25` units (`38·831351 =
  31,591,338 ≤ 33,554,432`), so the doubled listing keeps the census slot and the constant;
* **`hnV62_of`**: `nH + 1 ≤ 2^62` from `nH < 2^62` (the bundle's `hnV62` at `nVCen := nH + 1`).

Premises (public facts, none carrying a conclusion): `ljCapL … ≤ εmax` (`hcap`; at J `LaterCodeJ.hcapJ`), the root
start `st c = (kB, …)` (at the census `rfl` at `SBNs.stC`), `εmax ≤ capLJ·uJ`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `2·19·capLJ ≤ bLJ` with a positive allowance; failure fixture: three
listings (`57·capLJ`) exceed `2^25` units, so the doubling is load-bearing and tight. The bounds sum the members'
existing per-round errors; no new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXj
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenWinJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBWz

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenWinJ (potSk_le bCenJ chsCenJ jointRounds)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXj (ljCsFLG)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL ljSix_eps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ)
open scoped ENNReal

/-! ## 1. A listing's charge under a common per-chain bound -/

/-- **A sum of at most `c` each is at most `|l|·c`.** -/
theorem sum_le_len {β : Type} (l : List β) (f : β → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ (l.length : ℝ≥0∞) * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h x List.mem_cons_self)

/-! ## 2. The log-read schedule: rounds, errors, potential -/

section Sched

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable {L : ℕ} (xF : List (TItem × Dig) → Option (SxF × (Qc → K))) (J0 : JFirst K μ ν Qc M₁ M₂ SxF Q)
  (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsL : List (QB L × Dig) → SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {γ : Type} (Adv : OC (QB L) Dig γ)
  (xVr : List (QB L × Dig) → Dig → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (xur : List (QB L × Dig) → Dig → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
  (xVn : List (QB L × Dig) → Dig → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (xun : List (QB L × Dig) → Dig → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
  (xDn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dDn : Fin (2 ^ sB.codeLog) → K)
  (xMn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)

/-- The log-read schedule at the log `P`. -/
local notation "ljZ" => ljCsFLG (xF := xF) U hbij J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2
  B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn
  dMn

/-- **The log-read schedule's round counts**: W2 head and BAT, W3 head and BAT, BASE head and tail. -/
theorem ljZ_ns (P : List (QB L × Dig)) :
    ((ljZ P).map CSub.sk).map (fun k => k.R.n)
      = [s2.rowVars + 2, (s2.rowVars + 3) - (s2.rowVars + 2), s3.rowVars + 2, (s3.rowVars + 3) - (s3.rowVars + 2),
        1, 2 - 1] := rfl

/-- **`rowVars₂ + rowVars₃ + 8` rounds in all**, whatever the log. -/
theorem ljZ_rounds (P : List (QB L × Dig)) :
    (((ljZ P).map CSub.sk).map (fun k => k.R.n)).sum = s2.rowVars + s3.rowVars + 8 := by
  rw [ljZ_ns]
  simp only [List.sum_cons, List.sum_nil]
  omega

/-- **Every member's error is at most `εmax`** when the schedule's cap is. -/
theorem ljZ_eps (εmax : ℝ≥0∞) (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (P : List (QB L × Dig)) :
    ∀ k ∈ (ljZ P).map CSub.sk, k.ε ≤ εmax := by
  intro k hk
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
  unfold ljCsFLG SBXd.ljCsFG at hc
  exact (ljSix_eps U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk _ nttLog _ eB hqB A eA aB
    hasMsgB labB _ relB aP hmP labP _ _ _ _ _ _ c hc).trans hcap

/-- **The skeleton's potential is at most `bCenJ s2 s3 εmax`.** -/
theorem potSk_ljZ_le (εmax : ℝ≥0∞) (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (P : List (QB L × Dig)) :
    potSk ((ljZ P).map CSub.sk) ≤ bCenJ s2 s3 εmax := by
  have h := potSk_le _ εmax
    (ljZ_eps U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB
      A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn εmax hcap P)
  rwa [ljZ_rounds] at h

/-! ## 3. The census window and its listings -/

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {α : Type} (c : ι) (kB : Option Dig) (εmax : ℝ≥0∞) (sHd : ℕ) (hd : α → List (ItF R Ks L))

/-- **The census window** (`WdCen`): the two-start keyed window of the log-read schedule at root `c`. -/
noncomputable def wCenZ : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  wK2 c kB off Wf (fun P => ljZ P) ((ljZ []).map CSub.sk) εmax sHd (a2 - 1) hd

/-- **The census window has the bundle's `hwinCen` shape.** -/
theorem wCenZ_is (domain : List UInt8) (hL : (startMsg domain).length ≤ L)
    (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsLWinK2 R Ks st kB domain hL off Wf (fun P => ljZ P) ((ljZ []).map CSub.sk) εmax sHd (a2 - 1)
      (wCenZ U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB
        A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax
        sHd hd)
      hd () :=
  wK2_is c kB off Wf _ _ εmax sHd (a2 - 1) hd st domain hL hc

/-- **The bundle's `hchsCen`** at the one-chain listing. -/
theorem wCenZ_heads : ∀ o, ∃ h0,
    ((wCenZ U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
      eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd
      hd).root (), h0) ∈ chsCenJ R Ks c hd o ∧
    (wCenZ U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
      eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd
      hd).heads () o <+: h0 :=
  fun o => ⟨hd o, List.mem_singleton_self _, List.prefix_refl _⟩

/-- **The charge of ANY listing is at most `|l|·bCenJ`.** -/
theorem wCenZ_bndL (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (G : QB L → Dig)
    (l : List (ι × List (ItF R Ks L))) :
    vTotF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wCenZ U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
        eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd
        hd)
      G [] l ≤ (l.length : ℝ≥0∞) * bCenJ s2 s3 εmax := by
  have h := vTotF_le_win (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
    (wCenZ U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
      eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd hd)
    G l (fun _ => (l.length : ℝ≥0∞) * bCenJ s2 s3 εmax) (fun w => by
      cases w
      refine sum_le_len l _ _ (fun p _ => ?_)
      exact (cW_le_pot (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) _ G () p Wf
        ((ljZ []).map CSub.sk) εmax _ (fun _ _ => rfl)).trans
        (potSk_ljZ_le U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
          kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn εmax hcap
          []))
  simpa using h

/-- **The bundle's `hBCen` at `BCen := bCenJ s2 s3 εmax`** (one chain). -/
theorem wCenZ_bnd (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) :
    ∀ (G : QB L → Dig) o, vTotF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wCenZ U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
        eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd
        hd)
      G [] (chsCenJ R Ks c hd o) ≤ bCenJ s2 s3 εmax := by
  intro G o
  have h := wCenZ_bndL U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
    kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj
    hst hW hW64 c kB εmax sHd hd hcap G (chsCenJ R Ks c hd o)
  simpa [chsCenJ] using h

/-- **The charge of a replay listing followed by the window's listing, one chain each** (ruling (a) on J7b-hd1: the
census chain is listed as a replay chain AND as the window's chain): at most `2·bCenJ`. -/
theorem wCenZ_bnd2 (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (G : QB L → Dig) (p q : ι × List (ItF R Ks L)) :
    vTotF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wCenZ U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A
        eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off c kB εmax sHd
        hd)
      G [] ([p] ++ [q]) ≤ 2 * bCenJ s2 s3 εmax := by
  have h := wCenZ_bndL U hbij xF J0 a₃F labF nttLog s mw tsL s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
    kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj
    hst hW hW64 c kB εmax sHd hd hcap G ([p] ++ [q])
  have h2 : (([p] ++ [q]).length : ℝ≥0∞) = 2 := by norm_num
  rwa [h2] at h

end Sched

/-! ## 4. `hBle` for one and two listings at J's joint shapes, and `hnV62` -/

/-- **`hBle` AT J, DOUBLED LISTING**: `2·bCenJ s2J s3J εmax ≤ 2^25` units when `εmax ≤ capLJ` units
(`38·831351 = 31,591,338 ≤ 33,554,432`). -/
theorem hBle2_J (εmax : ℝ≥0∞) (hε : εmax ≤ ((capLJ : ℕ) : ℝ≥0∞) * uJ) :
    2 * bCenJ s2J s3J εmax ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ := by
  unfold bCenJ
  rw [jointRounds]
  calc (2 : ℝ≥0∞) * (((19 : ℕ) : ℝ≥0∞) * εmax) ≤ 2 * (((19 : ℕ) : ℝ≥0∞) * (((capLJ : ℕ) : ℝ≥0∞) * uJ)) :=
        mul_le_mul_right (mul_le_mul_right hε _) _
    _ = ((2 * 19 * capLJ : ℕ) : ℝ≥0∞) * uJ := by
        push_cast
        ring
    _ ≤ ((bLJ : ℕ) : ℝ≥0∞) * uJ := by
        gcongr
        exact_mod_cast (show 2 * 19 * capLJ ≤ bLJ by norm_num [capLJ, bLJ])

/-- **The bundle's `hnV62` at `nVCen := nH + 1`.** -/
theorem hnV62_of (nH : ℕ) (h : nH < 2 ^ 62) : nH + 1 ≤ 2 ^ 62 := h

/-! ## Non-vacuity -/

/-- Two listings at the cap fit `2^25` units, with a positive allowance. -/
theorem fxTwo : 2 * 19 * capLJ ≤ bLJ ∧ 0 < 2 * 19 * capLJ := by norm_num [capLJ, bLJ]

/-- **Failure fixture**: three listings at the cap exceed `2^25` units (the doubling is load-bearing and tight). -/
theorem fxThree_fail : ¬ (3 * 19 * capLJ ≤ bLJ) := by norm_num [capLJ, bLJ]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 2 * 19 * capLJ ≤ bLJ ∧ 0 < 2 * 19 * capLJ
  honestAccepts _ := ¬ (3 * 19 * capLJ ≤ bLJ)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxTwo, fxThree_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBWz
