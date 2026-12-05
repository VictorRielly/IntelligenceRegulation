/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L31 (record item 2, first part):
**the later-rungs window's start facts and event at J's cut-reader schedule `ljCsF`**, from the head shape.

At the two-start window (`LaterKWin2.IsLWinK2`, entry start `a2 − 1`, ruling (a')) with schedule `LaterFamJ.ljCsF`:
* **`ljCsF_win`**: every member's window is past the entry start (`a2 − 1 < c.a`: the windows `a2 ≤ b2a ≤ a3 ≤ b3a ≤
  aB ≤ aP`, `ljSix_pos`'s order, and `1 ≤ a2`), `lK2_start`'s / `lK2_ev`'s `hwin`;
* **`ljStartJ`** (not escaped at the head start, `lK2_start`), **`ljCovJ`** (RunFS's `hcov`, `lK2_cov`) and
  **`ljEvJ`** (the window's EVENT from the keyed escape, `lK2_ev`), each with the start bounds `hhd` / `hhdE` from the
  tower lane's head shape `BindEvJ.HdShape hd stepsF sHd (a2 − 1)` (`hdShape_hhd`, `hdShape_hhdE`; at J from
  `BindEvJ.hdShape_lift`: the `c_T` steps before W2's target absorb parse and number `sHd`, their operations `a2 − 1`).
Named premises (none carrying a conclusion): the window order and `1 ≤ a2` (both from `LaterPos.ljSix_pos`'s window
positions at J), `HdShape`; `ljEvJ` keeps `lK2_ev`'s `hτ` (the keyed reading of the heads' chain is `τ`), `hgd` (the
header guard at the entry start) and `hE` (the keyed escape, `LaterPos.ljSix_pos` at the cut readers). No probability
bound (the round bound is `LaterKWin2.lK2_round`).

Witness (`nonVacuity`): the entry start is before W2's window at J's position (`a2 = 4`: `3 < 4`); failure fixture
`lev_zero`: at `a2 = 0` it is not (`0 − 1 < 0` fails), so `1 ≤ a2` is needed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindEvJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterEvJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_start lK2_cov lK2_ev)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSix (sixCs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape hdShape_hhd hdShape_hhdE)
open ZK60.Circuit (GF gP)

section Inst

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

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **Every member of J's schedule has its window past the entry start `a2 − 1`.** -/
theorem ljCsF_win (h0 : a2 ≤ b2a) (h1 : b2a ≤ a3) (h2 : a3 ≤ b3a) (h3 : b3a ≤ aB) (h4 : aB ≤ aP) (ha2 : 1 ≤ a2)
    (P : List (QB L × Dig)) :
    ∀ c ∈ ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP
        hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P, a2 - 1 < c.a := by
  intro c hc
  simp only [ljCsF, ljSixCs, sixCs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · show a2 - 1 < a2
    omega
  · show a2 - 1 < b2a
    omega
  · show a2 - 1 < a3
    omega
  · show a2 - 1 < b3a
    omega
  · show a2 - 1 < aB
    omega
  · show a2 - 1 < aP
    omega

variable {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
  {sk : List CSk} {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)}
  {w : W}

/-- **J's later window is not escaped at its head start** (`lK2_start` with `ljCsF_win` and the head shape). -/
theorem ljStartJ (h0 : a2 ≤ b2a) (h1 : b2a ≤ a3) (h2 : a3 ≤ b3a) (h3 : b3a ≤ aB) (h4 : aB ≤ aP) (ha2 : 1 ≤ a2)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf (fun P => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP
        hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P) sk εmax sHd (a2 - 1) Wd hd w)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (P : List (QB L × Dig)) (G : QB L → Dig) (a : α) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items)) :=
  lK2_start (fun P => ljCsF_win U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP
        hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn h0 h1 h2 h3 h4 ha2 P) hw P G a (hdShape_hhd hsh a)

/-- **RunFS's `hcov` at J's later window** (`lK2_cov` with the head shape; a positive head start). -/
theorem ljCovJ (hs0 : 0 < sHd)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf (fun P => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP
        hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P) sk εmax sHd (a2 - 1) Wd hd w)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) :=
  lK2_cov hw (fun a hl => hdShape_hhdE hs0 hsh a hl)

/-- **THE EVENT OF J'S LATER WINDOW** at the cut-reader schedule: the keyed escape `hE` (from `LaterPos.ljSix_pos` at
the cut readers) on the keyed reading `τ` of the heads' chain (`hτ`), with the header guard (`hgd`), is the window's
RunFS event (not escaped at the head start, escaped at the end). -/
theorem ljEvJ (h0 : a2 ≤ b2a) (h1 : b2a ≤ a3) (h2 : a3 ≤ b3a) (h3 : b3a ≤ aB) (h4 : aB ≤ aP) (ha2 : 1 ≤ a2)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf (fun P => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP
        hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P) sk εmax sHd (a2 - 1) Wd hd w)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (P : List (QB L × Dig)) (G : QB L → Dig) (a : α)
    (τ : List (TItem × Dig))
    (hτ : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ)
    (hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).take (a2 - 1)))
    (hE : everSt Wf (handL Wf (ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP
        hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)) τ) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)) :=
  lK2_ev (fun P => ljCsF_win U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP
        hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn h0 h1 h2 h3 h4 ha2 P) hw P G a (hdShape_hhd hsh a) τ hτ hgd hE

end Inst

/-! ## Fixtures -/

/-- The entry start is before W2's window at J's position `a2 = 4` (`|pre| + 4` at the empty prefix). -/
theorem lev_four : (4 : ℕ) - 1 < 4 := by decide

/-- **Failure fixture**: at `a2 = 0` the entry start is not before W2's window, so `ljCsF_win`'s `1 ≤ a2` is needed. -/
theorem lev_zero : ¬ ((0 : ℕ) - 1 < 0) := by decide

/-- The component's non-vacuity (gate convention): `ljCsF_win`'s conclusion at W2's window holds at `a2 = 4` and fails
at `a2 = 0`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ ((0 : ℕ) - 1 < 0)
  honestAccepts _ := (4 : ℕ) - 1 < 4

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lev_zero, lev_four⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterEvJ
