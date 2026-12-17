/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX` (the joint and block first rungs' bind draws are on
another transcript, so `childX` is `none` on their towers; `SBCx`). Twin of `CBTw.winOK_lj` (`winOK_ljG`).

Every declaration is its original with `xF` for `J.childX` (same proof). No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBTw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXe
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXh
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXi

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXb
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXc
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXd
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXe
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXh

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinAg
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinGd
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JTower (JFirst JFamEq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_round lK2_e lK2_stabF lK2_cov)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape hdShape_hhdE)
open scoped ENNReal

/-! ## 1. The heads guard -/

section Grd

variable {It α : Type}

end Grd

/-! ## 2. The generic two-start window -/

section Gen

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ}
variable {ι : Type} {st : ι → QB L} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
  {off : Option Dig → UInt64} {Wf : UInt64 → ℕ}
variable {W α : Type} {cs : List (QB L × Dig) → List (CSub Dig)} {sk : List CSk} {εmax : ℝ≥0∞} {sHd sEnt : ℕ}
  {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}

end Gen

/-! ## 3. The bind window at J's first rung -/

section Bind

open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs bindCs_sk bindCs_and bindCs_rbr bindCs_eps bindW_fam)
open ZK60.B6b.TowerExec (keyBytes Role)
open ZK60.Lib.SegmentRun.JTower

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra ZK60.Circuit.GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := ZK60.Circuit.GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (sh : ZK60.B6b.TowerExec.Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
  (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (nA dA dH : ℕ)
  (pos : Fin (2 ^ sh.codeLog) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (Pb : BlockParams) (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung on the block's log, at the forest rule `Wf`, the run's reader `absDigC (chainEncB key ..)`. -/
local notation "jB" => ZK60.Lib.SegmentRun.JTowerSound.FirstJ.jfJL U hbij sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf tags
  h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef Pb xW2

variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd sEnt : ℕ} {kB : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

end Bind

/-! ## 4. The first-rung window on `c_T` -/

section Ct

open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (csT skT csT_sk csT_and csT_rbr csT_eps)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtStab (ctFam)

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (Sx × (Qc → F))) (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8)
variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hdw : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd sEnt : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

end Ct

/-! ## 5. The later-rungs window -/

section Lj

open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF ljFamJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL ljSix_sk ljSix_and ljSix_eps)
open ZK60.Circuit (GF gP)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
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
variable {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L} {εmax : ℝ≥0∞}
  {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}

/-- **THE LATER-RUNGS WINDOW IS `WinOK`** (cap `εmax`, at most `n` items) at J's schedule `ljCsF` with skeleton the
schedule's own at the empty log: `LaterPlug.ljSix_sk` / `ljSix_and` / `ljSix_eps`, `LaterFamJ.ljFamJ`. The members'
round facts `hRl` are named (source: `LaterSix.six_rbr` at J's rung codes and BASE's `lbaseCSub_rbr`). -/
theorem winOK_ljG
    (hRl : ∀ P, ∀ c ∈ ljCsFG (xF := xF) U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3
      b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P,
      RbrWide c.R.n c.R.w c.St c.ε)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2 s3 sB B2 B3 e2 e3 A eA ≤ εmax) (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true)
    (hs0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (n : ℕ)
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ n)
    (hw : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P => ljCsFG (xF := xF) U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
        eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn P)
      ((ljCsFG (xF := xF) U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
        eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn []).map
          CSub.sk)
      εmax sHd (a2 - 1) Wd hd w) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax n w := by
  refine winOK_lK2 hinj hst hW hW64 (fun P => ?_) (fun P => ?_) hRl (fun P c hc => le_trans ?_ hcap)
    (ljFamJG (xF := xF) U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA
      aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj hst hW hW64
      (Wd.root w) ha2 hM0)
    hs0 hsh n hhb hw
  · unfold ljCsFG
    apply ljSix_sk
  · unfold ljCsFG
    apply ljSix_and <;> assumption
  · unfold ljCsFG at hc
    revert c
    apply ljSix_eps

end Lj

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound

end NonVac

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXi
