/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX`. Twin of `LaterEvW.LaterChainFacts`: **`LaterChainFactsG`**, whose `hcx` is `xF (τ.take J.a₂) = some fv.xθ` (every other field the original's).

No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterEvW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXa
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXk

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.Link (merkleEncV)
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (W2GoodA evLaterW2A evLater_sub_w2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ (lj_dec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovX (ljCoverX)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovW (lj_log)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF forestOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Circuit (GF gP)

/-! ## 1. Flat fact records (discharging `evLater` + `lj_dec` + `lj_log` automatically) -/

section Facts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm) (s2 s3 sB : Shp) (L : ℕ)

/-- **`c_T` chain split, window positions, first-rung reading links, and forest guard** (Tower + Closure B). -/
structure LaterChainFactsG {ι W α : Type}
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (kB kk : Option Dig) (a2 b2a a3 b3a aB aP : ℕ)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w : W) (a : α)
    (w2Root : Dig) (b2 : Batch) (tail : LaterTail) (b3 bB : Batch)
    (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (G : QB L → Dig) (fv : LaterFirstVals J nttLog s mw tsOf s2 L b2 G) : Type where
  offK : Option Dig → UInt64
  pre : List (TItem × Dig)
  ZZ : List (TItem × Dig)
  K2 : List (TItem × Dig)
  K3 : List (TItem × Dig)
  KB : List (TItem × Dig)
  τ : List (TItem × Dig)
  hK2 : K2 = (opTrace (liftH G) b2.tr (Link.stpsOps (lStps ⟨s2, s3⟩ w2Root b2 tail.second
    (idxCnt s2.checks s2.checks) ptarget2 gens2 (1 + 2 * s2.checks)))).map (keyE kk offK)
  hK3 : K3 = (opTrace (liftH G) b3.tr (Link.stpsOps (lStps ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third
    (idxCnt s3.checks s3.checks) ptarget3 gens3 (1 + 2 * s3.checks)))).map (keyE kk offK)
  hKB : KB = (opTrace (liftH G) bB.tr (Link.stpsOps (LaterBaseRd.bStps sB tail.third.nextRoot bB tail.base
    (idxCnt sB.checks sB.checks)))).map (keyE kk offK)
  hτR : τ = pre ++ (K2 ++ (K3 ++ (KB ++ ZZ)))
  hpre : tRem Wf pre = some 0
  hok2 : Link.StpOK (fun c => Wf (c + offK kk)) b2.tr.counter
    (lStps ⟨s2, s3⟩ w2Root b2 tail.second (idxCnt s2.checks s2.checks) ptarget2 gens2 (1 + 2 * s2.checks))
  hok3 : Link.StpOK (fun c => Wf (c + offK kk)) b3.tr.counter
    (lStps ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third (idxCnt s3.checks s3.checks) ptarget3 gens3 (1 + 2 * s3.checks))
  hokB : Link.StpOK (fun c => Wf (c + offK kk)) bB.tr.counter
    (LaterBaseRd.bStps sB tail.third.nextRoot bB tail.base (idxCnt sB.checks sB.checks))
  ha2 : a2 = pre.length + 4
  hb2 : b2a = pre.length + 4 + (Link.stpsOps (rdStps (rsL tail.second (idxCnt s2.checks s2.checks)))).length
    + (lt3Stps ptarget2 gens2).length
  ha3 : a3 = (pre ++ K2).length + 4
  hb3 : b3a = (pre ++ K2).length + 4 + (Link.stpsOps (rdStps (rsL tail.third (idxCnt s3.checks s3.checks)))).length
    + (lt3Stps ptarget3 gens3).length
  haB : aB = (pre ++ K2 ++ K3).length + 3
  haP : aP = (pre ++ K2 ++ K3).length + 6
  ha2F : J.a₂ ≤ pre.length + 4
  hrd : (fL J a₃F labF).readAll (τ.take (pre.length + 4)) = some (hdRd fv.m0 (fv.T.squeeze (liftH G)).1 fv.rounds
    (foldDigs (liftH G) fv.rounds fv.t1) fv.w2 (Link.sqDs (liftH G) fv.tw J.m2)
      ++ [(fv.mb, Link.sqDs (liftH G) (fv.t5.absorb (liftH G) fv.label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * fv.gens.length))])
  hcx : xF (τ.take J.a₂) = some fv.xθ
  hτC : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
    ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ
  hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
    ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).take (a2 - 1))

end Facts

/-! ## 2. Block-`k` `JWin5` cover in `FinJ4F.jrun_JH4F`'s `hcLater` shape -/

section Cover

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {L : ℕ} {β : Type} (tags : Role → MTag) (h64 : 64 ≤ L)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dur : Fin (2 ^ s2.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dun : Fin (2 ^ s3.codeLog) → K)
  (dDn : Fin (2 ^ sB.codeLog) → K)
  (dMn : Fin (2 ^ sB.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

end Cover

/-! ## 3. Non-vacuity and negative control -/

section NonVac

end NonVac

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JTowerSound.LaterEvW`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JTowerSound.LaterEvW.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JTowerSound.LaterEvW.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXk
