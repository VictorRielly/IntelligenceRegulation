/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX`. Twin of `CenLatJSJ.LaterFactsES`: **`LaterFactsESG`** (its `chain` a `LaterChainFactsG`).

No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXk
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXm

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXk

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR replayR verifyBaseR
  laterChainR firstJointR jointVerifyXR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS XEvS xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS XwLS xwLS_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ (iJTL_verify jointVerifyXR_ok_iff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ (lj_decR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatXSJ (ljCoverXS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)

/-! ## 1. The per-oracle facts at S -/

section FactsS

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
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm) (s2 s3 sB : Shp) (L : ℕ)

/-- **Combined flat later-window facts at one oracle at S** (twin of `LaterEvW.LaterFactsE`) (after `evLater` + `lj_dec` + `lj_log` are already unpacked). -/
structure LaterFactsESG {ι W α γ β : Type}
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (tags : Role → MTag) (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L)
    (hLB : 32 + 8 * sB.lanes ≤ L) (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L) (kB kk : Option Dig) (a2 b2a a3 b3a aB aP : ℕ)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w : W) (a : α)
    (Adv : OC (QB L) Dig γ) (V : γ → OC (QB L) Dig β) (rW r3f rBf rMf : γ → Dig)
    (w2Root : Dig) (b2 : Batch) (tail : LaterTail) (b3 bB : Batch)
    (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (G : QB L → Dig) : Type where
  first : LaterFirstVals J nttLog s mw tsOf s2 L b2 G
  chain : LaterChainFactsG (xF := xF) J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 kB kk a2 b2a a3 b3a
    aB aP Wd w a w2Root b2 tail b3 bB ptarget2 ptarget3 gens2 gens3 G first
  roots : LaterRootQueriesS s2 s3 sB L tags h64 hL2 hL3 hLB hLm Adv V rW r3f rBf rMf w2Root tail G

end FactsS

/-! ## 2. W2 goodness and the unpacking at S -/

section DefsS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF forestOC fLen vTotF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (run_chain_sound_F eF_le_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_lj)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL xwL_bound)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ (lj_dec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovX (ljCoverX)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovW (lj_log)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (ljCsF_rbr)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFactsE)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape evWin)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ
open ZK60.Lib.SegmentRun.JTowerSound

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Algebra GF K] (U : K) (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
variable (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
  (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
  (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
  (Adv : OC (QB L) Dig (List (List UInt8))) (e2J : ℕ)

end DefsS

/-! ## 3. The later rungs' bound at S -/

section BoundS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV)
open ZK60.B6b ZK60.B6b.TowerExec
open Code (MinDist MCA CAOn)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF forestOC fLen vTotF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (run_chain_sound_F eF_le_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBTw (winOK_lj)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL xwL_bound)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ (lj_dec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovX (ljCoverX)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovW (lj_log)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRbrJ (ljCsF_rbr)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFactsE)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape evWin)
open ZK60.ProtocolClassify (RtInc RtPart ClsHdrW ClsStmt)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ
open ZK60.Lib.SegmentRun.JTowerSound

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (e2J e3J B2J B3J : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eBJ : ℕ) (AJ eAJ aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable (h64 : 64 ≤ L)
  (dVr : (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K)
  (dur : Fin (2 ^ s2J.codeLog) → K)
  (dVn : (Fin s3J.rowVars → Bool) → Fin (2 ^ s3J.codeLog) → K)
  (dun : Fin (2 ^ s3J.codeLog) → K)
  (dDn : Fin (2 ^ sBJ.codeLog) → K)
  (dMn : Fin (2 ^ sBJ.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

end BoundS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ fxJEvent fxJEvent_pos fxJEvent_lt_one)

end NonVac

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXm
