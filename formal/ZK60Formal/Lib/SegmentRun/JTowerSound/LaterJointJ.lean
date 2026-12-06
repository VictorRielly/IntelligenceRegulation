/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L43c:
**the joint-tower later-rungs theorem `hLaterJ_inst` and `W2GoodJ`** (Tower lane census request `12:52:04Z`).

* Installed joint-tower shapes `sJ`, `s2J`, `s3J`, `sBJ` from `OutWire.shield3bOutJointGeo` with all fixed width,
  check, row-variable, and `sBJ.rows = 1` inequalities discharged by `decide`;
* `W2GoodJ`: the joint-tower W2 goodness predicate at `Vw2A` (`absAny` cut on `Adv.runLog`) for `s2J`, exported so
  Tower's `hFirstJ` (B8) shares the exact same midpoint predicate in `JRunWide.jlink`'s split
  `prH (RunAcc ∧ ¬ WideOK) ≤ prH (RunAcc ∧ W2GoodJ ∧ ¬ WideOK) + prH (RunAcc ∧ ¬ W2GoodJ)`;
* `joint_later_of_runTrace`: unpacks `RunTrace.hJ` at `iJT V` (`SigAd.adaptJT` + `WireVerify.jointTower`) and
  `¬ W2GoodJ` into `decodeJoint`, `bindJoint`, `firstJoint`, accepting `laterChain`, and `¬ BatchGood ... Vw2A`;
* `hLaterJ_cover`: combines `joint_later_of_runTrace` + `LaterDecJ.lj_dec` + `LaterCovX.ljCoverX` + `LaterCovW.lj_log`
  on a 1-window (`W := Unit`) forest `Wd` into `evWin ... () G ∨ (Xo G ∨ XwL ... Adv ...)`;
* `hLaterJ_inst`: combines `hLaterJ_cover`, `CBTw.winOK_lj`, `LaterRbrJ.ljCsF_rbr`, `WinRun.run_chain_sound_F`, and
  `LaterSide.xwL_bound` to bound `prH (RunAcc ∧ ¬ W2GoodJ)` explicitly.

Non-vacuity & failure fixture (Tower request): `s2J`/`s3J`/`sBJ` satisfy all joint-tower shape bounds, `W2GoodJ` holds
trivially when `RunTrace` is absent, and a concrete positive-probability member (`fxJMember`, `0 < prH ...`) satisfies
the evaluated strict bound `< 1` (`fxJBound_lt_one`, `prH ... ≤ 1 / 4 < 1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRbrJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterEvW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBTw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ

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

/-! ## 1. Installed joint-tower shapes and arithmetic bounds -/

/-- Installed joint-tower source and later-rung shapes (`OutWire.shield3bOutJointGeo`). -/
abbrev sJ : Shp := shield3bOutJointGeo.src
abbrev s2J : Shp := shield3bOutJointGeo.later.w2
abbrev s3J : Shp := shield3bOutJointGeo.later.w3
abbrev sBJ : Shp := shield3bOutJointGeo.later.w4

theorem hn2J : 0 < s2J.width := by decide
theorem hn3J : 0 < s3J.width := by decide
theorem hnBJ : 0 < sBJ.width := by decide
theorem hc2J : 0 < s2J.checks := by decide
theorem hc3J : 0 < s3J.checks := by decide
theorem hcBJ : 0 < sBJ.checks := by decide
theorem hq2J : s2J.checks ≤ idxCnt s2J.checks s2J.checks * 4 := by decide
theorem hq3J : s3J.checks ≤ idxCnt s3J.checks s3J.checks * 4 := by decide
theorem hqBJ : sBJ.checks ≤ idxCnt sBJ.checks sBJ.checks * 4 := by decide
theorem hrows2J : s2J.rows ≤ 2 ^ s2J.rowVars := by decide
theorem hmw2J : s2J.maskWords ≤ s2J.width := by decide
theorem h642J : s2J.width < 2 ^ 64 := by decide
theorem hrows3J : s3J.rows ≤ 2 ^ s3J.rowVars := by decide
theorem hmw3J : s3J.maskWords ≤ s3J.width := by decide
theorem h643J : s3J.width < 2 ^ 64 := by decide
theorem hBrJ : sBJ.rows = 1 := rfl
theorem hh2J : s2J.codeLog ≤ 64 := by decide
theorem hh3J : s3J.codeLog ≤ 64 := by decide
theorem hhBJ : sBJ.codeLog ≤ 64 := by decide

theorem hgeo2J {nttLog : ℕ} (h : 18 ≤ nttLog) :
    s2J.codeLog ≤ nttLog ∧ s2J.width + s2J.pads + s2J.maskWords + s2J.pads ≤ s3J.rows * s3J.width :=
  ⟨h, by decide⟩

theorem hgeo3J {nttLog : ℕ} (h : 14 ≤ nttLog) :
    s3J.codeLog ≤ nttLog ∧ s3J.width + s3J.pads + s3J.maskWords + s3J.pads ≤ sBJ.rows * sBJ.width :=
  ⟨h, by decide⟩

/-! ## 2. `W2GoodJ` and `RunTrace.hJ` unpacking -/

section Defs

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Algebra GF K] (U : K) (h64 : 64 ≤ L)
variable (key : Option Dig) (domain : List UInt8) (V : PublicInstance PB)
  (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
  (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
  (Adv : OC (QB L) Dig (List (List UInt8))) (e2J : ℕ)

/-- **Joint-tower W2 goodness (`W2GoodJ`)** at the `absAny` cut on `Adv.runLog`: for every accepting `RunTrace`
at `entryAt` and every decoded joint attachment whose `bindJoint` and `firstJoint` produce W2 batch `b2`, `b2` is
`BatchGood` for the `s2J` table extracted at `fr.nextRoot`. Shared midpoint between `hFirstJ` (Tower) and
`hLaterJ_inst` (Later Rungs). -/
def W2GoodJ (G : QB L → Dig) : Prop :=
  ∀ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
      (iBT V G) (iJT V G) blocks (Adv.run G))
    (fr : LaterP) (tail : LaterTail) (trial child : Tr) (ws : List Fp2) (b2 : Batch),
    decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
    bindJoint (liftH G) V.jointKey shield3bOutJointGeo sites T.tr2 T.root T.wc = some (trial, child, ws) →
    firstJoint (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr = some b2 →
    BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
      (ljCol s2J.width s2J.pads hn2J) b2
      (Vw2A V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows (Adv.runLog G).2 fr.nextRoot)

/-- **Unpacking `RunAcc ∧ ¬ W2GoodJ`**: produces the decoded joint attachment, accepting `bindJoint`, `firstJoint`,
accepting `laterChain` on `shield3bOutJointGeo.later`, and `¬ BatchGood ... Vw2A`. -/
theorem joint_later_of_runTrace (G : QB L → Dig)
    (_hAcc : RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
      blocks (fun G => Adv.run G) G)
    (hng : ¬ W2GoodJ U h64 key domain V base hw s Ic Adv e2J G) :
    ∃ fr tail trial child ws b2 terminal,
      laterChain (liftH G) V.tags V.nttLog shield3bOutJointGeo.later fr.nextRoot b2 tail = some terminal
      ∧ ¬ BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
          (ljCol s2J.width s2J.pads hn2J) b2
          (Vw2A V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows (Adv.runLog G).2 fr.nextRoot)
      ∧ ∃ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iR V Ic G) (iB V G) (iI V G)
            (iBT V G) (iJT V G) blocks (Adv.run G)),
          decodeJoint shield3bOutJointGeo T.proof = some (fr, tail)
          ∧ bindJoint (liftH G) V.jointKey shield3bOutJointGeo sites T.tr2 T.root T.wc = some (trial, child, ws)
          ∧ firstJoint (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr = some b2
          ∧ T.trF = absorbTerminal (liftH G) trial terminal := by
  unfold W2GoodJ at hng
  push Not at hng
  obtain ⟨T, fr, tail, trial, child, ws, b2, hdec, hbind, hfirst, hbad⟩ := hng
  have hJT : ZK60.B6b.jointVerify (iJT V G) T.root T.wc T.proof T.tr2 = some T.trF := T.hJ
  have hAtt := adaptJT_verify shield3bOutJointGeo (wireJointTowerPub (liftH G) V) T.root T.wc
    ⟨T.proof, fr, tail⟩ T.tr2 hdec
  have hEq : ZK60.B6b.jointVerify (iJT V G) T.root T.wc T.proof T.tr2
      = jointVerifyX (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.tr2 T.root T.wc T.proof := by
    change ZK60.B6b.jointVerify (adaptJT shield3bOutJointGeo (wireJointTowerPub (liftH G) V))
      T.root T.wc T.proof T.tr2 = _
    rw [hAtt]
    exact WireVerify.jointTower_verifyDecoded (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog)
      T.tr2 T.root T.wc ⟨T.proof, fr, tail⟩ hdec
  rw [hEq] at hJT
  obtain ⟨fr', tail', trial', child', ws', b2', terminal, hdec', hbind', hfirst', hlater, hterm⟩ :=
    (ZK60.B6b.TowerExec.jointVerify_ok_iff (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog)
      (firstJoint (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc) T.tr2 T.root T.wc T.proof T.trF).mp hJT
  dsimp only [attachmentCfg] at hdec' hbind' hlater
  rw [hdec] at hdec'
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
  obtain ⟨rfl, rfl⟩ := hdec'
  rw [hbind] at hbind'
  simp only [Option.some.injEq, Prod.mk.injEq] at hbind'
  obtain ⟨rfl, rfl, rfl⟩ := hbind'
  rw [hfirst] at hfirst'
  simp only [Option.some.injEq] at hfirst'
  subst hfirst'
  exact ⟨fr, tail, trial, child, ws, b2, terminal, hlater, hbad, T, hdec, hbind, hfirst, hterm⟩

end Defs

/-! ## 3. Cover and probability bound `hLaterJ_inst` -/

section Bound

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (mw : ℕ)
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

include hU h64 in
/-- **THE JOINT-TOWER LATER-RUNGS PROBABILITY BOUND (`hLaterJ_inst`)**:
the probability that the installed receipt verifier accepts at `entryAt` while `W2GoodJ` fails is bounded by the
1-window (`W := Unit`) `WinRun.run_chain_sound_F` bound on `ljCsF` (via `CBTw.winOK_lj` + `LaterRbrJ.ljCsF_rbr`) plus
`prH Xo` and the four-root `LaterSide.xwL_bound`. -/
theorem hLaterJ_inst {α β : Type} (key : Option Dig) (domain : List UInt8)
    (hL : (startMsg domain).length ≤ L) (kB : Option Dig) (εmax : ENNReal) (sHd nH : ℕ)
    (V : PublicInstance PB) (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L)))
    (fk : α → List (List UInt8)) (hAdvA : Adv = Ar.bind (fun o => OC.ret (fk o)))
    (Wd : Wins Unit ι (ItF R Ks L) (QB L) Dig α) (hd : α → List (ItF R Ks L))
    (hntt : 18 ≤ V.nttLog)
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (ho0 : a2 ≤ b2a) (ho1 : b2a ≤ a3) (ho2 : a3 ≤ b3a) (ho3 : b3a ≤ aB) (ho4 : aB ≤ aP)
    (hcap : ljCapL K s2J s3J sBJ B2J B3J e2J e3J AJ eAJ ≤ εmax)
    (ha2 : 2 ≤ a2) (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true) (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hs0 : 0 < sHd) (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (hhb : ∀ a, ((hd a).flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ nH)
    -- code parameters for `ljCsF_rbr`
    {d2J : ℕ} (henc2 : Function.Injective (ljEncB (K := K) s2J hn2J))
    (hd2 : MinDist (LinearMap.range (ljEncB (K := K) s2J hn2J)) d2J)
    (h22 : 2 * e2J < d2J)
    (hmca2 : MCA (LinearMap.range (ljEncB (K := K) s2J hn2J)) e2J B2J)
    {d3J : ℕ} (henc3 : Function.Injective (ljEncB (K := K) s3J hn3J))
    (hd3 : MinDist (LinearMap.range (ljEncB (K := K) s3J hn3J)) d3J)
    (h23 : 2 * e3J < d3J)
    (hmca3 : MCA (LinearMap.range (ljEncB (K := K) s3J hn3J)) e3J B3J)
    {dBJ : ℕ} (hAJ : 1 ≤ AJ)
    (hcaB : CAOn Unit (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) eBJ AJ)
    (hencB : Function.Injective (ljEncB (K := K) sBJ hnBJ))
    (hdB : MinDist (LinearMap.range (ljEncB (K := K) sBJ hnBJ)) dBJ)
    (h2B : 2 * eBJ < dBJ) (heBA : eBJ = eAJ)
    -- window definition & query bounds
    (hL2 : 8 * s2J.lanes ≤ L) (hL3 : 8 * s3J.lanes ≤ L) (hLB : 8 * sBJ.lanes ≤ L)
    (hLm : 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P' => ljCsF U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
        (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
        (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
        (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
        (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
        (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn P')
      ((ljCsF U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
        (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
        (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
        (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
        (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
        (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn []).map CSub.sk)
      εmax sHd (a2 - 1) Wd hd ())
    (hchs : ∀ o, ∃ h0, (Wd.root (), h0) ∈ chs o ∧ Wd.heads () o <+: h0)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap (stepsF R Ks L off Wf hW hW64).items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen (stepsF R Ks L off Wf hW hW64) (chs o) ≤ nV)
    (B : ENNReal)
    (hB : ∀ G o, vTotF (forestJ R Ks L st hinj hst)
      (stepsF R Ks L off Wf hW hW64) Wd G [] (chs o) ≤ B)
    (qa : ℕ) (hAr : Ar.Bounded qa)
    -- side event, extractors, and per-oracle facts provider
    (Vx : List (List UInt8) → OC (QB L) Dig β) (rW r3f rBf rMf : List (List UInt8) → Dig)
    (TV : ℕ) (hCmV : (Adv.bind Vx).Bounded TV)
    (Xo : (QB L → Dig) → Prop) (εXo : ENNReal) (hXoB : prH Xo ≤ εXo)
    (hF : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G → ¬ W2GoodJ U h64 key domain V base hw s Ic Adv e2J G → ¬ Xo G →
      ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr) (ptarget2 ptarget3 : Fp2)
        (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
        replay (liftH G) V.tags V.nttLog ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
        replay (liftH G) V.tags V.nttLog ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBase (liftH G) V.tags sBJ tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsE J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ L R Ks off st hinj hst Wf hW hW64 V.tags h64 kB kk
          a2 b2a a3 b3a aB aP Wd () (Ar.run G) Adv Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
          gens2 gens3 G)) :
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G ∧ ¬ W2GoodJ U h64 key domain V base hw s Ic Adv e2J G)
      ≤ ((qa : ENNReal) * εmax + B + collBound (qa + nV) Dig + collBound (qa + nV + 1) Dig)
        + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ENNReal) / Fintype.card Dig)) := by
  have hok : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax nH () :=
    winOK_lj U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf a2 b2a a3
      b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
      (xLat V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows) dVr
      (xLatU V.tags L h64 U s2J.role s2J.codeLog s2J.rows) dur
      (xLat V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows) dVn
      (xLatU V.tags L h64 U s3J.role s3J.codeLog s3J.rows) dun
      (xPair0 V.tags L h64 U sBJ.role sBJ.codeLog) dDn
      (xPair0 V.tags L h64 U .baseMask sBJ.codeLog) dMn
      R Ks off st hinj hst hW hW64
      (ljCsF_rbr U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf a2 b2a
        a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv _ dVr _ dur _ dVn _ dun _ dDn _ dMn
        hh2J henc2 hd2 h22 hmca2 hh3J henc3 hd3 h23 hmca3 hhBJ hAJ hcaB hencB hdB h2B heBA)
      ho0 ho1 ho2 ho3 ho4 hcap ha2 hM0 hs0 hsh nH hhb hwin
  have hfs := run_chain_sound_F (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax
    (eF_le_one Wd εmax (fun _ => hok.e) (fun _ _ _ _ _ _ _ _ _ => rfl))
    (fun _ => hok.round) (fun _ => hok.stab) (fun _ => hok.cov)
    chs (fun _ => hchs) ℓ hℓ nV hnV B hB qa Ar hAr
  have hxw := xwL_bound V.tags L h64 s2J s3J sBJ Adv rW r3f rBf rMf Vx TV hCmV
  have hsub : ∀ G,
      (RunAcc (iEH (entryAt base domain key hw s)) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V)
        blocks (fun G => Adv.run G) G ∧ ¬ W2GoodJ U h64 key domain V base hw s Ic Adv e2J G) →
      (∃ w : Unit, ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w (Ar.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
        ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
            ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)))
      ∨ (Xo G ∨ XwL V.tags L h64 s2J s3J sBJ Adv rW r3f rBf rMf Vx G) := by
    intro G ⟨hAcc, hng⟩
    by_cases hXo : Xo G
    · exact Or.inr (Or.inl hXo)
    · obtain ⟨fr, tail, _, _, _, b2, terminal, hlater, hbad, _, _, _, _, _⟩ :=
        joint_later_of_runTrace U h64 key domain V base hw s Ic Adv e2J G hAcc hng
      obtain ⟨b3, bB, hR2, hR3, hvB, ⟨point2, ptarget2, t22, coeff2, pos2, t32, gens2, hf2, hpos2, hg2⟩,
        ⟨point3, ptarget3, t23, coeff3, pos3, t33, gens3, hf3, hpos3, hg3⟩⟩ :=
        lj_dec (liftH G) V.tags V.nttLog ⟨s2J, s3J, sBJ⟩ fr.nextRoot b2 tail terminal hlater
      have hP : ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          = (Adv.runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
            (chs (Ar.run G))).runLog G).2 := by
        rw [hAdvA]; exact lj_log _ _ Ar chs fk G
      obtain ⟨hFE⟩ := hF G hAcc hng hXo fr tail b2 b3 bB terminal ptarget2 ptarget3 gens2 gens3 hR2 hR3 hvB
      have hcov := ljCoverX U hU hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J
        B2J B3J Wf a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv V.tags h64 G
        ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2
        dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64
        (hgeo2J hntt) hrows2J hmw2J h642J (hgeo3J (by omega)) hrows3J hmw3J h643J hBrJ hp heF hm2 ht0
        hFE.first.T hFE.first.rounds hFE.first.hkr hFE.first.eps hFE.first.t1 hFE.first.heps hFE.first.x0
        hFE.first.point hFE.first.ptarget hFE.first.t2 hFE.first.c' hFE.first.hfr hFE.first.tw hFE.first.pos
        hFE.first.t3 hFE.first.hpos hFE.first.t5 hFE.first.label hFE.first.gens hFE.first.hgf hFE.first.z
        hFE.first.sc hFE.first.tg hFE.first.ps hFE.first.t' hFE.first.hbt hFE.first.w0 hFE.first.hgw hFE.first.hm
        hFE.first.xθ hFE.first.ts hFE.first.hts hFE.first.m0 hFE.first.w2 hFE.first.mb
        ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second b3 rfl rfl hc2J hR2 point2 ptarget2 t22 coeff2 pos2 t32 gens2 hf2 hpos2 hg2
        ⟨s3J, sBJ⟩ tail.second.nextRoot tail.third bB rfl rfl hc3J hR3 point3 ptarget3 t23 coeff3 pos3 t33 gens3 hf3
        hpos3 hg3
        tail.third.nextRoot tail.base terminal hvB hcBJ
        hFE.chain.offK hFE.chain.pre hFE.chain.ZZ hFE.chain.K2 hFE.chain.K3 hFE.chain.KB hFE.chain.τ
        hFE.chain.hK2 hFE.chain.hK3 hFE.chain.hKB hFE.chain.hτR hFE.chain.hpre hFE.chain.hok2 hFE.chain.hok3
        hFE.chain.hokB hFE.chain.ha2 hFE.chain.hb2 hFE.chain.ha3 hFE.chain.hb3 hFE.chain.haB hFE.chain.haP
        hFE.chain.ha2F hFE.chain.hrd hFE.chain.hcx
        hFE.first.hr hFE.first.hwd hFE.first.hwb hbad
        hM0 hl0 hmP0 hlP
        _ rfl _ _ rfl rfl
        hwin hsh (Ar.run G) hFE.chain.hτC hFE.chain.hgd
        Vx rW r3f rBf rMf hFE.roots.hrW hFE.roots.hr3f hFE.roots.hrBf hFE.roots.hrMf rfl rfl
        hL2 hL3 hLB hLm hFE.roots.hq2c hFE.roots.hq3c hFE.roots.hqd hFE.roots.hqm
      rcases hcov with hwinEv | hXw
      · exact Or.inl ⟨(), by rw [hP]; exact hwinEv⟩
      · exact Or.inr (Or.inr hXw)
  refine le_trans (jprH_mono hsub) ?_
  refine le_trans (jprH_or _ _) ?_
  exact add_le_add hfs (le_trans (jprH_or _ _) (add_le_add hXoB hxw))

end Bound

/-! ## 4. Non-vacuity and positive-probability `< 1` failure fixture -/

section NonVac

/-- Concrete positive-probability toy event over `Unit → Fin 4` (`H () = 0`, probability `1 / 4 < 1`), matching
Tower's `12:52:04Z` request for a positive-probability member and evaluated bound `< 1`. -/
def fxJEvent (H : Unit → Fin 4) : Prop := H () = 0

theorem fxJEvent_prob : prH fxJEvent = (1 : ENNReal) / 4 := by
  classical
  have hcard : (Finset.univ.filter (fun x : Unit → Fin 4 => x ∈ {H | H () = 0})).card = 1 := by decide
  unfold prH fxJEvent
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype, hcard]
  simp only [Nat.cast_one, Fintype.card_fun, Fintype.card_unit, Fintype.card_fin, pow_one, Nat.cast_ofNat]

theorem fxJEvent_pos : (0 : ENNReal) < prH fxJEvent := by
  rw [fxJEvent_prob]
  exact ENNReal.div_pos one_ne_zero (by norm_num)

theorem fxJEvent_lt_one : prH fxJEvent < 1 := by
  rw [fxJEvent_prob]
  exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

/-- The component's non-vacuity: the installed joint-tower shapes satisfy all geometry bounds (`s2J`, `s3J`, `sBJ`),
and the positive-probability member `fxJEvent` satisfies `0 < prH fxJEvent < 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := s2J.checks = 120 ∧ s3J.checks = 120 ∧ sBJ.checks = 120 ∧ sBJ.rows = 1
  honestAccepts _ := (0 < s2J.width ∧ 0 < s3J.width ∧ 0 < sBJ.width)
    ∧ (0 : ENNReal) < prH fxJEvent ∧ prH fxJEvent < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨rfl, rfl, rfl, rfl⟩, ⟨hn2J, hn3J, hnBJ⟩, fxJEvent_pos, fxJEvent_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ
