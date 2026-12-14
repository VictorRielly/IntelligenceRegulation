/-
Profile J v2 (D109), the reduction lane, census port at the salted leaf, layer 6: **the joint tower's later-rungs
bound at S** (twins of `LaterEvW.LaterRootQueries` / `LaterFactsE` and `LaterJointJ.W2GoodJ` /
`joint_later_of_runTrace` / `hLaterJ_inst`), at the rule-`lrV2` families `FamLJ.iRL lrV2`, `iBTL lrV2`,
`iJTL lrV2` (the J7 lane's) and the IN-C contract `RtIncLJ.RtIncL lrV2`.

* `LaterRootQueriesS`, **`LaterFactsES`**: the per-oracle facts at S (the root decodes and the Merkle query
  memberships at the salted encoding `CenXSJ.encS`; the first-rung values and chain facts are v1's, leaf-free);
* **`W2GoodJS`**: W2 goodness at `CenSrcSJ.Vw2AS` for every accepting `RunTrace` at the rule-`lrV2` families;
* **`joint_later_of_runTraceS`**: `RunAcc ∧ ¬ W2GoodJS` unpacked through `CenVerSJ.iJTL_verify` and
  `jointVerifyXR_ok_iff` into the decoded attachment, `bindJoint`, `firstJointR lrV2` and an accepting
  `laterChainR lrV2`;
* **`hLaterJ_instS`**: `Pr[RunAcc ∧ ¬ W2GoodJS] ≤ (qa·εmax + B + collBound (qa + nV) + collBound (qa + nV + 1)) +
  (εXo + 4·(collBound TV + (2TV² + 2TV)/|Dig|))`, v1's `hLaterJ_inst` bound unchanged, with `XwLS` (`xwLS_bound`).

Premises: v1's, with the salted fits `32 + 8·lanes ≤ L` (public geometry) in place of `8·lanes ≤ L`, and the facts
provider `hF` at `LaterFactsES`. None carries a conclusion. No new probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `LaterJointJ`'s positive-probability member `fxJEvent`
(`0 < prH fxJEvent < 1`) and the installed joint shapes' salted fit at `L = 2^20` (`32 + 8·lanes ≤ 2^20` for W2, W3,
BASE and BASE's mask); failure control: the fit fails at `L = 0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenLatXSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FamLJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterJointJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ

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
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm) (s2 s3 sB : Shp) (L : ℕ)

/-- **Root decodes and Merkle query coverage at S** (twin of `LaterEvW.LaterRootQueries`, the salted encoding) for W2, W3, BASE data, BASE mask (Closure A/B). -/
structure LaterRootQueriesS {γ β : Type} (tags : Role → MTag) (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2.lanes ≤ L)
    (hL3 : 32 + 8 * s3.lanes ≤ L) (hLB : 32 + 8 * sB.lanes ≤ L) (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L)
    (Adv : OC (QB L) Dig γ) (V : γ → OC (QB L) Dig β) (rW r3f rBf rMf : γ → Dig)
    (w2Root : Dig) (tail : LaterTail) (G : QB L → Dig) : Prop where
  hrW : rW (Adv.run G) = w2Root
  hr3f : r3f (Adv.run G) = tail.second.nextRoot
  hrBf : rBf (Adv.run G) = tail.third.nextRoot
  hrMf : rMf (Adv.run G) = tail.base.maskRoot
  hq2c : ∀ o ∈ tail.second.cols, ∀ hc : o.col.words.length = s2.lanes,
    ∀ v ∈ (encS tags L h64 s2.role s2.lanes hL2).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
      v ∈ OC.queries G (Adv.bind V)
  hq3c : ∀ o ∈ tail.third.cols, ∀ hc : o.col.words.length = s3.lanes,
    ∀ v ∈ (encS tags L h64 s3.role s3.lanes hL3).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
      v ∈ OC.queries G (Adv.bind V)
  hqd : ∀ c ∈ tail.base.cols, ∀ hc : c.data.words.length = sB.lanes,
    ∀ v ∈ (encS tags L h64 sB.role sB.lanes hLB).openQs G c.pos ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩,
      v ∈ OC.queries G (Adv.bind V)
  hqm : ∀ c ∈ tail.base.cols, ∀ hc : c.mask.words.length = (sB.withRole .baseMask).lanes,
    ∀ v ∈ (encS tags L h64 .baseMask (sB.withRole .baseMask).lanes hLm).openQs G c.pos ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩,
      v ∈ OC.queries G (Adv.bind V)

/-- **Combined flat later-window facts at one oracle at S** (twin of `LaterEvW.LaterFactsE`) (after `evLater` + `lj_dec` + `lj_log` are already unpacked). -/
structure LaterFactsES {ι W α γ β : Type}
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
  chain : LaterChainFacts J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 kB kk a2 b2a a3 b3a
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


/-- **Joint-tower W2 goodness (`W2GoodJ`)** at the `absAny` cut on `Adv.runLog`: for every accepting `RunTrace`
at `entryAt` and every decoded joint attachment whose `bindJoint` and `firstJoint` produce W2 batch `b2`, `b2` is
`BatchGood` for the `s2J` table extracted at `fr.nextRoot`. Shared midpoint between `hFirstJ` (Tower) and
`hLaterJ_inst` (Later Rungs). -/
def W2GoodJS (G : QB L → Dig) : Prop :=
  ∀ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
      (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G))
    (fr : LaterP) (tail : LaterTail) (trial child : Tr) (ws : List Fp2) (b2 : Batch),
    decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
    bindJoint (liftH G) V.jointKey shield3bOutJointGeo sites T.tr2 T.root T.wc = some (trial, child, ws) →
    firstJointR lrV2 (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr = some b2 →
    BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
      (ljCol s2J.width s2J.pads hn2J) b2
      (Vw2AS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (Adv.runLog G).2 fr.nextRoot)

/-- **Unpacking `RunAcc ∧ ¬ W2GoodJ`**: produces the decoded joint attachment, accepting `bindJoint`, `firstJoint`,
accepting `laterChain` on `shield3bOutJointGeo.later`, and `¬ BatchGood ... Vw2A`. -/
theorem joint_later_of_runTraceS (G : QB L → Dig)
    (_hAcc : RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
      blocks (fun G => Adv.run G) G)
    (hng : ¬ W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J G) :
    ∃ fr tail trial child ws b2 terminal,
      laterChainR lrV2 (liftH G) V.tags V.nttLog shield3bOutJointGeo.later fr.nextRoot b2 tail = some terminal
      ∧ ¬ BatchGood U (encLin (ptsK s2J.codeLog) (coefForm hn2J)) e2J (rowBits s2J.rowVars)
          (ljCol s2J.width s2J.pads hn2J) b2
          (Vw2AS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (Adv.runLog G).2 fr.nextRoot)
      ∧ ∃ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G)
            (iBTL lrV2 V G) (iJTL lrV2 V G) blocks (Adv.run G)),
          decodeJoint shield3bOutJointGeo T.proof = some (fr, tail)
          ∧ bindJoint (liftH G) V.jointKey shield3bOutJointGeo sites T.tr2 T.root T.wc = some (trial, child, ws)
          ∧ firstJointR lrV2 (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.wc child ws T.root fr = some b2
          ∧ T.trF = absorbTerminal (liftH G) trial terminal := by
  unfold W2GoodJS at hng
  push Not at hng
  obtain ⟨T, fr, tail, trial, child, ws, b2, hdec, hbind, hfirst, hbad⟩ := hng
  have hJT : ZK60.B6b.jointVerify (iJTL lrV2 V G) T.root T.wc T.proof T.tr2 = some T.trF := T.hJ
  rw [iJTL_verify lrV2 V G T.root T.wc T.proof fr tail T.tr2 hdec] at hJT
  obtain ⟨fr', tail', trial', child', ws', b2', terminal, hdec', hbind', hfirst', hlater, hterm⟩ :=
    (jointVerifyXR_ok_iff lrV2 (liftH G) V.tags (attachmentCfg V.jointKey V.nttLog) T.tr2 T.root T.wc T.proof
      T.trF).mp hJT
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
theorem hLaterJ_instS {α β : Type} (key : Option Dig) (domain : List UInt8)
    (hL : (startMsg domain).length ≤ L) (kB : Option Dig) (εmax : ENNReal) (sHd nH : ℕ)
    (V : PublicInstance PB) (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr)
    (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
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
    (hL2 : 32 + 8 * s2J.lanes ≤ L) (hL3 : 32 + 8 * s3J.lanes ≤ L) (hLB : 32 + 8 * sBJ.lanes ≤ L)
    (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P' => ljCsF U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLatS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
        (xLatUS V.tags L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
        (xLatS V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
        (xLatUS V.tags L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
        (xPair0S V.tags L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
        (xPair0S V.tags L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn P')
      ((ljCsF U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf
        a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
        (xLatS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
        (xLatUS V.tags L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
        (xLatS V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
        (xLatUS V.tags L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
        (xPair0S V.tags L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
        (xPair0S V.tags L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn []).map CSub.sk)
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
    (hF : ∀ G, RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) G → ¬ W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J G → ¬ Xo G →
      ∀ (fr : LaterP) (tail : LaterTail) (b2 b3 bB : Batch) (terminal : Tr) (ptarget2 ptarget3 : Fp2)
        (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
        replayR lrV2 (liftH G) V.tags V.nttLog ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3 →
        replayR lrV2 (liftH G) V.tags V.nttLog ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBaseR lrV2 (liftH G) V.tags sBJ tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsES J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ L R Ks off st hinj hst Wf hW hW64 V.tags h64 hL2 hL3 hLB hLm kB kk
          a2 b2a a3 b3a aB aP Wd () (Ar.run G) Adv Vx rW r3f rBf rMf fr.nextRoot b2 tail b3 bB ptarget2 ptarget3
          gens2 gens3 G)) :
    prH (fun G : QB L → Dig =>
      RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) G ∧ ¬ W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J G)
      ≤ ((qa : ENNReal) * εmax + B + collBound (qa + nV) Dig + collBound (qa + nV + 1) Dig)
        + (εXo + 4 * (collBound TV Dig + ((2 * TV * TV + (1 + 1) * TV : ℕ) : ENNReal) / Fintype.card Dig)) := by
  have hok : WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax nH () :=
    winOK_lj U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf a2 b2a a3
      b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv
      (xLatS V.tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) dVr
      (xLatUS V.tags L h64 U s2J.role s2J.codeLog s2J.rows s2J.lanes hL2) dur
      (xLatS V.tags L h64 U s3J.role s3J.codeLog s3J.rowVars s3J.rows s3J.lanes hL3) dVn
      (xLatUS V.tags L h64 U s3J.role s3J.codeLog s3J.rows s3J.lanes hL3) dun
      (xPair0S V.tags L h64 U sBJ.role sBJ.codeLog sBJ.lanes hLB) dDn
      (xPair0S V.tags L h64 U .baseMask sBJ.codeLog (sBJ.withRole .baseMask).lanes hLm) dMn
      R Ks off st hinj hst hW hW64
      (ljCsF_rbr U hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J B2J B3J Wf a2 b2a
        a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv _ dVr _ dur _ dVn _ dun _ dDn _ dMn
        hh2J henc2 hd2 h22 hmca2 hh3J henc3 hd3 h23 hmca3 hhBJ hAJ hcaB hencB hdB h2B heBA)
      ho0 ho1 ho2 ho3 ho4 hcap ha2 hM0 hs0 hsh nH hhb hwin
  have hfs := run_chain_sound_F (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd εmax
    (eF_le_one Wd εmax (fun _ => hok.e) (fun _ _ _ _ _ _ _ _ _ => rfl))
    (fun _ => hok.round) (fun _ => hok.stab) (fun _ => hok.cov)
    chs (fun _ => hchs) ℓ hℓ nV hnV B hB qa Ar hAr
  have hxw := xwLS_bound V.tags L h64 s2J s3J sBJ hL2 hL3 hLB hLm Adv rW r3f rBf rMf Vx TV hCmV
  have hsub : ∀ G,
      (RunAcc (iEH (entryAt base domain key hw s)) (iRL lrV2 V Ic) (iB V) (iI V) (iBTL lrV2 V) (iJTL lrV2 V)
        blocks (fun G => Adv.run G) G ∧ ¬ W2GoodJS U h64 hL2 key domain V base hw s Ic Adv e2J G) →
      (∃ w : Unit, ¬ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w (Ar.run G)).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
        ∧ Wd.St w ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
            ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)))
      ∨ (Xo G ∨ XwLS V.tags L h64 s2J s3J sBJ hL2 hL3 hLB hLm Adv rW r3f rBf rMf Vx G) := by
    intro G ⟨hAcc, hng⟩
    by_cases hXo : Xo G
    · exact Or.inr (Or.inl hXo)
    · obtain ⟨fr, tail, _, _, _, b2, terminal, hlater, hbad, _, _, _, _, _⟩ :=
        joint_later_of_runTraceS U h64 hL2 key domain V base hw s Ic Adv e2J G hAcc hng
      obtain ⟨b3, bB, hR2, hR3, hvB, ⟨point2, ptarget2, t22, coeff2, pos2, t32, gens2, hf2, hpos2, hg2⟩,
        ⟨point3, ptarget3, t23, coeff3, pos3, t33, gens3, hf3, hpos3, hg3⟩⟩ :=
        lj_decR lrV2 (liftH G) V.tags V.nttLog ⟨s2J, s3J, sBJ⟩ fr.nextRoot b2 tail terminal hlater
      have hP : ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
          = (Adv.runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
            (chs (Ar.run G))).runLog G).2 := by
        rw [hAdvA]; exact lj_log _ _ Ar chs fk G
      obtain ⟨hFE⟩ := hF G hAcc hng hXo fr tail b2 b3 bB terminal ptarget2 ptarget3 gens2 gens3 hR2 hR3 hvB
      have hcov := ljCoverXS U hU hbij J a₃F labF V.nttLog sJ mw tsOf s2J s3J sBJ hn2J hn3J hnBJ hq2J hq3J e2J e3J
        B2J B3J Wf a2 b2a a3 b3a kk eBJ hqBJ AJ eAJ aB aP hasMsgB labB relB hmP labP Adv V.tags h64 G
        ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2
        dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64 hL2 hL3 hLB hLm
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
        hFE.roots.hq2c hFE.roots.hq3c hFE.roots.hqd hFE.roots.hqm
      rcases hcov with hwinEv | hXw
      · exact Or.inl ⟨(), by rw [hP]; exact hwinEv⟩
      · exact Or.inr (Or.inr hXw)
  refine le_trans (jprH_mono hsub) ?_
  refine le_trans (jprH_or _ _) ?_
  exact add_le_add hfs (le_trans (jprH_or _ _) (add_le_add hXoB hxw))

end BoundS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ fxJEvent fxJEvent_pos fxJEvent_lt_one)

/-- The installed joint shapes' salted fits at `L = 2^20`. -/
theorem fitsS_2p20 : 32 + 8 * s2J.lanes ≤ 2 ^ 20 ∧ 32 + 8 * s3J.lanes ≤ 2 ^ 20 ∧ 32 + 8 * sBJ.lanes ≤ 2 ^ 20
    ∧ 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ 2 ^ 20 := by
  decide

/-- The component's non-vacuity: the installed joint shapes fit at `L = 2^20` and the positive-probability member
`fxJEvent` has `0 < prH fxJEvent < 1`; failure control: the W2 fit fails at `L = 0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := Lq = 2 ^ 20 ∧ ¬ (32 + 8 * s2J.lanes ≤ 0)
  honestAccepts Lq := (32 + 8 * s2J.lanes ≤ Lq ∧ 32 + 8 * s3J.lanes ≤ Lq ∧ 32 + 8 * sBJ.lanes ≤ Lq
      ∧ 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ Lq)
    ∧ (0 : ENNReal) < ZK60.prH fxJEvent ∧ ZK60.prH fxJEvent < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), ⟨rfl, by decide⟩, fitsS_2p20, fxJEvent_pos, fxJEvent_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ
