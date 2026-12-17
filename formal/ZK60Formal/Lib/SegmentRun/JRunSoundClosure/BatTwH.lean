/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s `hTow` at S, part 11: **`BatTwW.towHd_termSW`
at S on every trace with every run premise discharged except the head-count prefix `hg`**.

At the PIN (`m2 = 69`, `wB = 551`, counter `cntBS cfg k`), S's block instance `b4SSw .. k` (prover `Pr`), the
acceptance `hw` at the bundle's first rung `fHS cfg sJ (liftH G)` (the form `evFirstG` gives), the source `sc` with
`srcEval … = some sc`, for every trace `T : TrGS .. Pr G`, at the FINAL pass `vOCSE2 ..`, the run header
`o := RDRc.oRC ((b4SSw .. k).A.run G) acc pv sc (exS G) d` and the trace's block run `Bk := T.blk k`
(frame, source claims and transcript of `hrec0`):

* `hgate` (`BatGtS.gate_SE2`), `hrec0` (`BatPr.recT_SE2`), `hcap` (`Bk`'s `156` values, `RDRc.runC_S`'s `wT`,
  `SBHs2.nBS_c`), `hd` / `hr` / `hv` (`BatTwT.tow_runG`: the trace's tower acceptance), `hd1` / `hdec` (`runC_S`'s
  decode conjunct at the stage's bytes, `BatSrcS.out_S`), `hsrc` / `hva` / `hvh` / `haR` / `hhR` (`BatSrcS.hdrT_S`),
  `htM` (`BatTwT.tM_traceG`, `BatOp.vSJ_recS`), `hwT` / `hpk` / `hsq` / `hwB` (`runC_S`), `hm2` (`idxCnt 275 275 = 69`);
* **`towHd_SX`**: `∃ pk, cfg.key = some pk ∧ ∀ tgt pt gens, TowVR … → TowHd …` (`FstBatS`'s `hTow` at S).

Remaining premises: `hg` (the head-count prefix of the `.first` heads on the record; OPEN), `h64` (the window's
constants fit `UInt64`; S's window constants), `hk` (the opening key is keyed), and the standing facts `hd0`, `h0`,
`hs`, `hL`, `hhf` (choices / public inputs, satisfiable by `SBHs2.d0F`, `SBDc.fxO`, `SWSdP.hpS_deployed`,
`FarDepSJ.hhf_of_pinS`); the acceptance `hw` and `hsc` come from the run. None carries a conclusion. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `idxCnt 275 275 = 69` (the PIN's `m2`); failure control: it is not `68`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSrcS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatPr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatOp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwH

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP decodeTower)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JTower (JHd)
open ZK60.Lib.SegmentRun.JTower (idxCnt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG towerVerifyG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sIS sJTS aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ vOCS hdrLenS nBS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGtS (TrGS gate_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr' : ℕ} {μ ι' : Type} [Fintype μ] [DecidableEq μ] [Fintype ι']
  (hR : ShieldU1Run R) (RD : JcRD Lq kr' μ ι') (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block instances with the salted W2 goodness `b4SSw ..`. -/
local notation "BW" => b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551

/-- S's first-rung expansion at the oracle. -/
local notation "exS" G:max => (expS (L := Lq) (cfg.pubAt sJ).tags
  (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)).expandH (liftH G)

/-- The PIN's `m2`: `idxCnt 275 275 = 69`. -/
theorem idx69 : idxCnt 275 275 = 69 := by decide

include hhf in
/-- **`FstBatS`'S `hTow` AT S ON EVERY TRACE, EXCEPT `hg`** (module header). -/
theorem towHd_SX (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : ℕ) (hk : k < blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } k
      (hdrLenS cfg sJ k) G ((BW k).A.run G) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP)
    (cIn gO : ℕ) (lat : List ℕ) (h64W : cIn + 28366 + gO + ((PSk k).G.k + 1 + 69) < 2 ^ 64)
    (Ks : Option Dig → Prop) [DecidablePred Ks] (S : Steps (ItF (fun _ => false) Ks Lq))
    (hks : Ks (some (PSk k).kOpen)) (sHd sEnt nH : ℕ) (key : Option Dig)
    (hg : gHdG S sHd sEnt nH (mHS (PSk k)) (runHd (fun _ => false) Ks Lq (some (PSk k).kOpen) hks
        (fun c => WfS cIn gO (PSk k).G.k 69 551 lat (c + offS (PSk k).kOpen cIn gO (some (PSk k).kOpen)))
        (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Pr.run G)).run G).2.getD k []))
      = (runHd (fun _ => false) Ks Lq (some (PSk k).kOpen) hks
        (fun c => WfS cIn gO (PSk k).G.k 69 551 lat (c + offS (PSk k).kOpen cIn gO (some (PSk k).kOpen)))
        (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Pr.run G)).run G).2.getD k [])).take (mHS (PSk k))) :
    ∃ pk : Dig, cfg.key = some pk ∧
    ∀ tgt pt gens, TowVR lrV2 (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (cfg.pubAt sJ).tags (PSk k)
        (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk tgt pt gens →
      TowHd (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
        (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk (fun _ => false) Ks (offS (PSk k).kOpen cIn gO)
        (WfS cIn gO (PSk k).G.k 69 551 lat)
        (rungHdG (fun _ => false) Ks S (PSk k).kOpen hks
          (fun c => WfS cIn gO (PSk k).G.k 69 551 lat (c + offS (PSk k).kOpen cIn gO (some (PSk k).kOpen))) sHd sEnt nH
          (mHS (PSk k)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k
          ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Pr.run G)).run G))
        tgt pt gens := by
  -- the run conjuncts at the acceptance
  obtain ⟨sc', -, hsc', hfS, -, hwT, pk, hpk, hsq, hdecR, hwB, -⟩ :=
    RDRc.runC_S Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64 hd0 h0 k hk
      G (laterChainR lrV2) hs hL bga rs acc hw 69 pv dfl
  have hss : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
  subst hss
  -- the header identification and the tower at the trace's block run
  obtain ⟨hS1, hS2, hS3, haR, hhR⟩ := BatSrcS.hdrT_S Lq hL20 cfg hhf sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm
    ioIn ioOut msX h64 hL2 e2 G T k hk (laterChainR lrV2) (fHS cfg sJ (liftH G)) bga rs acc hw sc' hsc pv (exS G) dfl
  obtain ⟨hfr, htv, ⟨fp, tail, hdT, hdD⟩, r, hr⟩ := BatTwT.tow_runG G (jpS cfg sJ) (laterChainR lrV2 (liftH G))
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt sJ))
    _ _ _ k _ _ _ _ (T.blk k hk)
  have hout := BatSrcS.out_S Lq hL20 cfg hhf sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 G
    T k hk
  have hjo : ((BW k).A.run G).1.2 = some (T.blk k hk).proof := by
    rw [hout]
    exact hfr
  -- the decoded first rung is the header's
  have hdec : ∀ fp' tail', decodeTower (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
      ((exS G) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot)
      (T.blk k hk).proof = some (fp', tail') → fp' = (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung :=
    fun fp' tail' h => hdecR _ hjo fp' tail' h
  have hfS' : (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)).fH (liftH G) (T.blk k hk).sc.1
      = firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog (PSk k).z
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).src (exS G) := by
    rw [hS1]
    exact hfS
  rw [hfS', haR, hhR] at hdD
  rw [hfS', hS2, hS3, haR, hhR] at htv
  have hd1 : fp = (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung := hdec fp tail hdD
  -- the transcript
  have htM : (T.blk k hk).tM = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain (PSk k).key)
      (Link.stpsOps (ZK60.J.Blk.vSJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl)
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).jo)) := by
    show (T.blk k hk).tM = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) ((BW k).A.run G)))
    rw [hout, BatOp.vSJ_recS cfg sJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) k rfl rfl rfl rfl]
    exact BatTwT.tM_traceG (rtSJ Lq hL20 cfg hhf (Pr.run G).1) (fun _ => 23) (jpS_hM cfg sJ) (jpS_hgeom cfg sJ)
      (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ (Pr.run G).1 G' k raw b p fr fin h) T k hk
  -- the cap
  have hcap : (T.blk k hk).sc.2.1.length + (T.blk k hk).sc.2.2.length ≤ nBS cfg sJ k := by
    rw [hS2, hS3, ← hwT, BatSI.jSegS_wT, SBHs2.nBS_c]
    norm_num
  have hchk : (PSk k).G.a.checks = 275 :=
    (BatPin.gfS_nums (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).2.2.1
  have hm2 : (PSk k).m2 = idxCnt (PSk k).G.a.checks (PSk k).G.a.checks := by
    rw [hchk, idx69]
    rfl
  refine ⟨pk, hpk, ?_⟩
  exact BatTwW.towHd_termSW cfg sJ (cntBS cfg k) 69 551 G Ks (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) hL20 hL64 cIn gO
    lat h64W (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk S hks sHd sEnt nH key (jpS cfg sJ) (nBS cfg sJ)
    (loGS cfg sJ) (hiGS cfg sJ) o0 k ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Pr.run G)).run G)
    (gate_SE2 Lq hL20 cfg hhf sJ decOut d0 o0 hL64 nE kO nT dT dA dP G Pr T k hk (fun _ => false) (fun _ => rfl) key)
    hg (nBS cfg sJ) (T.blk k hk).fr (T.blk k hk).sc (T.blk k hk).tM
    (BatPr.recT_SE2 Lq hL20 cfg hhf sJ decOut d0 o0 nE kO nT dT dA dP G Pr T k hk) hcap (fp, tail) hdT hd1 r hr
    haR hhR hS1 hS2 hS3 htM hwT hpk hsq hm2 hwB (laterChainR lrV2 (liftH G)) (exS G) (T.blk k hk).proof _ hdec htv

end AtS

/-! ## Non-vacuity -/

/-- The PIN's position count (module header). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = idxCnt 275 275
  honestAccepts n := n = 69 ∧ n ≠ 68

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(69 : ℕ), idx69.symm, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwH
