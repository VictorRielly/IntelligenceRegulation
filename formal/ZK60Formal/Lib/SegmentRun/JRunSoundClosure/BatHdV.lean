/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s53, option (a), part 3: **the `.first`
window's heads are NONEMPTY at S on every trace** (towards `FstMsg`'s second conjunct `m0`).

* **`towHd_ne`** (generic): heads that carry the tower chain's steps (`BatTwJ.TowHd`) are nonempty (the chain's first
  step is the parent's absorb, which fits);
* **`towHd_SXV`**: `BatHgS.towHd_SXF` with its `TowVR` input discharged: on every trace `T : TrGS ..`, every accepted
  block run `hw` and its source `hsc`, there are `tgt pt gens` with `TowHd` at S's objects. The triple is
  `BatHgG.towVR_ex`'s, from the recorded bind's draws (`BatRecT.bind_ws`) and the leaf-rule replay's acceptance at
  `cxJ` (`BatTwW.hacc_S`), both at the trace's block run;
* **`first_ne_S`**: hence the `.first` window's gated rung heads at the final pass are nonempty.

Named premises: as `BatHgS.towHd_SXF` (the standing public choices `h0`, `hs`, `hL`, `hhf`, `hL64`; the acceptance
`hw`, `hsc` and the trace `T` are run facts). None carries a conclusion. No probability bound; the constant does not
move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the step heads of a list starting with an absorb start with that absorb
(`fxHd_ok`); failure control: the empty list has no heads (`fxHd_nil`), so the parent's absorb is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHgS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecT
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdV

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP decodeTower NIt NItB)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JTower (JHd JSegP idxCnt nHeads liftN liftN_cons_fit geoAb startAb s2 t3Stps batStps)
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
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc (oRC expS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdS (mHS loGS hiGS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungGJ (rungHdG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowHd cxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towPre towStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSdP (cInS gOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatHgG (nHS)

/-! ## 1. Generic -/

section Gen

variable (H : HIn → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd) (pk : Dig)
  (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  (W : UInt64 → ℕ)

/-- The tower chain's step heads start with the parent's absorb. -/
theorem towStps_heads (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    Link.stpHeads 0 (towStps P o cx tgt pt gens)
      = .absorb (ascii "b6b-native-rung-parent") cx.toList
        :: Link.stpHeads 0 ((geoAb P.G ++ startAb P.G o) ++ (s2 P o tgt ++ (t3Stps pt gens ++ batStps P.wB))) := rfl

/-- **Heads carrying the tower chain's steps are nonempty** (module header). -/
theorem towHd_ne (hT : List (ItF R Ks L)) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (h : TowHd H domain pr P o pk R Ks off W hT tgt pt gens) : hT ≠ [] := by
  obtain ⟨rT, he, hok, hfit⟩ := h
  have hmem : TItem.absorb (ascii "b6b-native-rung-parent") (cxJ H domain pr P o pk).toList
      ∈ Link.stpHeads 0 (towStps P o (cxJ H domain pr P o pk) tgt pt gens) := by
    rw [towStps_heads]
    exact List.mem_cons_self
  have hF := hfit _ (Link.stpHeads_mem _ 0 _ hok _ hmem)
  intro h0
  rw [h0, List.map_nil] at he
  unfold nHeads at he
  rw [towStps_heads, liftN_cons_fit R L _ _ _ hF, List.cons_append] at he
  exact List.cons_ne_nil _ _ he.symm

end Gen

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (b0 : BlockSrc) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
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
local notation "BW" => b4SSw Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2

/-- S's first-rung segment parameters at block `k` at the PIN (`m2 = 69`, `wB = 551`). -/
local notation "PSk" k:max => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) 69 551

/-- S's first-rung expansion at the oracle. -/
local notation "exS" G:max => (expS (L := Lq) (cfg.pubAt sJ).tags
  (blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)).expandH (liftH G)

include hhf in
/-- **`towHd_SXF` WITH ITS `TowVR` INPUT DISCHARGED** (module header). -/
theorem towHd_SXV (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : ℕ) (hk : k < blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } k
      (hdrLenS cfg sJ k) G ((BW k).A.run G) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (key : Option Dig) :
    ∃ pk : Dig, cfg.key = some pk ∧ ∃ tgt pt gens,
      TowHd (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
        (oRC ((BW k).A.run G) acc pv sc (exS G) dfl) pk (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
        (offS (PSk k).kOpen (cInS cfg) (gOS cfg)) (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2))
        (rungHdG (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k).kOpen (cInS cfg) (gOS cfg))
            (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
            (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
          (PSk k).kOpen (Or.inr rfl)
          (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
            (c + offS (PSk k).kOpen (cInS cfg) (gOS cfg) (some (PSk k).kOpen))) 1 1 (nHS (PSk k))
          (mHS (PSk k)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k
          ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G))
        tgt pt gens := by
  obtain ⟨pk0, hpk0, hTow⟩ := BatHgS.towHd_SXF Lq hL20 cfg hhf sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn
    ioOut msX h64 hL2 e2 hL64 h0 hs hL G T k hk nE kO nT dT dA dP bga rs acc hw sc hsc pv dfl key
  -- the run conjuncts at the acceptance
  obtain ⟨sc', -, hsc', hfS, -, hwT, -, -, hsq, hdecR, -, -⟩ :=
    RDRc.runC_S Lq cfg sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hL20 hL64
      (SBHs2.d0F_hd0 b0) h0 k hk
      G (laterChainR lrV2) hs hL bga rs acc hw 69 pv dfl
  have hss : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
  subst hss
  -- the header identification and the tower at the trace's block run
  obtain ⟨hS1, hS2, hS3, haR, hhR⟩ := BatSrcS.hdrT_S Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE
    XE4 Rm
    ioIn ioOut msX h64 hL2 e2 G T k hk (laterChainR lrV2) (fHS cfg sJ (liftH G)) bga rs acc hw sc' hsc pv (exS G) dfl
  obtain ⟨hfr, htv, -, r, hr⟩ := BatTwT.tow_runG G (jpS cfg sJ) (laterChainR lrV2 (liftH G))
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt sJ))
    _ _ _ k _ _ _ _ (T.blk k hk)
  have hout := BatSrcS.out_S Lq hL20 cfg hhf sJ decOut (SBHs2.d0F b0) o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn
    ioOut msX h64 hL2 e2 G
    T k hk
  have hjo : ((BW k).A.run G).1.2 = some (T.blk k hk).proof := by
    rw [hout]
    exact hfr
  have hdec : ∀ fp' tail', decodeTower (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
      ((exS G) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).aRoot (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).hRoot)
      (T.blk k hk).proof = some (fp', tail') → fp' = (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).rung :=
    fun fp' tail' h => hdecR _ hjo fp' tail' h
  have hfS' : (firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt sJ)).fH (liftH G) (T.blk k hk).sc.1
      = firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k).G (PSk k).kOpen (cfg.pubAt sJ).nttLog (PSk k).z
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).src (exS G) := by
    rw [hS1]
    exact hfS
  rw [hfS', hS2, hS3, haR, hhR] at htv
  rw [hS2, hS3, haR, hhR] at hr
  -- the transcript
  have htM : (T.blk k hk).tM = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain (PSk k).key)
      (Link.stpsOps (ZK60.J.Blk.vSJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl)
        (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl).jo)) := by
    show (T.blk k hk).tM = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) ((BW k).A.run G)))
    rw [hout, BatOp.vSJ_recS cfg sJ (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) k rfl rfl rfl rfl]
    exact BatTwT.tM_traceG (rtSJ Lq hL20 cfg hhf (Pr.run G).1) (fun _ => 23) (jpS_hM cfg sJ) (jpS_hgeom cfg sJ)
      (fun G' k raw b p fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) sJ (Pr.run G).1 G' k raw b p fr fin h) T k hk
  -- the leaf-rule replay's acceptance at `cxJ` on the recorded draws, and the draws
  obtain ⟨b2, hb2⟩ := BatTwW.hacc_S cfg sJ (cntBS cfg k) 69 551 G (SBHs2.prMS cfg sJ k hk (BW k).jp rfl)
    (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk0 (laterChainR lrV2 (liftH G)) (exS G) (T.blk k hk).proof _
    (T.blk k hk).tM htM hwT hpk0 hsq hdec htv r hr
  have hws := BatRecT.bind_ws G cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl) (PSk k)
    (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) (T.blk k hk).tM htM hwT (PSk k).zB r hr
  obtain ⟨tgt, pt, gens, hV, -, -⟩ := BatHgG.towVR_ex lrV2 G cfg.domain (SBHs2.prMS cfg sJ k hk (BW k).jp rfl)
    (cfg.pubAt sJ).tags (PSk k) (oRC ((BW k).A.run G) acc pv sc' (exS G) dfl) pk0 (cfg.pubAt sJ).nttLog r b2 hws hb2
  exact ⟨pk0, hpk0, tgt, pt, gens, hTow tgt pt gens hV⟩

include hhf in
/-- **The `.first` window's gated rung heads at the final pass are nonempty** (module header). -/
theorem first_ne_S (hL64 : Lq < 2 ^ 64) (h0 : o0.1.1 = [])
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (T : TrGS Lq hL20 cfg sJ Pr G) (k : ℕ) (hk : k < blocks)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG (laterChainR lrV2) cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } k
      (hdrLenS cfg sJ k) G ((BW k).A.run G) bga rs acc)
    (sc : BlockSrc) (hsc : (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc)
    (pv : Dig × Dig × Dig) (dfl : FirstRungP) (key : Option Dig) :
    rungHdG (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey)
          (stepsF (fun _ => false) (KsT cfg.key (cfg.pubAt sJ).blockKey) Lq (offS (PSk k).kOpen (cInS cfg) (gOS cfg))
            (WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)) (SWDry3.hW_S (cInS cfg) (gOS cfg))
            (SWDry3.hW64_S (cInS cfg) (gOS cfg)))
          (PSk k).kOpen (Or.inr rfl)
          (fun c => WfS (cInS cfg) (gOS cfg) 7 69 551 (rsLat laterV2)
            (c + offS (PSk k).kOpen (cInS cfg) (gOS cfg) (some (PSk k).kOpen))) 1 1 (nHS (PSk k))
          (mHS (PSk k)) key (jpS cfg sJ) (nBS cfg sJ) (loGS cfg sJ) (hiGS cfg sJ) o0 k
          ((vOCSE2 cfg Lq sJ decOut (SBHs2.d0F b0) o0 nE kO nT dT dA dP (Pr.run G)).run G) ≠ [] := by
  obtain ⟨pk, -, tgt, pt, gens, h⟩ := towHd_SXV Lq hL20 cfg hhf sJ decOut b0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn
    ioOut msX h64 hL2 e2 hL64 h0 hs hL G T k hk nE kO nT dT dA dP bga rs acc hw sc hsc pv dfl key
  exact towHd_ne (h := h)

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- **A list starting with an absorb has that absorb as its first step head.** -/
theorem fxHd_ok : Link.stpHeads 0 [Link.Stp.ab [] [1]] = [.absorb [] [1]] := rfl

/-- **Failure control**: the empty list has no step heads. -/
theorem fxHd_nil : Link.stpHeads 0 ([] : List Link.Stp) = [] := rfl

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Link.Stp
  premises ss := ss = [Link.Stp.ab [] [1]]
  honestAccepts ss := Link.stpHeads 0 ss ≠ [] ∧ Link.stpHeads 0 ([] : List Link.Stp) = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Link.Stp.ab [] [1]], rfl, by rw [fxHd_ok]; exact List.cons_ne_nil _ _, fxHd_nil⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHdV
