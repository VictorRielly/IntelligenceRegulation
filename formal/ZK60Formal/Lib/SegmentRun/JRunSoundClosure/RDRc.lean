/-
D108, the S bundle's window system (the J7 instance lane), `FstBatS`'s run conjuncts, piece 2: **the run conjuncts
composed at S's acceptance** (`runC_S`).

* **`srcE_acc`**: on every acceptance `JAccWG` the block's source map succeeds on the accepted claims (the tower
  step's `srcEval` bind; generic);
* **`expS`**: S's first-rung expansion as an oracle computation: `expandH H = firstDecodeR lrV2 H tags G` (the
  decoder S's first rung `SBBr.firstS` installs), its run the privacy lane's `firstDecodeOC lrV2OC`, budget `firstWB`;
* **`oRC`**: the run header of block `k` at S: the run output, its roots, the acceptance's claim values, the source
  `sc` the acceptance computed, the decoded first rung `RDRn.rungD` (the previous digests are free);
* **`runC_S`**: at S's block instance `b4SSw .. k` with the acceptance at `{ (b4SSw .. k).jp with first := fHS cfg sJ
  (liftH G) }` (the form `evFirstG` gives), at `P := jSegS cfg.key kO n (cntBS cfg k) m2 551` with `kO`, `n` the public
  instance's block key and NTT log, and the instance's own profile `prMS cfg sJ k hkb (b4SSw .. k).jp rfl`: there is a
  source `sc` with `mapShieldClaims … = some sc` and `srcEval … = some sc`, the bundle's first rung at `sc` is
  `firstBlockR lrV2 … sc (expS ..).expandH` (`rfl`), `hd1`, `P.wT = |o.va| + |o.vh|`, `P.key = some pk`, the block
  counter is `P.cnt`, the decode conjunct, `P.wB = 1 + 2·|o.rung.cols|`, and `n2J P o = 3 + 2k + 1 + m2` (so `a₃ := 9 +
  n2J P o + 551` is a fixed parameter); every input of `RDRn.rung_shapeR` is discharged from the acceptance.

Named premises (none carries a conclusion): the acceptance `hw` (the first conjunct of `evFirstG`), the recording
pass's standing facts `hL20`, `hL64`, `hd0`, `h0`, `hs`, `hL` (as `RDJp.fstHdr_SS`). No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `rungD` at no tower bytes is the default rung (`fxRung_ok`); failure
control: a default rung with one column fails `wB = 551` (`fxRung_bad`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDRn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSG
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFirstW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP FirstGeo BlockCfg Role decodeTower)
open ZK60.Lib.SegmentRun.JTower (JHd JSegP n2J blkTr)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JTowerSound.W2HandJ (w2Hand_tv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatW2G (towerStepG_w2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (firstDecodeR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstDecodeOC firstDecodeOC_run firstDecodeOC_bounded firstWB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSI (jSegS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDRn (cntBS rungD)

/-! ## 1. The source on every acceptance; S's expansion; the run header -/

section Gen

variable {L : ℕ}

/-- **The block's source map succeeds on every acceptance** (the tower step's `srcEval` bind). -/
theorem srcE_acc {SrcC FP : Type} (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8)
    (J : JParams SrcC FP) (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2)
    (rs : List SlotRec) (acc : Acc) (h : JAccWG LC key domain J k hdrLen G out bga rs acc) :
    ∃ sc, J.srcEval acc.claims.a acc.claims.h J.P.logupSumClaim = some sc := by
  obtain ⟨-, -, t4, t5, bytes, t', -, -, -, -, hts⟩ := h
  obtain ⟨b2, w2Root, tail, hw⟩ := towerStepG_w2 (liftH G) (LC (liftH G)) J _ _ _ _ bytes t5 t' hts
  obtain ⟨sc, hsc, -⟩ := w2Hand_tv (liftH G) J _ _ _ _ _ bytes t5 b2 w2Root tail hw
  exact ⟨sc, hsc⟩

/-- **S's first-rung expansion as an oracle computation**: the decoder S's first rung installs, by the privacy
lane's queries at the v2 leaf rule. -/
def expS (tags : Role → MTag) (Gf : FirstGeo) : FirstExpandOC L where
  expandH H := firstDecodeR lrV2 H tags Gf
  oc := firstDecodeOC (lrV2OC (L := L)) tags Gf
  q := firstWB (lrV2OC (L := L)).bd Gf
  run_eq Gr a h b := firstDecodeOC_run (lrV2OC (L := L)) Gr tags Gf a h b
  bd a h b := firstDecodeOC_bounded (lrV2OC (L := L)) tags Gf a h b

theorem expS_expandH (tags : Role → MTag) (Gf : FirstGeo) (H : HIn → Dig) :
    (expS (L := L) tags Gf).expandH H = firstDecodeR lrV2 H tags Gf := rfl

end Gen

/-- **The run header at S**: the run output `jo`, its roots, the acceptance's claim values, the source `sc`, the
decoded first rung (default `d`); the previous digests `pv` are free. -/
def oRC (jo : JOut) (acc : Acc) (pv : Dig × Dig × Dig) (sc : BlockSrc)
    (ex : Dig → Dig → List UInt8 → Option FirstRungP) (d : FirstRungP) : JHd :=
  ⟨jo, jo.2.aRoot, jo.2.hRoot, acc.claims.a.map Block.ZClaim.value,
    acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero], pv.1, pv.2.1, pv.2.2, sc,
    rungD laterV2 (ex jo.2.aRoot jo.2.hRoot) jo.1.2 d⟩

/-! ## 2. The run conjuncts at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
  (bi : BlkInst4 K Lq BlockSrc FirstRungP S Lay)

/-- S's first-rung `JSegP` at block `k` (the public instance's block key and NTT log, the block counter `cntBS`,
`wB = 551`). -/
local notation "PSk" k:max m2:max => jSegS cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) m2 551

/-- S's first geometry. -/
local notation "GfS" => blockFirstGeometry (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog

/-- S's expansion at the oracle. -/
local notation "exS" G:max => (expS (L := Lq) (cfg.pubAt sJ).tags GfS).expandH (liftH G)

/-- **`FstBatS`'S RUN CONJUNCTS AT AN ACCEPTANCE OF S'S BLOCK `k`** (generic block instance `bi` with S's
parameters: `hA`, `hP`, `hsE`, `htg`, `hcf` are value equations of the instance; `P := jSegS cfg.key kO n (cntBS cfg
k) m2 551`, `pr := prMS cfg sJ k hkb bi.jp hP`, `o := oRC ..` with the acceptance's source `sc` and the decoded
rung). -/
theorem runC_G (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig)
    (hA : bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)) (hP : bi.jp.P = (jpS cfg sJ k).P)
    (hsE : bi.jp.srcEval = mapShieldClaims) (htg : bi.jp.tags = (cfg.pubAt sJ).tags)
    (hcf : bi.jp.cfg = jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain { bi.jp with first := fHS cfg sJ (liftH G) } k (hdrLenS cfg sJ k) G
      (bi.A.run G) bga rs acc)
    (m2 : ℕ) (pv : Dig × Dig × Dig) (d : FirstRungP) :
    ∃ sc : BlockSrc,
      mapShieldClaims acc.claims.a acc.claims.h bi.jp.P.logupSumClaim = some sc
      ∧ bi.jp.srcEval acc.claims.a acc.claims.h bi.jp.P.logupSumClaim = some sc
      ∧ fHS cfg sJ (liftH G) sc = firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k m2).G (PSk k m2).kOpen
          (cfg.pubAt sJ).nttLog (PSk k m2).z (oRC (bi.A.run G) acc pv sc (exS G) d).src (exS G)
      ∧ (∀ i, i < (bi.A.run G).2.slots.length → 1 ≤ (slotShape bi.jp.P i).2.2)
      ∧ (PSk k m2).wT = (oRC (bi.A.run G) acc pv sc (exS G) d).va.length
          + (oRC (bi.A.run G) acc pv sc (exS G) d).vh.length
      ∧ ∃ pk : Dig, (PSk k m2).key = some pk
        ∧ (blkTr cfg.domain (SBHs2.prMS cfg sJ k hkb bi.jp hP) (liftH G) (PSk k m2)
            (oRC (bi.A.run G) acc pv sc (exS G) d)).counter = UInt64.ofNat (PSk k m2).cnt
        ∧ (∀ bytes, (bi.A.run G).1.2 = some bytes → ∀ fp tail,
            decodeTower (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
              ((exS G) (bi.A.run G).2.aRoot (bi.A.run G).2.hRoot) bytes = some (fp, tail)
            → fp = (oRC (bi.A.run G) acc pv sc (exS G) d).rung)
        ∧ (PSk k m2).wB = 1 + 2 * (oRC (bi.A.run G) acc pv sc (exS G) d).rung.cols.length
        ∧ n2J (PSk k m2) (oRC (bi.A.run G) acc pv sc (exS G) d) = 3 + 2 * (PSk k m2).G.k + 1 + m2 := by
  -- the acceptance's source
  obtain ⟨sc, hsc⟩ := srcE_acc LC cfg.key cfg.domain _ k (hdrLenS cfg sJ k) G _ bga rs acc hw
  have hsc' : bi.jp.srcEval acc.claims.a acc.claims.h bi.jp.P.logupSumClaim = some sc := hsc
  have hms : mapShieldClaims acc.claims.a acc.claims.h bi.jp.P.logupSumClaim = some sc := by
    rw [← hsE]
    exact hsc'
  -- the standing facts of the accepted output (at the acceptance's parameters)
  have hA' : (RDJp.bi4F bi (fHS cfg sJ (liftH G))).A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G) := hA
  obtain ⟨hgood, hcs⟩ := BatGd.goodS_acc Lq cfg sJ decOut d0 o0 (RDJp.bi4F bi (fHS cfg sJ (liftH G))) G hL20 hL64
    hd0 h0 k hkb b hA' hP LC hs hL bga rs acc hw
  have hd1 : ∀ i, i < (bi.A.run G).2.slots.length → 1 ≤ (slotShape bi.jp.P i).2.2 := by
    intro i hi
    have hi' : i < (jpS cfg sJ k).P.geom.slots.length := by
      rw [← hP]
      exact lt_of_lt_of_eq hi hcs.1
    rw [hP]
    exact SBPar.jpS_hgeom cfg sJ k i hi'
  -- the header's squeezes and the slots' squeeze count
  have hsqN : Link.sqN (bi.A.run G).1.1 = (SBHs2.prMS cfg sJ k hkb bi.jp hP).hdrSq := by
    rw [SBHs2.prS_hdrSq]
    exact hgood.2.1
  have hsh : Link.fullSq bi.jp.P 0 (bi.A.run G).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots :=
    RunHdJ.goodOJ_hsh (SBHs2.prMS cfg sJ k hkb (RDJp.bi4F bi (fHS cfg sJ (liftH G))).jp hP) (bi.A.run G) hgood
      (by rw [show (SBHs2.prMS cfg sJ k hkb (RDJp.bi4F bi (fHS cfg sJ (liftH G))).jp hP).S = 23 from rfl]; norm_num)
  -- the bind's value count
  have h156 := BatSG.bat_len_shield LC cfg.key cfg.domain { bi.jp with first := fHS cfg sJ (liftH G) } hsE k (hdrLenS cfg sJ k) G _ bga rs acc hw
  -- the accepting tower verifier on the transcript after `vSJ`
  obtain ⟨bytes, t', hb, hv⟩ := BatRA.jAccWG_tvR lrV2 LC cfg.key cfg.domain bi.jp (fHS cfg sJ (liftH G)) k
    (hdrLenS cfg sJ k) G (bi.A.run G) bga rs acc (SBHs2.prMS cfg sJ k hkb bi.jp hP)
    (SBHs2.prS_hPm cfg sJ k hkb bi.jp hP) hd1
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) GfS (cfg.pubAt sJ).blockKey
    (cfg.pubAt sJ).nttLog true sc sc (exS G) (bi.A.run G).2.aRoot (bi.A.run G).2.hRoot
    (acc.claims.a.map Block.ZClaim.value) (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) hsc' rfl htg hcf rfl rfl
    rfl rfl hw
  obtain ⟨pk, hpk⟩ := RDRn.keyS cfg
  have hctr := RDRn.blkTr_ctrS cfg sJ k hkb bi.jp hP cfg.domain (liftH G) (PSk k m2) rfl
    (oRC (bi.A.run G) acc pv sc (exS G) d) hsqN hsh
  have hdec := RDRn.rungD_dec laterV2 ((exS G) (bi.A.run G).2.aRoot (bi.A.run G).2.hRoot) (bi.A.run G).1.2 d
  have hwT : (PSk k m2).wT = (oRC (bi.A.run G) acc pv sc (exS G) d).va.length
      + (oRC (bi.A.run G) acc pv sc (exS G) d).vh.length := h156.symm
  obtain ⟨hkr, hcols⟩ := RDRn.rung_shapeR lrV2 (liftH G) cfg.domain (SBHs2.prMS cfg sJ k hkb bi.jp hP)
    (LC (liftH G)) (cfg.pubAt sJ).tags (PSk k m2) (oRC (bi.A.run G) acc pv sc (exS G) d)
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (cfg.pubAt sJ).nttLog (exS G) _ bytes t' rfl rfl rfl rfl
    hwT pk hpk hctr (hdec bytes hb) hv
  exact ⟨sc, hms, hsc', rfl, hd1, hwT, pk, hpk, hctr, hdec,
    RDRn.wB_S cfg.key (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog (cntBS cfg k) m2 _ hcols,
    RDRn.n2J_of_shape _ _ hkr⟩

variable (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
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

theorem hdrLen_SSw (k : ℕ) : (BW k).hdrLen = hdrLenS cfg sJ k := rfl

/-- **`FstBatS`'S RUN CONJUNCTS AT S'S BLOCK INSTANCE `b4SSw .. k`** (`runC_G` with `hA` = `SBLs.b4SSw_run`, `hP`,
`htg`, `hcf` by `rfl`, `hsE` = `BatSI.b4SSw_srcEval`), the acceptance at the bundle's first rung `fHS cfg sJ (liftH
G)` (the form `evFirstG` gives), `pr := prMS cfg sJ k hkb (b4SSw .. k).jp rfl`. -/
theorem runC_S (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (h0 : o0.1.1 = []) (k : ℕ) (hkb : k < blocks) (G : QB Lq → Dig) (LC : (HIn → Dig) → LaterCh)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain { (BW k).jp with first := fHS cfg sJ (liftH G) } k (hdrLenS cfg sJ k) G
      ((BW k).A.run G) bga rs acc)
    (m2 : ℕ) (pv : Dig × Dig × Dig) (d : FirstRungP) :
    ∃ sc : BlockSrc,
      mapShieldClaims acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc
      ∧ (BW k).jp.srcEval acc.claims.a acc.claims.h (BW k).jp.P.logupSumClaim = some sc
      ∧ fHS cfg sJ (liftH G) sc = firstBlockR lrV2 (liftH G) (cfg.pubAt sJ).tags (PSk k m2).G (PSk k m2).kOpen
          (cfg.pubAt sJ).nttLog (PSk k m2).z (oRC ((BW k).A.run G) acc pv sc (exS G) d).src (exS G)
      ∧ (∀ i, i < ((BW k).A.run G).2.slots.length → 1 ≤ (slotShape (BW k).jp.P i).2.2)
      ∧ (PSk k m2).wT = (oRC ((BW k).A.run G) acc pv sc (exS G) d).va.length
          + (oRC ((BW k).A.run G) acc pv sc (exS G) d).vh.length
      ∧ ∃ pk : Dig, (PSk k m2).key = some pk
        ∧ (blkTr cfg.domain (SBHs2.prMS cfg sJ k hkb (BW k).jp rfl) (liftH G) (PSk k m2)
            (oRC ((BW k).A.run G) acc pv sc (exS G) d)).counter = UInt64.ofNat (PSk k m2).cnt
        ∧ (∀ bytes, ((BW k).A.run G).1.2 = some bytes → ∀ fp tail,
            decodeTower (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
              ((exS G) ((BW k).A.run G).2.aRoot ((BW k).A.run G).2.hRoot) bytes = some (fp, tail)
            → fp = (oRC ((BW k).A.run G) acc pv sc (exS G) d).rung)
        ∧ (PSk k m2).wB = 1 + 2 * (oRC ((BW k).A.run G) acc pv sc (exS G) d).rung.cols.length
        ∧ n2J (PSk k m2) (oRC ((BW k).A.run G) acc pv sc (exS G) d) = 3 + 2 * (PSk k m2).G.k + 1 + m2 :=
  runC_G Lq cfg sJ decOut d0 o0 (BW k) hL20 hL64 hd0 h0 k hkb (Pr.run G) G
    (SBLs.b4SSw_run Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G) rfl
    (BatSI.b4SSw_srcEval Lq cfg sJ decOut d0 o0 Pr U ev xJ hR rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 RD k)
    (SBLs.b4SSw_hTgs Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k) rfl
    LC hs hL bga rs acc hw m2 pv d

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The default first rung (no rounds, no columns). -/
def fxRung : FirstRungP := ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩

/-- **`rungD` at no tower bytes is the default rung.** -/
theorem fxRung_ok (ex : List UInt8 → Option FirstRungP) : rungD laterV2 ex none fxRung = fxRung := rfl

/-- **Failure control**: a rung with no column does not meet `wB = 551 = 1 + 2·|cols|`. -/
theorem fxRung_bad : (551 : ℕ) ≠ 1 + 2 * fxRung.cols.length := by decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := FirstRungP
  premises r := r.cols.length = 0
  honestAccepts r := rungD laterV2 (fun _ => none) none r = r ∧ (551 : ℕ) ≠ 1 + 2 * r.cols.length

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxRung, rfl, rfl, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDRc
