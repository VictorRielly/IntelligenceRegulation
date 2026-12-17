/-
Profile J v2 (D109), the J7 bundle at S: **the instance fact `hsq`, part 2: at S's actual objects** (the recording
pass `SBHBr.vOCS` at rule `lrV2`, block parameters `jpS` = `jPkR lrV2`, cap `nBS`, IN-C contract `FarDepSJ.icsDS`).

* `jPkR_draws`, `jpS_slots_len`, `jpS_shape`, `jpS_defOff`, **`nBS_c`** (`nBS k = 1551`), **`jpS_blk`** (block `j`'s
  computation emits `1091` squeezes and `1553` operations: `HdrSq.jcBlkSq` / `jcBlkLenD` at `jpS`), **`hdrLenS_eq`**
  (`hdrLenS k = 8 + 2 + inLen + k·1553 + 2`): the leaf rule changes none of v1's counts;
* **`vOCJsTG_hsq`**: `SBHs.vSingOCF_hsq` on J's recording pass `VSingT.vOCJsTG` (generic in the authenticator and the
  decoders), through `VSingT.vSingOCT_proj`;
* **`blkS_count`**: on every frame S's decoder (`SBAuS.decFrameOCA lrV2OC` at ANY statement) returns, the projected
  block computation `prj (TwTerm.blkOCJT …)` at `jpS`/`nBS` emits `1091` squeezes and `1553` operations
  (`TwTerm.prj_jcBlkOCT`, `SrcSkip.jcBlkOC_run_src` + `jcSrcOCs_run_eq`, `RunBrM4H.jcBlkOCS_count`, the frame shape
  from `SBPar.decodeFrameR_ref` / `jDecFrame_shape`), given the default source value's lengths `hd0`;
* **`hinS`**: IN-C's counts on every decoded segment at S (`RepSInv.jcInC_countL` at `icsDS`: every `JInSeg` has them);
* **`vOCS_hsq`**: block `k`'s recorded header at S, when it has length `hdrLenS k`, has exactly `inSq + k·1091`
  squeezes (`sqN` of the run header is `0`);
* **`hsqS_bi`**: `hsq` in `SBMp.cbM_coverG`'s form at any block instance whose prover and header length are S's block
  `k`'s; **`prMS`**: `M`'s profile `JMProf` at S's block `k < 26` (tag `cfg.P₀.stageTag`, `S = 23`, header length
  `hdrLenS k`, header squeezes `inSq + k·1091`), so `hpr` is `rfl` and `hPm` is `SBPar.jPkR_hPm`.

Named premises (none carries a conclusion): `hL20 : 2^20 ≤ Lq`; `hd0` (the bundle's default source value `d0` has
lengths `111` / `45`: a free choice, `d0F` below meets it); `h0 : o0.1.1 = []` (a free choice, as in `SBDc`);
`k < 26` for the profile. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the default `d0F` (all-zero lists of lengths `111` / `45`) meets `hd0`;
failure control: one value fewer in `A` does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHBr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunBrM4H
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepSInv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InNdSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutPadS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN sqN_append)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkSq jcBlkLenD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrRep (jBlksLen_const)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (w16shield_shape w16shield_defOff w16shield_len jcCnt_sums)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunBrM4H (jcBlkOCS_count)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq jcBlkOC_run_src)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSInv (jcInC_countL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutPadS (part_sq_le hpsDS)
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT jcTermOCHT prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs (vSingOCF_hsq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS)

/-! ## 1. S's block counts (the leaf rule changes none of v1's) -/

section Cnt

variable (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- The draws at a leaf rule are W16R2's. -/
theorem jPkR_draws (k : ℕ) : (jPkR lr tag ioIn ioOut co Rp k).draws = ZK60.Exec.Block.W16R2.shieldDraws := by
  obtain ⟨Ly, Pb, e⟩ := SBInst.jPkR_cov lr tag ioIn ioOut co Rp k
  rw [e]
  rfl

end Cnt

section CntS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS hdrLenS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

theorem jpS_slots_len (k : ℕ) : (jpS cfg sJ k).P.geom.slots.length = 23 := by
  rw [SBPar.jpS_P, SBPar.jPkR_slots]
  exact w16shield_len

/-- S's slot phase: `1,258` operations, `819` squeezes (v1's). -/
theorem jpS_shape (k : ℕ) :
    Link.shapeLen (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots = 1258
      ∧ Link.shapeSq (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots = 819 := by
  rw [SBPar.jpS_P, Link.shapeLen_eq, Link.shapeSq_eq, jPkR_draws, SBPar.jPkR_slots]
  exact w16shield_shape

theorem jpS_defOff (k : ℕ) : defOff (jpS cfg sJ k).P 0 23 = 1258 := by
  rw [SBPar.jpS_P, defOff_eq, jPkR_draws, SBPar.jPkR_slots]
  exact w16shield_defOff

/-- **S's per-block cap is `1551` at every block.** -/
theorem nBS_c (k : ℕ) : nBS cfg sJ k = 1551 := by
  show 16 + defOff (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots.length + (2 * 23 + 69)
      + (sumFrom (jCntA k) 0 (jpS cfg sJ k).P.geom.slots.length
        + (sumFrom (jCntH k) 0 (jpS cfg sJ k).P.geom.slots.length + 1) + 6) = 1551
  rw [jpS_slots_len, jpS_defOff, (jcCnt_sums k).1, (jcCnt_sums k).2]

theorem nBS_fun : nBS cfg sJ = fun _ => 1551 := funext (nBS_c cfg sJ)

/-- **Block `j`'s computation at S: `1091` squeezes, `1553` operations** (v1's `HdrRep.jcInst_blkSq` values). -/
theorem jpS_blk (j : ℕ) :
    jcBlkSq (jpS cfg sJ) (fun _ => 23) jCntA jCntH j = 1091
      ∧ jcBlkLenD (jpS cfg sJ) (fun _ => 23) jCntA jCntH j = 1553 := by
  have hs := jpS_shape cfg sJ j
  have hc := jcCnt_sums j
  have hn := jpS_slots_len cfg sJ j
  refine ⟨?_, ?_⟩
  · show 3 + Link.shapeSq (jpS cfg sJ j).P 0 (jpS cfg sJ j).P.geom.slots + (2 * 23 + 67)
        + (sumFrom (jCntA j) 0 (jpS cfg sJ j).P.geom.slots.length
        + (sumFrom (jCntH j) 0 (jpS cfg sJ j).P.geom.slots.length + 1)) = 1091
    rw [hs.2, hn, hc.1, hc.2]
  · show 2 + (16 + Link.shapeLen (jpS cfg sJ j).P 0 (jpS cfg sJ j).P.geom.slots
        + (2 * 23 + 69) + (sumFrom (jCntA j) 0 (jpS cfg sJ j).P.geom.slots.length
        + (sumFrom (jCntH j) 0 (jpS cfg sJ j).P.geom.slots.length + 1) + 6)) = 1553
    rw [hs.1, hn, hc.1, hc.2]

/-- **S's header lengths in closed form.** -/
theorem hdrLenS_eq (k : ℕ) : hdrLenS cfg sJ k = 8 + 2 + (jIncPart (pDS cfg)).len + k * 1553 + 2 := by
  unfold hdrLenS
  rw [nBS_fun, jBlksLen_const]

/-- IN-C's operation count at S is `602`. -/
theorem pDS_len : (jIncPart (pDS cfg)).len = 602 :=
  InNdSJ.jIncLen_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold cfg.P₀.inRow

/-- **`M`'s profile at S's block `k < 26`**, at any parameters whose block parameters are `jpS`'s: tag
`cfg.P₀.stageTag`, `S = 23`, header length `hdrLenS k`, header squeezes `inSq + k·1091`. -/
noncomputable def prMS {SrcC FP : Type} (k : ℕ) (hk : k < blocks) (J : JParams SrcC FP) (hP : J.P = (jpS cfg sJ k).P) : JMProf J where
  tag := cfg.P₀.stageTag
  S := 23
  hdrLen := hdrLenS cfg sJ k
  hdrSq := (jIncPart (pDS cfg)).sq + k * 1091
  hS := by norm_num
  hlen := by
    rw [hP, (jpS_shape cfg sJ k).1, hdrLenS_eq, pDS_len]
    have hk25 : k ≤ 25 := by
      have : blocks = 26 := rfl
      omega
    have : k * 1553 ≤ 25 * 1553 := Nat.mul_le_mul_right _ hk25
    have e : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  hsq := by
    rw [hP, (jpS_shape cfg sJ k).2]
    have h1 := part_sq_le (jIncPart (pDS cfg)) (hpsDS cfg)
    rw [pDS_len] at h1
    have hk25 : k ≤ 25 := by
      have : blocks = 26 := rfl
      omega
    have : k * 1091 ≤ 25 * 1091 := Nat.mul_le_mul_right _ hk25
    have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    omega

theorem prS_hdrLen {SrcC FP : Type} (k : ℕ) (hk : k < blocks) (J : JParams SrcC FP) (hP : J.P = (jpS cfg sJ k).P) :
    (prMS cfg sJ k hk J hP).hdrLen = hdrLenS cfg sJ k := rfl

theorem prS_hdrSq {SrcC FP : Type} (k : ℕ) (hk : k < blocks) (J : JParams SrcC FP) (hP : J.P = (jpS cfg sJ k).P) :
    (prMS cfg sJ k hk J hP).hdrSq = (jIncPart (pDS cfg)).sq + k * 1091 := rfl

/-- **`hPm` at `prMS`**: `M` is `maskFieldR lrV2 prMS.tag prMS.S`. -/
theorem prS_hPm {SrcC FP : Type} (k : ℕ) (hk : k < blocks) (J : JParams SrcC FP) (hP : J.P = (jpS cfg sJ k).P) :
    J.P.maskVerify = ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.maskFieldR lrV2 (prMS cfg sJ k hk J hP).tag
      (prMS cfg sJ k hk J hP).S := by
  rw [hP, SBPar.jpS_P]
  exact SBPar.jPkR_hPm lrV2 _ _ _ _ _ k

end CntS

/-! ## 2. `hsq` on J's recording pass -/

section J

variable {L : ℕ} {PB FPj : Type}

/-- **`vSingOCF_hsq` on J's recording pass** (generic in the authenticator and the decoders). -/
theorem vOCJsTG_hsq (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (inSq cS cL : ℕ)
    (hin : ∀ raw a p' d, (decIn raw a p').run G = some d →
      (inOpsJ Vi p cx0 d.1).length = (jIncPart p).len ∧ sqN (inOpsJ Vi p cx0 d.1) = inSq)
    (hc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → ∀ t,
      sqN ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1 = cS
        ∧ ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1.length = cL)
    (hcL : 0 < cL) (ho0 : o0.1.1 = []) (k : ℕ)
    (hlen : ((((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.1.1).getD
      k o0).1.1.length = hdr.length + 2 + (jIncPart p).len + k * cL + 2) :
    sqN ((((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.1.1).getD
      k o0).1.1 = sqN hdr + inSq + k * cS := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e] at hlen ⊢
  exact vSingOCF_hsq G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs inSq cS cL hin hc hcL ho0 k hlen

end J

/-! ## 3. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- **Block `j`'s projected computation at S on a decoded frame: `1091` squeezes, `1553` operations**, at any
authenticator, digests, tower data and first rung (the frame decoder at ANY statement `s'`). -/
theorem blkS_count (au : AuOC Lq) (bdig0 : ℕ → Dig) (d0 : BlockSrc × List Fp2 × List Fp2)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (tags : Role → MTag) (bc : BlockCfg)
    (F : FirstOCT Lq BlockSrc FirstRungP) (s' : ClsStmt Hdr) (G : QB Lq → Dig) (j : ℕ) (raw : List UInt8) (b p : Dig)
    (d : (Core × Option (List UInt8)) × Dig)
    (h : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s') j raw b p).run G = some d) (t : Tr) :
    sqN ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).1 = 1091
      ∧ ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).1.length = 1553 := by
  rw [decFrameOCA_run] at h
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (fun k => (jpS cfg sJ k).P) _ _ _ _ (SBPar.jpS_hgt cfg sJ)
    (SBPar.jpS_noLegacy cfg sJ) j raw b p d.1 d.2 (SBPar.decodeFrameR_ref lrV2 (liftH G) (cfg.pubAt s') j raw b p d h)
  have e : prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)
      = jcBlkOC (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ) (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0)
          (fun j' fr sc t' => prj (jcTermOCHT au tags bc F (nBS cfg sJ) j' fr sc t')) j d.1 t :=
    prj_jcBlkOCT _ _ _ _ _ _ _ (fun _ _ _ _ => rfl) j d.1 t
  rw [e, jcBlkOC_run_src G _ _ _ _ _ (jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0) _
    (fun j' fr' t' => jcSrcOCs_run_eq G _ _ d0 j' fr' t')]
  have hn := jpS_slots_len cfg sJ j
  have hd0' : d0.2.1.length = sumFrom (jCntA j) 0 (jpS cfg sJ j).P.geom.slots.length
      ∧ d0.2.2.length = sumFrom (jCntH j) 0 (jpS cfg sJ j).P.geom.slots.length + 1 := by
    rw [hn, (jcCnt_sums j).1, (jcCnt_sums j).2]
    exact hd0
  have hc := jcBlkOCS_count (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ) d0
    (fun j' fr sc t' => prj (jcTermOCHT au tags bc F (nBS cfg sJ) j' fr sc t')) jCntA jCntH (SBPar.jpS_hdefA cfg sJ)
    (SBPar.jpS_hdefH cfg sJ) j hd0' d.1 hsl hrd t G
  rw [(jpS_blk cfg sJ j).1, (jpS_blk cfg sJ j).2] at hc
  exact hc

/-- **IN-C's counts at S on every decoded segment** (`RepSInv.jcInC_countL` at `icsDS`; every `JInSeg` has them). -/
theorem hinS (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (s : ClsStmt Hdr) :
    ∀ raw a p' (d : JInSeg (viDS cfg) (pDS cfg) × Dig × Dig), (decOS Lq cfg s raw a p').run G = some d →
      (inOpsJ (viDS cfg) (pDS cfg) rcCx0 d.1).length = (jIncPart (pDS cfg)).len
        ∧ sqN (inOpsJ (viDS cfg) (pDS cfg) rcCx0 d.1) = (jIncPart (pDS cfg)).sq :=
  fun _ _ _ d _ => jcInC_countL lrV2 (viDS cfg) Lq hL20 (pDS cfg) _ (icsDS hL20 cfg s) rcCx0 d.1

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **`hsq` AT S'S RECORDING PASS**: block `k`'s recorded header, when it has S's header length `hdrLenS k`, has
exactly `inSq + k·1091` squeezes, at every input and oracle. -/
theorem vOCS_hsq (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (k : ℕ)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig)
    (hlen : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k) :
    sqN (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1 = (jIncPart (pDS cfg)).sq + k * 1091 := by
  unfold fOutT at hlen ⊢
  rw [hdrLenS_eq] at hlen
  have h := vOCJsTG_hsq G _ cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt b.1)
    (decOS Lq cfg b.1) _ (decOut b.1) _ (nBS cfg sJ) d0 _ _ _ o0 b.2 (jIncPart (pDS cfg)).sq 1091 1553
    (hinS Lq cfg hL20 G b.1)
    (fun j raw b' p' d hd t => blkS_count Lq cfg sJ _ _ d0 hd0 _ _ _ b.1 G j raw b' p' d hd t)
    (by norm_num) h0 k (by rw [jHdr_length]; exact hlen)
  have hh0 : sqN (clsHdrOf cfg.hw b.1) = 0 := clsHdrOps_sqN _ _ _
  rw [hh0, Nat.zero_add] at h
  exact h

/-- **`hsq` in `cbM_coverG`'s form** at any block instance whose prover is S's block `k`'s (at a prover `P`) and whose
header length is `hdrLenS k`, for any target `pq = inSq + k·1091`. -/
theorem hsqS_bi (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) {K : Type} [Field K] [Algebra GF K]
    {SrcC : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
    (k : ℕ) (bi : BlkInst K Lq SrcC FirstRungP S Lay)
    (hA : ∀ G, bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hhl : bi.hdrLen = hdrLenS cfg sJ k) (pq : ℕ) (hpq : pq = (jIncPart (pDS cfg)).sq + k * 1091)
    (LC : (HIn → Dig) → LaterCh) {SrcC' FP' : Type} (Jf : (QB Lq → Dig) → JParams SrcC' FP') :
    ∀ G₀ G' : QB Lq → Dig, JBlockAccG LC cfg.key cfg.domain (Jf G₀) k bi.hdrLen G' (bi.A.run G') →
      Link.sqN (bi.A.run G').1.1 = pq := by
  intro G₀ G' h
  have hl := h.1
  rw [hA, hhl] at hl
  rw [hA, hpq]
  exact vOCS_hsq Lq cfg sJ decOut d0 o0 hL20 hd0 h0 k (P.run G') G' hl

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- **A default source value meeting `hd0`** (all-zero lists of lengths `111` / `45`) at any source claim. -/
def d0F {SrcC : Type} (sc : SrcC) : SrcC × List Fp2 × List Fp2 :=
  (sc, List.replicate 111 Fp2.zero, List.replicate 45 Fp2.zero)

theorem d0F_hd0 {SrcC : Type} (sc : SrcC) : (d0F sc).2.1.length = 111 ∧ (d0F sc).2.2.length = 45 :=
  ⟨List.length_replicate .., List.length_replicate ..⟩

/-- The component's non-vacuity: `d0F` meets `hd0`; failure control: one value fewer in `A` does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 111
  honestAccepts n := (d0F ()).2.1.length = n ∧ (d0F ()).2.2.length = 45
    ∧ ¬ (List.replicate (n - 1) Fp2.zero).length = 111

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(111 : ℕ), rfl, (d0F_hd0 ()).1, (d0F_hd0 ()).2, ?_⟩
  rw [List.length_replicate]
  decide

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2
