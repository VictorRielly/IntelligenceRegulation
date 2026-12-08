/-
Profile J v2 (D109), the J7 bundle at S, item 2 (session 4): **S's block parameter facts at `jPkR lrV2`** and the
frame decoder's shape at S's run record.

* `jPkR_cov2`: at two leaf rules, `jPkR` is the same covered W16R2 set (same layer, same public data);
  **`jPkR_geomV1`**, **`jPkR_defineV1`**: the leaf rule changes neither the geometry nor `define` (the v1 instance is
  `jPk`, `LeafRuleV1Eq.jPkR_eqV1`); **`jPkR_hPm`**: `M` is `maskFieldR lr tag 23`;
* the v1 facts at any leaf rule: `jPkR_hgt`, `jPkR_noLegacy`, `jPkR_hgeom`, `jPkR_hdefA`, `jPkR_hdefH`,
  `jPkR_geomL`, `jPkR_maskVec`;
* **`jBlkOpsG_fit`**: a block stage's operations fit `L ≥ 2^20` at ANY later chain (twin of `JRunInst.jBlkOps_fit`;
  the terminal is read only through `jTowerOps`);
* the decoder at a rule-`lr` record: **`decodeFrameR_ref`** (every frame `runStepsR lr H V` accepts is `jDecFrame`'s at
  block `k`'s geometry, its extent limits, `blockTowerCap` and the expansion `expandR lr H V.maskTag …`; twin of
  `RepInstG.decodeFrame_pub_ref`);
* at S (`J := SBInst.jpS cfg s`, the record `FinASJ.sRS cfg Ics s'` at ANY statement `s'`): **`jpS_hM`** (`MaskOps`),
  `jpS_hJt`, `jpS_hgeom`, `jpS_hdefA`, `jpS_hdefH`, **`sRS_hdecS`**, **`sRS_hd`**, **`sRS_hnB`** (the cap
  `SBRep.JcLenRepG` at `nB := jBlkLen …`), **`sRS_hfitB`**.

No premise carries a conclusion; every fact is proved. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture block `k = 3` the parameters at `lrV2` have the v1
geometry (23 slots, `M` vector at most `2^15`) and slot 0 has degree at least one; failure control: the slot count is
not `22`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRep
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinASJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 lrV1 jPkR shdU1_Pk0R covParamsW16R maskFieldR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq (jPkR_eqV1)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (runStepsR decodeInstalledJBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandR)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap maskColumns retainedMaskExtent)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0 shieldCal zeroPub)
open ZK60.RunShape.ShieldU1 (shieldExportU1)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh jBlockTowerG jTowerTermG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRep (JcLenRepG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sRS)
open ZK60.Exec.StageV (IncV)
open ZK60.ProtocolClassify (RtPart)

/-! ## 1. The per-block parameters at a leaf rule have v1's geometry and `define` -/

section Pk

variable (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)

/-- **At two leaf rules the parameters are the same covered set** (same layer, same public data). -/
theorem jPkR_cov2 (lr' : LeafRule) (k : ℕ) : ∃ (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)),
    jPkR lr tag ioIn ioOut co Rp k = jNoLeg (covParamsW16R lr tag ioIn ioOut co Ly Pb)
      ∧ jPkR lr' tag ioIn ioOut co Rp k = jNoLeg (covParamsW16R lr' tag ioIn ioOut co Ly Pb) := by
  classical
  unfold jPkR shdU1_Pk0R
  cases h1 : shieldExportU1[min k 25]? with
  | none => exact ⟨_, _, rfl, rfl⟩
  | some Ly =>
    cases h2 : Rp.blks[min k 25]? with
    | none => exact ⟨_, _, rfl, rfl⟩
    | some b =>
      by_cases hcal : b.cal = shieldCal Ly
      · exact ⟨Ly, cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) hcal) b.pub, by simp [hcal],
          by simp [hcal]⟩
      · exact ⟨Ly, zeroPub (shieldShape Ly), by simp [hcal], by simp [hcal]⟩

/-- The covered set's geometry at a leaf rule is v1's (one-sided `rfl`: the leaf rule's fields are not read). -/
theorem covParamsW16R_geom (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    (covParamsW16R lr tag ioIn ioOut co Ly Pb).geom
      = (ZK60.Exec.Block.Join.W16U1.Cover.covParamsW16 tag ioIn ioOut co Ly Pb).geom := rfl

/-- The covered set's `define` at a leaf rule is v1's (one-sided `rfl`). -/
theorem covParamsW16R_define (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) :
    (covParamsW16R lr tag ioIn ioOut co Ly Pb).define
      = (ZK60.Exec.Block.Join.W16U1.Cover.covParamsW16 tag ioIn ioOut co Ly Pb).define := rfl

/-- `jNoLeg`'s geometry reads only the geometry. -/
theorem jNoLeg_geom_congr {P Q : BlockParams} (h : P.geom = Q.geom) : (jNoLeg P).geom = (jNoLeg Q).geom := by
  show ({ P.geom with blk := ⟨0, 0, P.geom.blk.encCols, P.geom.blk.path⟩, aGroups := 0, hGroups := 0 } : Geom)
    = { Q.geom with blk := ⟨0, 0, Q.geom.blk.encCols, Q.geom.blk.path⟩, aGroups := 0, hGroups := 0 }
  rw [h]

/-- **The leaf rule does not change the geometry**: `jPkR lr`'s is `jPk`'s. -/
theorem jPkR_geomV1 (k : ℕ) : (jPkR lr tag ioIn ioOut co Rp k).geom = (jPk tag ioIn ioOut co Rp k).geom := by
  obtain ⟨Ly, Pb, e1, e2⟩ := jPkR_cov2 lr tag ioIn ioOut co Rp lrV1 k
  rw [← jPkR_eqV1, e1, e2]
  exact jNoLeg_geom_congr ((covParamsW16R_geom lr tag ioIn ioOut co Ly Pb).trans
    (covParamsW16R_geom lrV1 tag ioIn ioOut co Ly Pb).symm)

/-- **The leaf rule does not change `define`.** -/
theorem jPkR_defineV1 (k : ℕ) : (jPkR lr tag ioIn ioOut co Rp k).define = (jPk tag ioIn ioOut co Rp k).define := by
  obtain ⟨Ly, Pb, e1, e2⟩ := jPkR_cov2 lr tag ioIn ioOut co Rp lrV1 k
  rw [← jPkR_eqV1, e1, e2, jNoLeg_define, jNoLeg_define]
  exact (covParamsW16R_define lr tag ioIn ioOut co Ly Pb).trans
    (covParamsW16R_define lrV1 tag ioIn ioOut co Ly Pb).symm

/-- **`M` at a leaf rule is `maskFieldR lr tag 23`** at every block. -/
theorem jPkR_hPm (k : ℕ) : (jPkR lr tag ioIn ioOut co Rp k).maskVerify = maskFieldR lr tag 23 := by
  obtain ⟨Ly, Pb, e⟩ := SBInst.jPkR_cov lr tag ioIn ioOut co Rp k
  rw [e]
  rfl

theorem jPkR_slotShape (k i : ℕ) : slotShape (jPkR lr tag ioIn ioOut co Rp k) i = slotShape (jPk tag ioIn ioOut co Rp k) i := by
  unfold slotShape
  rw [jPkR_geomV1]

theorem jPkR_slotTerms (k i : ℕ) : slotTerms (jPkR lr tag ioIn ioOut co Rp k) i = slotTerms (jPk tag ioIn ioOut co Rp k) i := by
  unfold slotTerms
  rw [jPkR_geomV1]

theorem jPkR_hgt (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).geom.slots.length = (jPkR lr tag ioIn ioOut co Rp k).geom.terms.length := by
  rw [jPkR_geomV1]
  exact jPk_hgt tag ioIn ioOut co Rp k

theorem jPkR_noLegacy (k : ℕ) : NoLegacy (jPkR lr tag ioIn ioOut co Rp k).geom := by
  rw [jPkR_geomV1]
  exact jPk_noLegacy tag ioIn ioOut co Rp k

theorem jPkR_hgeom (k i : ℕ) (hi : i < (jPkR lr tag ioIn ioOut co Rp k).geom.slots.length) :
    1 ≤ (slotShape (jPkR lr tag ioIn ioOut co Rp k) i).2.2 := by
  rw [jPkR_slotShape]
  rw [jPkR_geomV1] at hi
  exact jPk_hgeom tag ioIn ioOut co Rp k i hi

theorem jPkR_hdefA (k s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (h : (jPkR lr tag ioIn ioOut co Rp k).define s hist dr = .ok df) : cmCount .a df.tabs = jCntA k s := by
  rw [jPkR_defineV1] at h
  exact jPk_hdefA tag ioIn ioOut co Rp k s hist dr df h

theorem jPkR_hdefH (k s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (h : (jPkR lr tag ioIn ioOut co Rp k).define s hist dr = .ok df) : cmCount .h df.tabs = jCntH k s := by
  rw [jPkR_defineV1] at h
  exact jPk_hdefH tag ioIn ioOut co Rp k s hist dr df h

theorem jPkR_maskVec (k : ℕ) : (jPkR lr tag ioIn ioOut co Rp k).geom.maskVec ≤ 2 ^ 15 := by
  rw [jPkR_geomV1]
  exact jPk_maskVec tag ioIn ioOut co Rp k

theorem jPkR_geomL (L : ℕ) (hL : 2 ^ 20 ≤ L) (k i : ℕ) (hi : i < (jPkR lr tag ioIn ioOut co Rp k).geom.slots.length) :
    56 + 16 * ((slotShape (jPkR lr tag ioIn ioOut co Rp k) i).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms (jPkR lr tag ioIn ioOut co Rp k) i ≤ L := by
  rw [jPkR_slotShape, jPkR_slotTerms]
  rw [jPkR_geomV1] at hi
  exact jPk_geomL tag ioIn ioOut co Rp L hL k i hi

theorem jPkR_slots (k : ℕ) : (jPkR lr tag ioIn ioOut co Rp k).geom.slots = ZK60.Exec.Block.W16R2.shieldSlots := by
  rw [jPkR_geomV1]
  exact jPk_slots tag ioIn ioOut co Rp k

end Pk

/-! ## 2. A block stage's operations fit at any later chain -/

section Fit

variable (H : HIn → Dig) {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **A block stage's operations fit `L ≥ 2^20` at ANY later chain** (twin of `JRunInst.jBlkOps_fit`). -/
theorem jBlkOpsG_fit (J : ℕ → JParams SrcC FP) (lc : LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ) {R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
    {segs : List Bytes} {binding : Dig} {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTowerG H lc tags cfg first) segs binding k tr c tr' c') (L : ℕ)
    (hL : 2 ^ 20 ≤ L) (hsh : CoreShape (J k).P.geom Bk.fr.1)
    (hgt : (J k).P.geom.slots.length = (J k).P.geom.terms.length)
    (hgeomL : ∀ i, i < (J k).P.geom.slots.length → 56 + 16 * ((slotShape (J k).P i).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms (J k).P i ≤ L)
    (hmv : (J k).P.geom.maskVec ≤ 2 ^ 15) (hca : Bk.acc.claims.a.length ≤ 2 ^ 15)
    (hch : Bk.acc.claims.h.length + 1 ≤ 2 ^ 15) :
    ∀ op ∈ jBlkOpsG H J lc tags cfg first mS Bk, op.len ≤ L := by
  obtain ⟨hva, hvh⟩ := blockRun_scG H J _ R segs binding k tr c tr' c' Bk
  intro op hop
  simp only [jBlkOpsG, List.mem_append] at hop
  rcases hop with ((h1 | h2) | h3) | h4
  · exact jRootOps_fit _ _ _ L hL op h1
  · exact ZK60.Exec.Link.slots_fit (J k).P ([], Bk.fr.1) L (by omega) (by simp) hsh hgt hgeomL op
      (List.mem_append_right _ h2)
  · exact ZK60.Exec.Link.mStps_fit (mS k) _ (by rw [hsh.2.2.1]; exact hmv) (by rw [hsh.2.2.2.1]; exact hmv) L hL
      op h3
  · refine jTowerOps_fit _ _ _ _ _ L hL ?_ ?_ op h4
    · rw [hva, List.length_map]
      exact hca
    · rw [hvh, List.length_append, List.length_map, List.length_singleton]
      exact hch

end Fit

/-! ## 3. The frame decoder at a rule-`lr` record -/

section Dec

variable (lr : LeafRule) {PublicBlock : Type}

/-- `jDecFrame` at block `k < blocks` at the rule-`lr` decoder's parameters is the rule-`lr` block decoder's result
mapped to the core and the tower's bytes. -/
theorem jDecFrameR_eq (H : HIn → Dig) (V : PublicInstance PublicBlock) (k : ℕ) (hk : k < blocks)
    (bytes : List UInt8) (b p : Dig) :
    jDecFrame (fun k => (V.blocksAt k).P.geom)
        (fun k => jLimit (V.blocksAt k).P.geom blocks (k + 1) (V.blocksAt k).revision2 blockTowerCap)
        (fun k => retainedMaskExtent (V.blocksAt k).P.geom)
        (expandR lr H V.maskTag (maskColumns (V.blocksAt k).P.geom)) blockTowerCap k bytes b p
      = match decodeInstalledJBlockR lr H V.maskTag (V.blocksAt k).P.geom (V.blocksAt k).revision2 ⟨k, hk⟩ b p bytes
          with
        | .ok (f, e) => some ((jCoreOf f, some f.tower), e)
        | .error _ => none := rfl

/-- **THE RULE-`lr` FRAME DECODER REFINES `jDecFrame`** at block `k`'s geometry and extent limits, `blockTowerCap` and
the oracle's rule-`lr` expansion at block `k`'s mask columns. -/
theorem decodeFrameR_ref (H : HIn → Dig) (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8) (b p : Dig)
    (r : (Core × Option (List UInt8)) × Dig) (h : (runStepsR lr H V).decodeFrame k bytes b p = some r) :
    jDecFrame (fun k => (V.blocksAt k).P.geom)
        (fun k => jLimit (V.blocksAt k).P.geom blocks (k + 1) (V.blocksAt k).revision2 blockTowerCap)
        (fun k => retainedMaskExtent (V.blocksAt k).P.geom)
        (expandR lr H V.maskTag (maskColumns (V.blocksAt k).P.geom)) blockTowerCap k bytes b p
      = some r := by
  by_cases hl : V.layoutOk k = true
  · by_cases hk : k < blocks
    · simp only [runStepsR, hl, guard, ↓reduceIte, hk, ↓reduceDIte] at h
      rw [jDecFrameR_eq lr H V k hk bytes b p]
      revert h
      rcases decodeInstalledJBlockR lr H V.maskTag (V.blocksAt k).P.geom (V.blocksAt k).revision2 ⟨k, hk⟩ b p bytes
        with e | ⟨f, e⟩
      · intro h
        cases h
      · intro h
        exact h
    · simp only [runStepsR, hl, guard, ↓reduceIte, hk, ↓reduceDIte] at h
      cases h
  · simp only [runStepsR, hl, guard, Bool.false_eq_true, ↓reduceIte] at h
    cases h

end Dec

/-! ## 4. At S -/

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- Block `k`'s parameters at S are `jPkR lrV2` at the configuration's instance (`rfl`). -/
theorem jpS_P (s : ClsStmt Hdr) (k : ℕ) :
    (jpS cfg s k).P = jPkR lrV2 cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening cfg.P₀.statement k := rfl

/-- The parameters do not depend on the statement (`rfl`). -/
theorem jpS_const (s s' : ClsStmt Hdr) : jpS cfg s = jpS cfg s' := rfl

/-- **`MaskOps` at S** (`M` is `maskFieldR lrV2 tag 23`). -/
theorem jpS_hM (s : ClsStmt Hdr) : MaskOps (jpS cfg s) (fun _ => 23) :=
  maskOps_of_maskFieldR lrV2 (jpS cfg s) (fun _ => cfg.P₀.stageTag) (fun _ => 23) (fun k => by
    rw [jpS_P]
    exact jPkR_hPm lrV2 _ _ _ _ _ k)

/-- The tower tags and configuration of every block at S (`rfl`). -/
theorem jpS_hJt (s : ClsStmt Hdr) (k : ℕ) : (jpS cfg s k).tags = (cfg.pubAt s).tags
    ∧ (jpS cfg s k).cfg = jCfgV2 (cfg.pubAt s).blockKey (cfg.pubAt s).nttLog := ⟨rfl, rfl⟩

theorem jpS_hgeom (s : ClsStmt Hdr) (k i : ℕ) (hi : i < (jpS cfg s k).P.geom.slots.length) :
    1 ≤ (slotShape (jpS cfg s k).P i).2.2 := by
  rw [jpS_P] at hi ⊢
  exact jPkR_hgeom lrV2 _ _ _ _ _ k i hi

theorem jpS_hdefA (s : ClsStmt Hdr) (k s' : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (h : (jpS cfg s k).P.define s' hist dr = .ok df) : cmCount .a df.tabs = jCntA k s' := by
  rw [jpS_P] at h
  exact jPkR_hdefA lrV2 _ _ _ _ _ k s' hist dr df h

theorem jpS_hdefH (s : ClsStmt Hdr) (k s' : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (h : (jpS cfg s k).P.define s' hist dr = .ok df) : cmCount .h df.tabs = jCntH k s' := by
  rw [jpS_P] at h
  exact jPkR_hdefH lrV2 _ _ _ _ _ k s' hist dr df h

theorem jpS_hgt (s : ClsStmt Hdr) (k : ℕ) :
    (jpS cfg s k).P.geom.slots.length = (jpS cfg s k).P.geom.terms.length := by
  rw [jpS_P]
  exact jPkR_hgt lrV2 _ _ _ _ _ k

theorem jpS_noLegacy (s : ClsStmt Hdr) (k : ℕ) : NoLegacy (jpS cfg s k).P.geom := by
  rw [jpS_P]
  exact jPkR_noLegacy lrV2 _ _ _ _ _ k

variable {L : ℕ} {Vi : IncV} {prt : RtPart}
  (Ics : ∀ s : ClsStmt Hdr, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt)

/-- **S's record's decoder at any statement `s'` refines `jDecFrame` at S's block geometry** (the oracle's rule-`lrV2`
expansion). -/
theorem sRS_decRef (s s' : ClsStmt Hdr) (G : QB L → Dig) (k : ℕ) (raw : List UInt8) (b p : Dig)
    (r : (Core × Option (List UInt8)) × Dig)
    (h : (sRS (Vi := Vi) (prt := prt) cfg Ics s' G).decodeFrame k raw b p = some r) :
    jDecFrame (fun k => (jpS cfg s k).P.geom)
        (fun k => jLimit (jpS cfg s k).P.geom blocks (k + 1) (jpS cfg s k).revision2 blockTowerCap)
        (fun k => retainedMaskExtent (jpS cfg s k).P.geom)
        (expandR lrV2 (liftH G) (cfg.pubAt s').maskTag (maskColumns (jpS cfg s k).P.geom)) blockTowerCap k raw b p
      = some r :=
  decodeFrameR_ref lrV2 (liftH G) (cfg.pubAt s') k raw b p r h

/-- **`hdecS` at S** (any statement of the record, the parameters `jpS cfg s`). -/
theorem sRS_hdecS (s s' : ClsStmt Hdr) (G : QB L → Dig) (k : ℕ) (raw : List UInt8) (b p : Dig)
    (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : (sRS (Vi := Vi) (prt := prt) cfg Ics s' G).decodeFrame k raw b p = some (fr, fin)) :
    fr.1.slots.length = (jpS cfg s k).P.geom.slots.length
      ∧ ∀ i sp, fr.1.slots[i]? = some sp
        → sp.rounds.length = (slotShape (jpS cfg s k).P i).1 + (slotShape (jpS cfg s k).P i).2.1 :=
  jDecFrame_shape (fun k => (jpS cfg s k).P) _ _ _ _ (jpS_hgt cfg s) (jpS_noLegacy cfg s) k raw b p fr fin
    (sRS_decRef cfg Ics s s' G k raw b p (fr, fin) h)

/-- The frame's core has the geometry's shape at S. -/
theorem sRS_core (s s' : ClsStmt Hdr) (G : QB L → Dig) (k : ℕ) (raw : List UInt8) (b p : Dig)
    (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : (sRS (Vi := Vi) (prt := prt) cfg Ics s' G).decodeFrame k raw b p = some (fr, fin)) :
    CoreShape (jpS cfg s k).P.geom fr.1 :=
  jDecFrame_core (fun k => (jpS cfg s k).P) _ _ _ _ (jpS_hgt cfg s) (jpS_noLegacy cfg s) k raw b p fr fin
    (sRS_decRef cfg Ics s s' G k raw b p (fr, fin) h)

variable {Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **`hd` at S**: every accepted block stage's slots have degree at least one, at any record whose decoder is S's at
some statement and ANY block tower. -/
theorem sRS_hd (s s' : ClsStmt Hdr) (G : QB L → Dig)
    (BT : ZK60.B6b.BlockTowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig (BlockSrc × List Fp2 × List Fp2)
      (List UInt8))
    {sg : List (List UInt8)} {b : Dig} {j : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun (sRS (Vi := Vi) (prt := prt) cfg Ics s' G) (jBlockSteps (liftH G) (jpS cfg s)) BT sg b j tr c tr'
      c') :
    ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (jpS cfg s j).P i).2.2 := by
  intro i hi
  obtain ⟨hsl, -⟩ := sRS_hdecS cfg Ics s s' G j _ _ _ _ _ Bk.hdec
  exact jpS_hgeom cfg s j i (hsl ▸ hi)

/-- **The cap at S** (`SBRep.JcLenRepG` at `nB := jBlkLen …`, an equality). -/
theorem sRS_hnB (s s' : ClsStmt Hdr) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (bc : BlockCfg)
    (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP) :
    JcLenRepG (sRS (Vi := Vi) (prt := prt) cfg Ics s') (jpS cfg s) LC tags bc fH (fun _ => 23)
      (jBlkLen (jpS cfg s) (fun _ => 23) jCntA jCntH) := by
  intro G sg b j _ tr c tr' c' Bk
  obtain ⟨hsl, hrd⟩ := sRS_hdecS cfg Ics s s' G j _ _ _ _ _ Bk.hdec
  exact le_of_eq (blockRun_ops_lengthG (liftH G) (jpS cfg s) (LC (liftH G)) tags bc (fH (liftH G)) (fun _ => 23)
    jCntA jCntH (jpS_hdefA cfg s) (jpS_hdefH cfg s) _ sg b j tr c tr' c' Bk hsl hrd)

/-- **`hfitB` at S**: every accepted block stage's operations fit `L ≥ 2^20`, at any later chain and first rung. -/
theorem sRS_hfitB (hL : 2 ^ 20 ≤ L) (s s' : ClsStmt Hdr) (G : QB L → Dig) (lc : LaterCh) (tags : Role → MTag)
    (bc : BlockCfg) (first : BlockSrc → FirstBlock FirstRungP) (mS : ℕ → ℕ)
    {sg : List (List UInt8)} {b : Dig} {j : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun (sRS (Vi := Vi) (prt := prt) cfg Ics s' G) (jBlockSteps (liftH G) (jpS cfg s))
      (jBlockTowerG (liftH G) lc tags bc first) sg b j tr c tr' c') :
    ∀ op ∈ jBlkOpsG (liftH G) (jpS cfg s) lc tags bc first mS Bk, op.len ≤ L := by
  have hsh := sRS_core cfg Ics s s' G j _ _ _ _ _ Bk.hdec
  obtain ⟨-, rs, accW, hW, ha, hh⟩ := blockRun_slotsG (liftH G) (jpS cfg s) _ _ sg b j tr c tr' c' Bk
  have hca := slotsLoop_claims (liftH G) (jpS cfg s j).P _ _ _ .a (jCntA j) (jpS_hdefA cfg s j) Bk.fr.1.slots [] 0 {}
    Bk.tH rs accW Bk.tS hW
  have hch := slotsLoop_claims (liftH G) (jpS cfg s j).P _ _ _ .h (jCntH j) (jpS_hdefH cfg s j) Bk.fr.1.slots [] 0 {}
    Bk.tH rs accW Bk.tS hW
  simp only [Claims4.get] at hca hch
  have hsl : Bk.fr.1.slots.length = 23 := by
    rw [hsh.1, jpS_P, jPkR_slots]
    rfl
  have hsA : sumFrom (jCntA j) 0 23 = 111 := ZK60.Exec.Link.cnt_sums_w16_shield.1
  have hsH : sumFrom (jCntH j) 0 23 + 1 = 45 := ZK60.Exec.Link.cnt_sums_w16_shield.2
  rw [hsl, hsA] at hca
  rw [hsl] at hch
  refine jBlkOpsG_fit (liftH G) (jpS cfg s) lc tags bc first mS Bk L hL hsh (jpS_hgt cfg s j) (fun i hi => by
      rw [jpS_P] at hi ⊢
      exact jPkR_geomL lrV2 _ _ _ _ _ L hL j i hi)
    (by rw [jpS_P]; exact jPkR_maskVec lrV2 _ _ _ _ _ j) ?_ ?_
  · rw [ha, hca]
    simp
  · rw [hh, hch]
    simp
    omega

end AtS

/-! ## 5. Non-vacuity -/

section NonVac

/-- The component's non-vacuity: at the fixture block `k = 3` (any opening check and run data) the parameters at
`lrV2` have v1's 23 slots, `M`'s vector is at most `2^15` and slot 0 has degree at least one; failure control: the
slot count is not `22`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = 3
  honestAccepts k := ∀ (tag : MTag) (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ClassifyRunPublicP shieldS0),
    (jPkR lrV2 tag 0 0 co Rp k).geom.slots.length = 23
    ∧ (jPkR lrV2 tag 0 0 co Rp k).geom.maskVec ≤ 2 ^ 15
    ∧ 1 ≤ (slotShape (jPkR lrV2 tag 0 0 co Rp k) 0).2.2
    ∧ (jPkR lrV2 tag 0 0 co Rp k).geom.slots.length ≠ 22

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  have h23 : ZK60.Exec.Block.W16R2.shieldSlots.length = 23 := by decide
  refine ⟨(3 : ℕ), rfl, fun tag co Rp => ⟨?_, jPkR_maskVec lrV2 tag 0 0 co Rp 3, ?_, ?_⟩⟩
  · rw [jPkR_slots]; exact h23
  · exact jPkR_hgeom lrV2 tag 0 0 co Rp 3 0 (by rw [jPkR_slots, h23]; decide)
  · rw [jPkR_slots, h23]; decide

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar
