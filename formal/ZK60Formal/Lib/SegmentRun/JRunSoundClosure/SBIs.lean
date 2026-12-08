/-
Profile J v2 (D109), the J7 bundle at S: **the instance premises shared by the five block covers, discharged at S's
actual objects** (work item 2, the common part of `hcSc` / `hcRel` / `hcLk` / `hcIO` and `hcM`).

`SBMp.cbM_coverG` and `SBRk`'s `cbRel_coverG`, `cbLk_coverG`, `cbIO_coverG`, `cbSc_cover4G` all take, at a block
instance `bi` and `M`'s profile `pr`, the same instance premises `hpr`, `hPm`, `hgt`, `hgeomL`, `hdec`, `hsq`, `hlab`
(and `cbSc_cover4G` also `hgeom` with `d < gP`, `hjpos`; `SBRk`'s covers `81 ≤ L`). This file proves them at any block
instance whose prover, header length and block parameters are S's block `k`'s, with `pr := SBHs2.prMS`:

* **`hprS`**, **`hPmS`**, **`hgtS`**, **`hgeomLS`**, **`hgeomS`** (degrees at most `64 < gP`: W16R2's slots),
  **`hdecS1`** / **`hsqS1`** (`SBDc.hdecS_bi` / `SBHs2.hsqS_bi` at one oracle, the covers' form), **`hlabS`** (from a
  label rule refusing every label), **`hjposS`** (`9 < hdrLenS k`), `hL81S`.

Named premises (none carries a conclusion): `hL20`, `hd0`, `h0` (choices met by `SBHs2.d0F`, `SBDc.fxO`), the instance
value equations `hA`, `hhl`, `hjp`. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `9 < hdrLenS k` holds at the fixture header part `602` and block `0`
(`12 + 602 = 614`); failure control: a position `614` is not below it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMp
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBIs

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS prS_hPm hsqS_bi hdrLenS_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBDc (hdecS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
variable {K : Type} [Field K] [Algebra GF K]
  {SrcC : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

theorem hprS (k : ℕ) (hk : k < blocks) (bi : BlkInst K Lq SrcC FirstRungP S Lay) (hhl : bi.hdrLen = hdrLenS cfg sJ k)
    (hjp : bi.jp.P = (jpS cfg sJ k).P) : (prMS cfg sJ k hk bi.jp hjp).hdrLen = bi.hdrLen := hhl.symm

theorem hPmS (k : ℕ) (hk : k < blocks) (bi : BlkInst K Lq SrcC FirstRungP S Lay) (hjp : bi.jp.P = (jpS cfg sJ k).P) :
    bi.jp.P.maskVerify = maskFieldR lrV2 (prMS cfg sJ k hk bi.jp hjp).tag (prMS cfg sJ k hk bi.jp hjp).S :=
  prS_hPm cfg sJ k hk bi.jp hjp

theorem hgtS (k : ℕ) (bi : BlkInst K Lq SrcC FirstRungP S Lay) (hjp : bi.jp.P = (jpS cfg sJ k).P) :
    bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length := by
  rw [hjp]
  exact SBPar.jpS_hgt cfg sJ k

theorem hgeomLS (hL20 : 2 ^ 20 ≤ Lq) (k : ℕ) (bi : BlkInst K Lq SrcC FirstRungP S Lay)
    (hjp : bi.jp.P = (jpS cfg sJ k).P) :
    ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ Lq ∧ 55 + 16 * slotTerms bi.jp.P j ≤ Lq := by
  intro j hj
  rw [hjp] at hj ⊢
  refine ⟨SBPar.jpS_hgeom cfg sJ k j hj, ?_⟩
  rw [SBPar.jpS_P] at hj ⊢
  exact SBPar.jPkR_geomL lrV2 _ _ _ _ _ Lq hL20 k j hj

/-- `cbSc_cover4G`'s `hgeom` at S: degrees at most `64 < gP` (W16R2's slots). -/
theorem hgeomS (hL20 : 2 ^ 20 ≤ Lq) (k : ℕ) (bi : BlkInst K Lq SrcC FirstRungP S Lay)
    (hjp : bi.jp.P = (jpS cfg sJ k).P) :
    ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2 ∧ (slotShape bi.jp.P j).2.2 < gP
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ Lq ∧ 55 + 16 * slotTerms bi.jp.P j ≤ Lq := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := hgeomLS Lq cfg sJ hL20 k bi hjp j hj
  refine ⟨h1, ?_, h2, h3⟩
  rw [hjp] at hj ⊢
  rw [SBPar.jpS_P] at hj ⊢
  rw [SBPar.jPkR_slotShape]
  rw [SBPar.jPkR_geomV1] at hj
  have hs := jPk_slots cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening cfg.P₀.statement k
  rw [hs] at hj
  have hmem : ZK60.Exec.Block.W16R2.shieldSlots.getD j (0, 0, 0) ∈ ZK60.Exec.Block.W16R2.shieldSlots := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have h64 : ((jPk cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening cfg.P₀.statement k).geom.slots.getD j
      (0, 0, 0)).2.2 ≤ 64 := by
    rw [hs]
    exact InstGeo.shieldSlots_deg_le64 _ hmem
  exact lt_of_le_of_lt h64 InstGeo.jcInst_hdp

/-- `hdec` at one oracle (the covers' form) at an S block instance. -/
theorem hdecS1 (h0 : o0.1.1 = []) (k : ℕ) (bi : BlkInst K Lq SrcC FirstRungP S Lay)
    (hA : ∀ G, bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hhl : bi.hdrLen = hdrLenS cfg sJ k) (hjp : bi.jp.P = (jpS cfg sJ k).P) (LC : (HIn → Dig) → LaterCh)
    (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP) (G : QB Lq → Dig) :
    JBlockAccG LC cfg.key cfg.domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2 :=
  hdecS_bi Lq cfg sJ decOut d0 o0 h0 P k bi hA hhl (by rw [hjp]) LC (jcJpH bi.jp fH) G G

/-- `hsq` at one oracle (the covers' form) at an S block instance, at `prMS`. -/
theorem hsqS1 (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (k : ℕ)
    (hk : k < blocks) (bi : BlkInst K Lq SrcC FirstRungP S Lay)
    (hA : ∀ G, bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hhl : bi.hdrLen = hdrLenS cfg sJ k) (hjp : bi.jp.P = (jpS cfg sJ k).P) (LC : (HIn → Dig) → LaterCh)
    (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP) (G : QB Lq → Dig) :
    JBlockAccG LC cfg.key cfg.domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      Link.sqN (bi.A.run G).1.1 = (prMS cfg sJ k hk bi.jp hjp).hdrSq :=
  hsqS_bi Lq cfg sJ decOut d0 o0 hL20 hd0 h0 P k bi hA hhl _ rfl LC (jcJpH bi.jp fH) G G

/-- `hlab` from a label rule refusing every label. -/
theorem hlabS {SrcC' FP' : Type} {J : JParams SrcC' FP'} (pr : JMProf J) (Rw : List UInt8 → Bool)
    (hRw : ∀ l, Rw l = false) (out : JOut) :
    ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr out) → Rw l = false :=
  fun l _ _ => hRw l

/-- `cbSc_cover4G`'s `hjpos` at S: the fourth-cut position `9` is inside block `k`'s header. -/
theorem hjposS (k : ℕ) : 9 < hdrLenS cfg sJ k := by
  rw [hdrLenS_eq]
  omega

theorem hL81S (hL20 : 2 ^ 20 ≤ Lq) : 81 ≤ Lq := le_trans (by norm_num) hL20

end AtS

/-! ## Non-vacuity -/

/-- The component's non-vacuity: at IN-C's `602` operations and block `0` the header length `12 + 602 + 0 = 614`
exceeds the fourth-cut position `9`; failure control: a position `614` does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 602
  honestAccepts n := 9 < 8 + 2 + n + 0 * 1553 + 2 ∧ ¬ 614 < 8 + 2 + n + 0 * 1553 + 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(602 : ℕ), rfl, by norm_num, by norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBIs
