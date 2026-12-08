/-
Profile J v2 (D109), the J7 bundle at S, the per-outcome facts of the block covers, part 3: **the installed parameter
facts of `D4R.jcBlk4NH_R` at S's parameters `jPkR lrV2 …`, and the per-outcome facts at S's block instances
`SBLs.b4SSw`**.

* At any leaf rule (the leaf rule changes only the opening-check fields): `jPkR_kindS` (slots `3`, `19`, `20`
  standalone), **`jPkR_defS`** (block `k < 26`'s `define` is `defineS` of the Shieldstral program at the layer's
  counts over the run's public tables; v1's `InstK4.jcPkAt_define` through `SBPar.jPkR_defineV1`), `jPkR_lscS`
  (`logupSumClaim`), `jPkR_hNs` (slot shapes at mask width `512`, v1's `AsmJR.jcNsJ` through `SBPar.jPkR_slotShape`);
* S's mask rows **`RmS`** (`M`'s decoded mask rows at `23` slots over the columns the salted extractor reads) and
  **`hlinS`** (`SBFm.msXS` reads every functional linearly on them, width `512`);
* **`hvR_S`**, **`hgdR_S`**, **`hvH_S`**, **`hgdH_S`**, **`hbr_S`**, **`hhr_S`**: `SBPo2`'s fields at `b4SSw … k`
  (`k < 26`), every installed parameter fact and instance equation DISCHARGED (`hxtE`, `hF4`, `hcs` by `rfl`), at the
  instance choices `ioIn := cfg.P₀.ioIn`, `ioOut := cfg.P₀.ioOut` (the block parameters' own).

Named premises (none carries a conclusion): the role data's `hρA`, `hVA` (J7's `BatRS.jcRJS_hρA` at `7 ≤ kr`,
`jcRJS_hVA`), the mask rows' linearity `hlin` (`hlinS` at the choice `Rm := RmS`, `msX := SBFm.msXS`), the empty
default header `h0` (for `hdec`, `SBIs.hdecS1`). `ownSatPo` shows them satisfiable at S's choices. No probability bound;
the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): slots `3`, `19`, `20` are standalone at every block of every rule-`lrV2`
parameter set; failure control: slot `2` is not (`D4RJ.jcRJ_fix`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPo2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AsmJR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4RJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run famsLogUpW16U1)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 laterChainR jPkR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcDofAR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.Layout (W16Layout W16Rels W16Lookups)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo (AccTJ4G)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2 (d4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (colsG cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ jcPbJ_hPk jcLyJ_mem)

/-! ## 1. The installed parameter facts at any leaf rule -/

section Pk

variable (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)

/-- Slots `3`, `19`, `20` are standalone at every block of `jPkR lr …`. -/
theorem jPkR_kindS (Rp : ClassifyRunPublicP shieldS0) (k : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).kind 3 = SlotKind.standalone
      ∧ (jPkR lr tag ioIn ioOut co Rp k).kind 19 = SlotKind.standalone
      ∧ (jPkR lr tag ioIn ioOut co Rp k).kind 20 = SlotKind.standalone := by
  obtain ⟨Ly, Pb, e⟩ := SBInst.jPkR_cov lr tag ioIn ioOut co Rp k
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

/-- **`hdef` at `jPkR lr …`, block `k < 26`**: `defineS` of the Shieldstral program at block `k`'s layer counts over the
run's public tables (`Rp = R`, `hR : ShieldU1Run R`). -/
theorem jPkR_defS (Rp R : ClassifyRunPublicP shieldS0) (hRp : Rp = R) (hR : ShieldU1Run R) (k : ℕ) (hk : k < 26) :
    (jPkR lr tag ioIn ioOut co Rp k).define
      = defineS (DefW16.progW16 (cfgU1 (jcLyJ k).cnA (jcLyJ k).cnM) ioIn ioOut)
        (pubsU1 (jcPbJ hR k) (shdP_bitLay (jcLyJ k)) (shdP_w16Pub (jcLyJ k) (jcPbJ hR k))
          (shieldShape (jcLyJ k)).nG) := by
  subst hRp
  rw [SBPar.jPkR_defineV1]
  exact FourCut.InstK4.jcPkAt_define (jcPbJ_hPk tag ioIn ioOut co hR k hk)

/-- `hls` at `jPkR lr …` (any layer counts). -/
theorem jPkR_lscS (Rp : ClassifyRunPublicP shieldS0) (k cnA cnM : ℕ) :
    (jPkR lr tag ioIn ioOut co Rp k).logupSumClaim = DefW16.logupSumW16 (cfgU1 cnA cnM) := by
  rw [BatSP.jPkR_lsc, BatSP.jPk_lsc]
  rfl

/-- `hNs` at `jPkR lr …` (mask width `512`). -/
theorem jPkR_hNs (Rp : ClassifyRunPublicP shieldS0) (k j : ℕ)
    (hj : j < (jPkR lr tag ioIn ioOut co Rp k).geom.slots.length) :
    0 < (slotShape (jPkR lr tag ioIn ioOut co Rp k) j).1 + (slotShape (jPkR lr tag ioIn ioOut co Rp k) j).2.1
      ∧ (slotShape (jPkR lr tag ioIn ioOut co Rp k) j).1 + (slotShape (jPkR lr tag ioIn ioOut co Rp k) j).2.1 < 64
      ∧ ((slotShape (jPkR lr tag ioIn ioOut co Rp k) j).1 + (slotShape (jPkR lr tag ioIn ioOut co Rp k) j).2.1)
        * (slotShape (jPkR lr tag ioIn ioOut co Rp k) j).2.2 + 2 ≤ 512 := by
  rw [SBPar.jPkR_slotShape]
  rw [SBPar.jPkR_geomV1] at hj
  exact AsmJR.jcNsJ tag ioIn ioOut co Rp k j hj

end Pk

/-! ## 2. S's mask rows -/

section Mask

variable {K : Type} [Field K] [Algebra GF K]

/-- **S's mask rows**: `M`'s decoded mask polynomials at `23` slots over the columns the salted extractor reads. -/
noncomputable def RmS (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K :=
  fun _ cu rt => Link.mRowX U 23 (colsG (cxS tag Lq h64) 23 cu.2.1 rt.2.1)

/-- **`hlin` at S's choice**: `SBFm.msXS` reads every functional linearly on `RmS`'s rows, width `512`. -/
theorem hlinS (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) :
    ∀ k cu rt, MLin U (SBFm.msXS U tag Lq h64 k cu rt) (RmS U tag Lq h64 k cu rt) 512 :=
  fun _ _ _ => Link.msOfTab_mlin U 23 _

end Mask

/-! ## 3. The per-outcome facts at S's block instances -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block `k`'s instance at the block parameters' own IO counts. -/
noncomputable abbrev bS (k : ℕ) : BlkInst4 K Lq BlockSrc FirstRungP (shieldShape (jcLyJ k)) (jcLayJ k) :=
  b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k

theorem bS_hsl (k : ℕ) :
    (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).jp.P.geom.slots
      = ZK60.Exec.Block.W16R2.shieldSlots := by
  show (jpS cfg sJ k).P.geom.slots = _
  rw [SBPar.jpS_P]
  exact SBPar.jPkR_slots lrV2 _ _ _ _ _ k

theorem bS_hdef (k : ℕ) (hk : k < 26) :
    (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).jp.P.define
      = defineS (DefW16.progW16 (cfgU1 (jcLyJ k).cnA (jcLyJ k).cnM) cfg.P₀.ioIn cfg.P₀.ioOut)
        (pubsU1 (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).Pb (jcLayJ k)
          (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).Bp
          (shieldShape (jcLyJ k)).nG) := by
  show (jpS cfg sJ k).P.define = _
  rw [SBPar.jpS_P]
  exact jPkR_defS lrV2 _ _ _ _ _ R cfg.hStmt₀ hR k hk

theorem bS_hNs (k j : ℕ)
    (hj : j < (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).jp.P.geom.slots.length) :
    0 < (slotShape (jpS cfg sJ k).P j).1 + (slotShape (jpS cfg sJ k).P j).2.1
      ∧ (slotShape (jpS cfg sJ k).P j).1 + (slotShape (jpS cfg sJ k).P j).2.1 < 64
      ∧ ((slotShape (jpS cfg sJ k).P j).1 + (slotShape (jpS cfg sJ k).P j).2.1)
        * (slotShape (jpS cfg sJ k).P j).2.2 + 2 ≤ 512 := by
  rw [SBPar.jpS_P]
  exact jPkR_hNs lrV2 _ _ _ _ _ k j hj

/-- `hdec` at S's block `k` (the diagonal form, `SBIs.hdecS1` at the block's base instance). -/
theorem bS_hdec (h0 : o0.1.1 = []) (LC : (HIn → Dig) → LaterCh) (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (k : ℕ) (G : QB Lq → Dig) :
    JBlockAccG LC cfg.key cfg.domain
        (jcJpH (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).jp fH G) k
        (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).hdrLen G
        ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G) →
      CoreCanon ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G).2
        ∧ CoreShape (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).jp.P.geom
          ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G).2 :=
  SBIs.hdecS1 Lq cfg sJ decOut d0 o0 P h0 k
    (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).base
    (fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2
      k G') rfl rfl LC fH G

end AtS

/-! ## 4. This lane's premises are satisfiable at S -/

section Sat

/-- **This lane's own premises hold at S's choices**: the role data `BatRS.jcRJS` at `kr = 7` meets `hρA` and `hVA`;
the mask rows `RmS` with `M`'s table `SBFm.msXS` meet `hlin` at width `512`; the empty-header default `SBDc.fxO` meets
`h0`. -/
theorem ownSatPo {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (tags : ZK60.B6b.TowerExec.Role → MTag)
    (dA dH nH : ℕ) (pos : Fin (2 ^ 21) → ℕ) (rows e Q : ℕ) :
    (∀ i s, (BatRS.jcRJS tags (2 ^ 20) (by norm_num) dA dH nH pos 7 rows e Q).isA
        ((BatRS.jcRJS tags (2 ^ 20) (by norm_num) dA dH nH pos 7 rows e Q).ρA i s).1 = true)
      ∧ (∀ cu rt, (BatRS.jcRJS tags (2 ^ 20) (by norm_num) dA dH nH pos 7 rows e Q).VA cu rt
        = (BatRS.jcRJS tags (2 ^ 20) (by norm_num) dA dH nH pos 7 rows e Q).VA (cu.1, [], []) (rt.1, none, none))
      ∧ (∀ k cu rt, MLin U (SBFm.msXS U tag (2 ^ 20) (by norm_num) k cu rt)
          (RmS U tag (2 ^ 20) (by norm_num) k cu rt) 512)
      ∧ SBDc.fxO.1.1 = [] :=
  ⟨BatRS.jcRJS_hρA tags (2 ^ 20) _ dA dH nH pos 7 rows e Q le_rfl, BatRS.jcRJS_hVA tags (2 ^ 20) _ dA dH nH pos 7 rows e Q,
    hlinS U tag (2 ^ 20) _, rfl⟩

end Sat

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: at every rule-`lrV2` parameter set slots `3`, `19`, `20` are standalone (the
fixture is the block index); failure control: slot `2` of the installed kind table is not standalone. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k < 26
  honestAccepts k := (∀ (tag : MTag) (ioIn ioOut : ℕ)
      (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0),
      (jPkR lrV2 tag ioIn ioOut co Rp k).kind 3 = SlotKind.standalone)
    ∧ shdP_slotKind 2 ≠ SlotKind.standalone

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), (by norm_num : (0 : ℕ) < 26), fun tag ioIn ioOut co Rp => (jPkR_kindS lrV2 tag ioIn ioOut co Rp 0).1,
    FourCut.D4RJ.jcRJ_fix⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3
