/-
Profile J v2 (D109), the reduction lane, the final assembly at S: **the deployed soundness theorem at SU with the far
case's public facts discharged by `FarDepSJ.farFactsS_pin`, the census term discharged by the adaptive census at S
(`CenAS.J7CensusAS.bound`, FINDING 24) and the J7 bundle at S's later chain (`LC := laterChainR lrV2`)**.

* Units: the adaptive census adds `q·2^-128` (`CenAS`: one unit per query, as at v1), so the per-query units become
  `totQ + 4 + 8,220 = 43,433,392 ≤ 2^28` (**`units1`**); **`foldSU1`**: `εJB 3909225842 q + 4q·2^-128 +
  jfxEpsFarD (q + 15,719) ≤ q·2^-100 + 2^-95`. No constant change: the fixed part is unchanged.
* **`jrunTQ_le_εJB1G`**: `BundleLG.jrunTQ_leG` with the census part `≤ εCenJ qa + qa·2^-128`.
* **`badSU_leC`**: `FinalLG.badSU_leG` with that census term.
* **`cenSU_le`**: the census term at S's families read at the prover's statement (`FinASJ.aF … (aProj s0 A)`,
  `Vs := cfg.pubAt`, `Ics := FarDepSJ.icsDS hL20 cfg`) from `CenAS.J7CensusAS.bound`, for `X` pinned to the census
  table `CenFirstAS.xJS`.
* **`jDeployedSU_knowledgeSoundF`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU …)
  (q·2^-100 + 2^-95)`. Premises: public facts (`Lq < 2^64`, the domain and header pins against the export, the IN-C
  decoder's canonicity `hcan`, `hbij`); the J7 bundle `vd` (at `LC := laterChainR lrV2`, `ev := jcsEv`); the census
  data `cd` (`J7CensusAS` per prover) and the pin `hXf` of the bundle's matrix to the census table; `hPb`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `q = 2^70` the new folded units are below `q·2^28 + 2^33`; failure
control: per-query units `2^28 + 1` would exceed the per-query budget (`fx_units_over`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalLG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenAS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP Code
open ZK60.Assembly ZK60.StageX
open ZK60.Exec.StageV (IncV StageSeg)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.RunShape (ClassifyRunPublicP classifyModelP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1_circuitIff)
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU (jDeployedShieldProtocolSU)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSUX (extSU hExt_le_farSU)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (jEpW)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS ZeroInJS)
open ZK60.Lib.SegmentRun.JPrivacy.JExtractX (JRelX JRunSoundX knowledgeSound_of_runSoundX jRunSoundX_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsPix0 jcsPlane)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ (planesOk_of_jrelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (stmtFrames aProj aProj_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS (jcIxJ jcIxJ_hix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg aRunAccS FarFactsS farSU_le
  foldSU)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ (jfxEpsFarD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT (εJ95 εJ95_lt_one one_le_εJ95_of_ge)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleLG (J7DataTQG jrunTQ_le_εJBG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA tokA ZA ClA InSatA OutSatA jDeployedSU_opensOut_acc)

open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleLG (jrunTQ_leG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (runCen_le_εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (totQ totQ_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (totCB totCB_NC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (u28 u33)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepJ (jfxEpsFarD_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAS (J7CensusAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFirstAS (xJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS farFactsS_pin hs_of_domS hL_of_domS JHdrPinS decOS)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj_bounded)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ)

/-! ## 1. The units with the adaptive census term -/

/-- **The per-query units with the adaptive census term**: `totQ + 4 + 8,220 = 43,433,392 ≤ 2^28`. -/
theorem units1 : totQ + 4 + 8220 = 43433392 ∧ 43433392 ≤ 2 ^ 28 := by
  rw [totQ_eq]; norm_num

/-- **THE FOLD WITH THE ADAPTIVE CENSUS TERM**: the run term `εJB 3909225842 q`, the range and census terms `4·q`
units and the far term `jfxEpsFarD (q + 15,719)` together are at most `q·2^-100 + 2^-95`. -/
theorem foldSU1 (q : ℕ) :
    εJB 3909225842 q + ((4 * q : ℕ) : ℝ≥0∞) * uJ + jfxEpsFarD (q + 15719)
      ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  have h1 : εJB 3909225842 q + ((4 * q : ℕ) : ℝ≥0∞) * uJ + jfxEpsFarD (q + 15719)
      = (((q * (totQ + 4 + 8220) + (totCB 3909225842 + 129218400) : ℕ) : ℝ≥0∞)) * uJ := by
    unfold εJB
    rw [jfxEpsFarD_J]
    push_cast
    ring
  have h2 : (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95
      = (((q * 2 ^ 28 + 2 ^ 33 : ℕ) : ℝ≥0∞)) * uJ := by
    rw [← u28, ← u33]
    push_cast
    ring
  rw [h1, h2]
  refine mul_le_mul_left (Nat.cast_le.mpr ?_) uJ
  rw [totQ_eq, totCB_NC]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num)

/-! ## 2. The closed run bound with the adaptive census term -/

section Closed

variable {L : ℕ} {Sg : Sig} {K' : Type} [Field K'] [Algebra GF K']
  {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
  {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (LC : (HIn → Dig) → LaterCh) (U : K') (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
  (ev : (ℕ → K') → ℕ → ℕ → List K' → K') (X : (QB L → Dig) → ℕ → K')
  (b4 : (k : ℕ) → BlkInst4 K' L SrcC FP (S k) (Lay k))
  (InSat OutSat : (QB L → Dig) → Prop) (π : K' → GF) (ix : Ct × Cw → ℕ)
  {β : Type} (Adv : OC (QB L) Dig β) (segs : (QB L → Dig) → List Sg.Bytes) (qa : ℕ)
  {α : Type} (vOC : β → OC (QB L) Dig α)


open Classical in
/-- **`BundleLG.jrunTQ_le_εJBG` with the adaptive census term**: with the census part bounded by
`RunG.εCenJ qa + qa·2^-128`, the bound is `ConstJB.εJB 3909225842 qa + 4·qa·2^-128`. -/
theorem jrunTQ_le_εJB1G
    (vd : J7DataTQG LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC)
    (hqa : qa < 2 ^ 100)
    (Acc : (QB L → Dig) → Prop) (hAcc : ∀ G, Acc G → RunAcc E R B I BT JT blocks segs G)
    (hCen : prH (fun G : QB L → Dig => RunAcc E R B I BT JT blocks segs G
      ∧ ¬ CensusOK E R B I BT JT blocks segs U ev X G) ≤ εCenJ qa + (qa : ℝ≥0∞) * uJ) :
    prH (fun G : QB L → Dig => Acc G
        ∧ ¬ JRelD U key domain hs hL E R B I BT JT blocks segs ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ εJB 3909225842 qa + ((4 * qa : ℕ) : ℝ≥0∞) * uJ := by
  refine (jrunTQ_leG LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC vd hqa Acc
    hAcc).trans ?_
  have h4 : ((4 * qa : ℕ) : ℝ≥0∞) * uJ = ((3 * qa : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ := by
    push_cast; ring
  rw [h4]
  calc _ ≤ (qa : ℝ≥0∞) * ((ConstJT.runQ : ℕ) : ℝ≥0∞) * uJ + ((ConstJB.runCB 3909225842 : ℕ) : ℝ≥0∞) * uJ
          + ((3 * qa : ℕ) : ℝ≥0∞) * uJ + (εCenJ qa + (qa : ℝ≥0∞) * uJ) := add_le_add le_rfl hCen
    _ = ((qa : ℝ≥0∞) * ((ConstJT.runQ : ℕ) : ℝ≥0∞) * uJ + ((ConstJB.runCB 3909225842 : ℕ) : ℝ≥0∞) * uJ
          + εCenJ qa) + (((3 * qa : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ) := by ring
    _ ≤ _ := add_le_add (runCen_le_εJB 3909225842 qa) le_rfl

end Closed

/-! ## 3. One prover with the adaptive census term -/

section Final

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)

variable {Vi : IncV} {prt : RtPart}
  (Ics : ∀ s : ClsStmt Hdr, RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt)
  (LC : (HIn → Dig) → LaterCh) {K' : Type} [Field K'] [Fintype K'] [Algebra GF K'] (U : K') {SrcC FP : Type} (π : K' → GF)
  (ev : (ℕ → K') → ℕ → ℕ → List K' → K') {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α)
  (s0 : ClsStmt Hdr)

open Classical in
/-- **ONE PROVER, WITH THE ADAPTIVE CENSUS TERM** (`εCenJ q + q·2^-128`): for a `q`-query prover, `q < 2^100`, accepting while the strengthened relation fails at the
extractor `extSU` has probability at most `q·2^-100 + 2^-95`. -/
theorem badSU_leC (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100)
    (X : (QB Lq → Dig) → ℕ → K')
    (b4 : (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ k < blocks, (jb4Base b4 k).Pb = jcPbJ hR k)
    (vd : J7DataTQG LC (Sg := SigJ PB Vi prt) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
      (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      ev X b4 (InSatA Lq hL20 R cfg hs hL π s0 A X) (OutSatA Lq R π s0 A X) π jcIxJ
      (aProj s0 A) (aSg (aProj s0 A)) q vOC)
    (hCen : prH (fun G : QB Lq → Dig =>
      RunAcc (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        blocks (aSg (aProj s0 A)) G
      ∧ ¬ CensusOK (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        blocks (aSg (aProj s0 A)) U ev X G) ≤ εCenJ q + (q : ℝ≥0∞) * uJ)
    (ff : FarFactsS Lq R cfg Ics hs hL) :
    prH (fun G =>
        (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ JRelX R (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) True G
            (A.runLog G).1.1 (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1
              (A.runLog G).1.2))
      ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  let Jr : (QB Lq → Dig) → Prop := fun G =>
    JRelD U cfg.key cfg.domain hs hL
      (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
      (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      blocks (aSg (aProj s0 A)) ev X (jb4Base b4) (InSatA Lq hL20 R cfg hs hL π s0 A X) (OutSatA Lq R π s0 A X)
      π jcIxJ G
  let Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop :=
    fun _ _ _ G => Jr G
  -- the run part
  have hAcc : ∀ G, (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
      (A.runLog G).1.1 (A.runLog G).1.2 = true →
      RunAcc (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        blocks (aSg (aProj s0 A)) G :=
    fun G h => aRunAccS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB Ics s0 A G h
  have hrun := jrunTQ_le_εJB1G LC (vd := vd) (hqa := hq) (hAcc := hAcc) (hCen := hCen)
  -- the extraction part: on the close case `Jr` gives the zero condition and planes
  have hJ : ∀ G s, (A.runLog G).1.1 = some s → Jrel (A.runLog G).2 (some s) (A.runLog G).1.2 G →
      CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL s (A.runLog G).2 →
      ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL s (A.runLog G).2
      ∧ ∃ pl xC, ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ.PlanesOk R
        (jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
          (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key cfg.domain hs hL (A.runLog G).2 s)) s.verdict pl xC := by
    intro G s hst hjr hcl
    have hsOf : sOfA Lq s0 A G = s := by
      unfold sOfA
      rw [aProj_run]
      show ((A.run G).1).getD s0 = s
      rw [← OC.runLog_fst, hst, Option.getD_some]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hjr
    have h3' : jcsOutRel R π jcsPix0 s.verdict X G := by
      rw [← hsOf]
      exact h3
    have hcl' : ClA Lq hL20 R cfg hs hL s0 A G := by
      show CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
        cfg.key cfg.domain hs hL (sOfA Lq s0 A G) (A.runLog G).2
      rw [hsOf]
      exact hcl
    obtain ⟨hz, hpl⟩ := planesOk_of_jrelD (Sg := SigJ PB Vi prt) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
      (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      blocks (aSg (aProj s0 A)) ev hR π
      jcIxJ (jb4Base b4) (tokA Lq hL20 R cfg hs hL s0 A) s.verdict X (ZA Lq hL20 R cfg hs hL s0 A)
      (ClA Lq hL20 R cfg hs hL s0 A) G hPb (fun k _ q => jcIxJ_hix k q) ⟨h1, h2, h3', h4, h5⟩ hcl'
    have hz' : ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
        cfg.key cfg.domain hs hL s (A.runLog G).2 := by
      have hz0 : ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
          cfg.key cfg.domain hs hL (sOfA Lq s0 A G) (A.runLog G).2 := hz
      rw [hsOf] at hz0
      exact hz0
    have hpl0 : ZK60.Lib.SegmentRun.JRunSoundClosure.CloseExtJ.PlanesOk R
        (jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
          (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key cfg.domain hs hL (A.runLog G).2 (sOfA Lq s0 A G)))
        s.verdict (fun k => jcsPlane π jcsPix0 (X G) k) (fun i => jcsPlane π jcsPix0 (X G) blocks (R.row, i)) := hpl
    rw [hsOf] at hpl0
    exact ⟨hz', _, _, hpl0⟩
  have hext := hExt_le_farSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB cfg.key cfg.domain hs hL s0 A Jrel hJ
  have hfar := farSU_le Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB Ics hs hL ff s0 A q hA hq
  -- the split
  have hsplit : prH (fun G => (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ JRelX R (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) True G (A.runLog G).1.1
            (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))
      ≤ prH (fun G => (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true ∧ ¬ Jr G)
        + prH (fun G => (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true
          ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
          ∧ ¬ JRelX R (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
              (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2)) := by
    refine le_trans (prH_mono (fun G hG => ?_)) (prH_or_le _ _)
    obtain ⟨hv, hx⟩ := hG
    by_cases hj : Jr G
    · exact Or.inr ⟨hv, hj, fun h => hx ⟨trivial, h.2⟩⟩
    · exact Or.inl ⟨hv, hj⟩
  calc _ ≤ _ := hsplit
    _ ≤ (εJB 3909225842 q + ((4 * q : ℕ) : ℝ≥0∞) * uJ) + jfxEpsFarD (q + 15719) :=
        add_le_add hrun (hext.trans hfar)
    _ ≤ _ := foldSU1 q

/-! ## 3. The theorem -/

end Final

/-! ## 4. The census term at S's families read at the prover's statement -/

section Cen

/-- The geometry facts at `2^20 ≤ Lq` (public): `64 ≤ Lq`, the joint opening's start message, the salted fits. -/
theorem fit64S {Lq : ℕ} (h : 2 ^ 20 ≤ Lq) : 64 ≤ Lq := by omega

theorem fitJS {Lq : ℕ} (h : 2 ^ 20 ≤ Lq) : (startMsg (ascii ZK60.B6b.TowerExec.jointOpening)).length ≤ Lq :=
  le_trans ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.jointOpening_start_len (by omega)

theorem fitRS {Lq : ℕ} (h : 2 ^ 20 ≤ Lq) : 32 + 8 * ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ.sJ.lanes ≤ Lq :=
  le_trans (by decide) h

theorem fit2S {Lq : ℕ} (h : 2 ^ 20 ≤ Lq) : 32 + 8 * s2J.lanes ≤ Lq := le_trans CenLatJSJ.fitsS_2p20.1 h

theorem fit3S {Lq : ℕ} (h : 2 ^ 20 ≤ Lq) : 32 + 8 * s3J.lanes ≤ Lq := le_trans CenLatJSJ.fitsS_2p20.2.1 h

theorem fitBS {Lq : ℕ} (h : 2 ^ 20 ≤ Lq) : 32 + 8 * sBJ.lanes ≤ Lq := le_trans CenLatJSJ.fitsS_2p20.2.2.1 h

theorem fitMS {Lq : ℕ} (h : 2 ^ 20 ≤ Lq) : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ Lq :=
  le_trans CenLatJSJ.fitsS_2p20.2.2.2 h

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)

open Classical in
/-- **THE CENSUS TERM AT S, AT THE PROVER'S STATEMENT** (FINDING 24 closed): at S's families read at the prover's
statement (`Vs := cfg.pubAt`, `Ics := icsDS hL20 cfg`), for the census table `X` of the census data `c`,
`Pr[RunAcc ∧ ¬ CensusOK] ≤ εCenJ q + q·2^-128` for every `q < 2^100` (`CenAS.J7CensusAS.bound`). -/
theorem cenSU_le {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hdom : cfg.domain = jRunDomainBytes)
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100)
    (c : J7CensusAS Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
      (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw (icsDS hL20 cfg)
      (aProj s0 A) q)
    (X : (QB Lq → Dig) → ℕ → K')
    (hX : X = xJS U c.tg (fit64S hL20) (fitRS hL20) ((aProj s0 A).bind c.PreOC)) :
    prH (fun G : QB Lq → Dig =>
      RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G
      ∧ ¬ CensusOK (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) U jcsEv X G) ≤ εCenJ q + (q : ℝ≥0∞) * uJ := by
  subst hX
  refine le_trans (c.bound (aProj_bounded s0 hA) hq) (le_of_eq ?_)
  unfold εCenJ
  ring

end Cen

/-! ## 5. The theorem -/

section Thm

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)
  (hdom : cfg.domain = jRunDomainBytes) (hp : JHdrPinS cfg.hw)
  (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)

include hL64 hp hcan in
open Classical in
/-- **THE DEPLOYED SOUNDNESS THEOREM AT SU, ASSEMBLED**: `KnowledgeSound (classifyModelP R)
(jDeployedShieldProtocolSU …) (q·2^-100 + 2^-95)`, with the far case's public facts from the pins
(`farFactsS_pin`: `Lq < 2^64`, the domain and header pins, `hcan`), S's IN-C contract `icsDS hL20 cfg`, the census
term from the adaptive census at S (`cd`, `J7CensusAS` per prover, with the bundle's matrix pinned to its census table,
`hXf`), and the J7 bundle at S's later chain (`vd` at `LC := laterChainR lrV2`, `ev := jcsEv`). -/
theorem jDeployedSU_knowledgeSoundF {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {SrcC FP : Type} (π : K' → GF) {α : Type}
    (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α) (s0 : ClsStmt Hdr)
    (Xf : AdvS Hdr Lq → (QB Lq → Dig) → ℕ → K')
    (b4f : AdvS Hdr Lq → (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ A, ∀ k < blocks, (jb4Base (b4f A) k).Pb = jcPbJ hR k)
    (vd : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7DataTQG (laterChainR lrV2) (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain (hs_of_domS hdom)
        (hL_of_domS hdom hL20)
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        jcsEv (Xf A) (b4f A) (InSatA Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) π s0 A (Xf A))
        (OutSatA Lq R π s0 A (Xf A)) π jcIxJ (aProj s0 A) (aSg (aProj s0 A)) q vOC)
    (cd : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7CensusAS Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
        (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw
        (icsDS hL20 cfg) (aProj s0 A) q)
    (hXf : ∀ q (A : AdvS Hdr Lq) (hA : A.Bounded q) (hq : q < 2 ^ 100),
      Xf A = xJS U (cd q A hA hq).tg (fit64S hL20) (fitRS hL20) ((aProj s0 A).bind (cd q A hA hq).PreOC)) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) := by
  refine knowledgeSound_of_runSoundX R _ (shieldU1_circuitIff R hR hIn hOut hWeights)
    (jDeployedSU_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (by rw [shdU1_blks_length hR]; omega)
    (extSU Lq hL20 R cfg cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20))
    (fun _ _ _ _ => True) _ ?_
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · exact badSU_leC Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
      (icsDS hL20 cfg) (laterChainR lrV2) U π jcsEv vOC s0 A q hA hq (Xf A) (b4f A) (hPb A) (vd q A hA hq)
      (cenSU_le Lq hL20 R cfg U hbij hdom s0 A q hA hq (cd q A hA hq) (Xf A) (hXf q A hA hq))
      (farFactsS_pin Lq hL20 hL64 R cfg hdom hp hcan)
  · exact (jRunSoundX_one R _ (extSU Lq hL20 R cfg cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20))
      (fun _ _ _ _ => True) q A hA).trans (one_le_εJ95_of_ge (not_lt.mp hq))

end Thm

/-! ## Non-vacuity -/

/-- The component's non-vacuity: at `q = 2^70` the old range `q + 1 ≤ 2^64` fails and the folded units with the
adaptive census term, `q·(totQ + 4 + 8,220) + totCB + 129,218,400`, are below `q·2^28 + 2^33`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 2 ^ 70
  honestAccepts q := ¬ (q + 1 ≤ 2 ^ 64)
    ∧ q * (totQ + 4 + 8220) + (totCB 3909225842 + 129218400) < q * 2 ^ 28 + 2 ^ 33

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 70 : ℕ), rfl, by decide, by rw [totQ_eq, totCB_NC]; norm_num⟩

/-- **Failure control**: one more unit per query than the budget `2^28` breaks the fold at `q = 2^40`. -/
theorem fx_units_over : ¬ ((2 : ℕ) ^ 40 * (2 ^ 28 + 1) ≤ 2 ^ 40 * 2 ^ 28 + 2 ^ 33) := by norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ
