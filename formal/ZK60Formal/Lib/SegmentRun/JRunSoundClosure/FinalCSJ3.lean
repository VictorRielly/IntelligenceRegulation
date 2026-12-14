/-
Profile J v2 (D109), the reduction lane, ruling J7c-1: **the deployed theorem at SU over the restated bundle
(`BundleSG.J7DataTQS`: guarded covers, side allowance)**, the side allowance's exact units at S, and the D105 check.

* (c) **`inOffS`**: IN-C's opening replay offset at S is `1 + (|hdr| + (2 + inLen)) = 1 + (8 + (2 + 602)) = 613`
  (the stage prover's budget in `StageOpen.BndI.jso_bndI` is `qa + 613`). **`jsoIn_unitsS`**: `jsoEpsIn (qa + 613) =
  (qa·17,039,364 + 10,462,169,496)·2^-128`; `jsoOut_unitsS o`: `jsoEpsOut (qa + o) = (qa + o + 1)·15,728,644·2^-128`
  (OUT-C's offset `o` is `613 + Σ_k qb k`, at least `613`).
* (a) **`side_fitS`**: for EVERY `q`, the two openings at S's offsets are exactly the old `q = 0` charges inside `sideN`
  plus the allowance `(32,768,008·q + 613·17,039,364 + o·15,728,644)·2^-128`; so `hSide` at
  `εS q := (sQ·q + sF)·2^-128` with `sQ = 32,768,008`, `sF = 613·17,039,364 + o·15,728,644` holds for the openings at
  every `q` (the remaining side events keep their old budget in `sideN`).
* **`fitQ_S`**: the per-query units become `43,433,392 + 32,768,008 = 76,201,400 ≤ 2^28`. **`fixed_overS`**: for every
  `o ≥ 613` the fixed part `7,163,982,166 + 613·17,039,364 + o·15,728,644 ≥ 27,250,771,070 > 2^33`: D105's fixed part is
  EXCEEDED (FOR VICTOR).
* `jrunTQ_le_εJB1S`, **`badSU_leS`**, `foldS`: one prover, bound `(q·(totQ + 4 + 8,220 + sQ) + (totCB + 129,218,400 +
  sF))·2^-128`.
* **`jDeployedSU_knowledgeSoundF3`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU …) εF3` with
  `εF3 q = (q·(totQ + 4 + 8,220 + sQ) + (totCB 3909225842 + 129,218,400 + sF))·2^-128 + [2^100 ≤ q]`, for any
  allowance `sQ`, `sF`. **`jDeployedSU_knowledgeSoundF3D`**: D105's form `q·2^-100 + 2^-95` when
  `totQ + 4 + 8,220 + sQ ≤ 2^28` and `totCB + 129,218,400 + sF ≤ 2^33`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `o = 613` the per-query units fit `2^28` while the fixed part exceeds
`2^33` (the decision's witness); failure control `fx_old_fits`: without the allowance (the old budget) it fits.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BundleSG
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FoldGenJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InNdSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ3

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg aRunAccS FarFactsS farSU_le
  foldSU)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSG (J7DataTQS jrunTQ_leS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitJS fitRS fit2S fit3S fitBS fitMS foldSU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (tgS kJS XfS cenSU_le2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenOpAS (J7CenOpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FoldGenJ (u126_units)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jsoEpsIn jsoEpsIn_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndO (jsoEpsOut jsoEpsOut_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT (one_le_εJ95_of_ge)
open ZK60.B6b.TowerExec (Role LaterP SiteJ)

/-! ## 1. The side allowance at S, in units (ruling J7c-1 (a), (c)) -/

section Units

/-- **IN-C's opening replay offset at S**: `1 + (|hdr| + (2 + inLen)) = 613` (the header's `8` operations, IN-C's
`602`). -/
theorem inOffS {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) :
    1 + ((clsHdrOf hw s).length + (2 + (jIncPart (pDS cfg)).len)) = 613 := by
  have h := InNdSJ.jIncLen_S lrV2 cfg.P₀.stageTag cfg.P₀.statement cfg.P₀.embeddingDigest cfg.P₀.embeddingFold
    cfg.P₀.inRow
  have h' : (jIncPart (pDS cfg)).len = 602 := h
  rw [h', clsHdrOf, clsHdrOps_length]

/-- **IN-C's opening bound at S's offset, in units**: `(qa·17,039,364 + 10,462,169,496)·2^-128`. -/
theorem jsoIn_unitsS (qa : ℕ) :
    jsoEpsIn (qa + 613) = ((qa * 17039364 + 10462169496 : ℕ) : ℝ≥0∞) * uJ := by
  rw [jsoEpsIn_eq, u126_units]
  push_cast
  ring

/-- **OUT-C's opening bound at offset `o`, in units**: `(qa + o + 1)·15,728,644·2^-128`. -/
theorem jsoOut_unitsS (qa o : ℕ) :
    jsoEpsOut (qa + o) = ((qa * 15728644 + (o + 1) * 15728644 : ℕ) : ℝ≥0∞) * uJ := by
  rw [jsoEpsOut_eq, u126_units]
  push_cast
  ring

/-- **THE ALLOWANCE COVERS THE OPENINGS AT EVERY `q`**: the two openings at S's offsets are the old `q = 0` charges
(`17,039,364 + 15,728,644`, inside `sideN`) plus `(32,768,008·q + 613·17,039,364 + o·15,728,644)·2^-128`. -/
theorem side_fitS (q o : ℕ) :
    jsoEpsIn (q + 613) + jsoEpsOut (q + o)
      = ((17039364 + 15728644 : ℕ) : ℝ≥0∞) * uJ
        + ((32768008 * q + (613 * 17039364 + o * 15728644) : ℕ) : ℝ≥0∞) * uJ := by
  rw [jsoIn_unitsS, jsoOut_unitsS]
  push_cast
  ring

/-- **The per-query units with the allowance**: `43,433,392 + 32,768,008 = 76,201,400 ≤ 2^28`. -/
theorem fitQ_S : totQ + 4 + 8220 + 32768008 = 76201400 ∧ 76201400 ≤ 2 ^ 28 := by
  rw [totQ_eq]; norm_num

/-- **D105'S FIXED PART IS EXCEEDED** (FOR VICTOR): for every OUT-C offset `o ≥ 613`, `7,163,982,166 + 613·17,039,364
+ o·15,728,644 > 2^33`. -/
theorem fixed_overS (o : ℕ) (ho : 613 ≤ o) :
    ¬ (totCB 3909225842 + 129218400 + (613 * 17039364 + o * 15728644) ≤ 2 ^ 33) := by
  rw [totCB_NC]
  omega

/-- The fixed part at the least OUT-C offset: `27,250,771,070`. -/
theorem fixed_at613 : totCB 3909225842 + 129218400 + (613 * 17039364 + 613 * 15728644) = 27250771070 := by
  rw [totCB_NC]

/-- **The fold with an allowance**: `εJB 3909225842 q + 4q·u + (sQ·q + sF)·u + jfxEpsFarD (q + 15,719)` is
`(q·(totQ + 4 + 8,220 + sQ) + (totCB + 129,218,400 + sF))·u`. -/
theorem foldS (q sQ sF : ℕ) :
    εJB 3909225842 q + ((4 * q : ℕ) : ℝ≥0∞) * uJ + ((sQ * q + sF : ℕ) : ℝ≥0∞) * uJ + jfxEpsFarD (q + 15719)
      = (((q * (totQ + 4 + 8220 + sQ) + (totCB 3909225842 + 129218400 + sF) : ℕ) : ℝ≥0∞)) * uJ := by
  unfold εJB
  rw [jfxEpsFarD_J]
  push_cast
  ring

/-- **D105's form under the fits.** -/
theorem foldS_d105 (q sQ sF : ℕ) (hQ : totQ + 4 + 8220 + sQ ≤ 2 ^ 28)
    (hF : totCB 3909225842 + 129218400 + sF ≤ 2 ^ 33) :
    (((q * (totQ + 4 + 8220 + sQ) + (totCB 3909225842 + 129218400 + sF) : ℕ) : ℝ≥0∞)) * uJ
      ≤ (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 := by
  have h2 : (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95
      = (((q * 2 ^ 28 + 2 ^ 33 : ℕ) : ℝ≥0∞)) * uJ := by
    rw [← u28, ← u33]
    push_cast
    ring
  rw [h2]
  exact mul_le_mul_left (Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left _ hQ) hF)) uJ

end Units

/-! ## 2. The closed run bound with the allowance -/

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
/-- **`FinalCSJ.jrunTQ_le_εJB1G` over the restated bundle**: `≤ εJB 3909225842 qa + 4·qa·2^-128 + εS`. -/
theorem jrunTQ_le_εJB1S (εS : ℝ≥0∞)
    (vd : J7DataTQS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC εS)
    (hqa : qa < 2 ^ 100)
    (Acc : (QB L → Dig) → Prop) (hAcc : ∀ G, Acc G → RunAcc E R B I BT JT blocks segs G)
    (hCen : prH (fun G : QB L → Dig => RunAcc E R B I BT JT blocks segs G
      ∧ ¬ CensusOK E R B I BT JT blocks segs U ev X G) ≤ εCenJ qa + (qa : ℝ≥0∞) * uJ) :
    prH (fun G : QB L → Dig => Acc G
        ∧ ¬ JRelD U key domain hs hL E R B I BT JT blocks segs ev X (jb4Base b4) InSat OutSat π ix G)
      ≤ εJB 3909225842 qa + ((4 * qa : ℕ) : ℝ≥0∞) * uJ + εS := by
  refine (jrunTQ_leS LC U key domain hs hL E R B I BT JT ev X b4 InSat OutSat π ix Adv segs qa vOC εS vd hqa Acc
    hAcc).trans ?_
  have h4 : ((4 * qa : ℕ) : ℝ≥0∞) * uJ = ((3 * qa : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ := by
    push_cast; ring
  rw [h4]
  calc _ ≤ (qa : ℝ≥0∞) * ((ConstJT.runQ : ℕ) : ℝ≥0∞) * uJ + ((ConstJB.runCB 3909225842 : ℕ) : ℝ≥0∞) * uJ
          + ((3 * qa : ℕ) : ℝ≥0∞) * uJ + εS + (εCenJ qa + (qa : ℝ≥0∞) * uJ) := add_le_add le_rfl hCen
    _ = ((qa : ℝ≥0∞) * ((ConstJT.runQ : ℕ) : ℝ≥0∞) * uJ + ((ConstJB.runCB 3909225842 : ℕ) : ℝ≥0∞) * uJ
          + εCenJ qa) + (((3 * qa : ℕ) : ℝ≥0∞) * uJ + (qa : ℝ≥0∞) * uJ) + εS := by ring
    _ ≤ _ := add_le_add (add_le_add (runCen_le_εJB 3909225842 qa) le_rfl) le_rfl

end Closed

/-! ## 3. One prover over the restated bundle -/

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
/-- **ONE PROVER OVER THE RESTATED BUNDLE**: for a `q`-query prover, `q < 2^100`, with the bundle's side allowance
`εS = (sQ·q + sF)·2^-128`, accepting while the strengthened relation fails at `extSU` has probability at most
`(q·(totQ + 4 + 8,220 + sQ) + (totCB 3909225842 + 129,218,400 + sF))·2^-128`. -/
theorem badSU_leS (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100) (sQ sF : ℕ)
    (X : (QB Lq → Dig) → ℕ → K')
    (b4 : (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ k < blocks, (jb4Base b4 k).Pb = jcPbJ hR k)
    (vd : J7DataTQS LC (Sg := SigJ PB Vi prt) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
      (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      ev X b4 (InSatA Lq hL20 R cfg hs hL π s0 A X) (OutSatA Lq R π s0 A X) π jcIxJ
      (aProj s0 A) (aSg (aProj s0 A)) q vOC (((sQ * q + sF : ℕ) : ℝ≥0∞) * uJ))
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
      ≤ (((q * (totQ + 4 + 8220 + sQ) + (totCB 3909225842 + 129218400 + sF) : ℕ) : ℝ≥0∞)) * uJ := by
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
  have hrun := jrunTQ_le_εJB1S LC (εS := ((sQ * q + sF : ℕ) : ℝ≥0∞) * uJ) (vd := vd) (hqa := hq) (hAcc := hAcc)
    (hCen := hCen)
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
    _ ≤ (εJB 3909225842 q + ((4 * q : ℕ) : ℝ≥0∞) * uJ + ((sQ * q + sF : ℕ) : ℝ≥0∞) * uJ)
          + jfxEpsFarD (q + 15719) :=
        add_le_add hrun (hext.trans hfar)
    _ = _ := foldS q sQ sF

end Final

/-! ## 4. The theorems -/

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
/-- **THE DEPLOYED THEOREM AT SU OVER THE RESTATED BUNDLE, EXACT UNITS**: for any side allowance `sQ`, `sF`,
`KnowledgeSound … (fun q => (q·(totQ + 4 + 8,220 + sQ) + (totCB 3909225842 + 129,218,400 + sF))·2^-128
+ [2^100 ≤ q])`. Premises: public facts, the replay `PreOC`, the restated bundle `vd` (`J7DataTQS` at
`Xf := XfS … PreOC`, `εS := (sQ·q + sF)·2^-128`) and the open census data `co`. -/
theorem jDeployedSU_knowledgeSoundF3 {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {SrcC FP : Type} (π : K' → GF) {α : Type}
    (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α) (s0 : ClsStmt Hdr)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (sQ sF : ℕ)
    (b4f : AdvS Hdr Lq → (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ A, ∀ k < blocks, (jb4Base (b4f A) k).Pb = jcPbJ hR k)
    (vd : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7DataTQS (laterChainR lrV2) (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain (hs_of_domS hdom)
        (hL_of_domS hdom hL20)
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        jcsEv (XfS Lq hL20 R cfg U PreOC s0 A) (b4f A)
        (InSatA Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) π s0 A (XfS Lq hL20 R cfg U PreOC s0 A))
        (OutSatA Lq R π s0 A (XfS Lq hL20 R cfg U PreOC s0 A)) π jcIxJ (aProj s0 A) (aSg (aProj s0 A)) q vOC
        (((sQ * q + sF : ℕ) : ℝ≥0∞) * uJ))
    (co : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7CenOpS Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
        (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw
        (icsDS hL20 cfg) (tgS cfg) (kJS cfg) 21 PreOC (aProj s0 A) q) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (((q * (totQ + 4 + 8220 + sQ) + (totCB 3909225842 + 129218400 + sF) : ℕ) : ℝ≥0∞)) * uJ
        + if 2 ^ 100 ≤ q then 1 else 0) := by
  refine knowledgeSound_of_runSoundX R _ (shieldU1_circuitIff R hR hIn hOut hWeights)
    (jDeployedSU_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (by rw [shdU1_blks_length hR]; omega)
    (extSU Lq hL20 R cfg cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20))
    (fun _ _ _ _ => True) _ ?_
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · beta_reduce
    rw [if_neg (not_le.mpr hq), add_zero]
    exact badSU_leS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
      (icsDS hL20 cfg) (laterChainR lrV2) U π jcsEv vOC s0 A q hA hq sQ sF (XfS Lq hL20 R cfg U PreOC s0 A) (b4f A)
      (hPb A) (vd q A hA hq)
      (cenSU_le2 Lq hL20 R cfg U hbij (vd q A hA hq).hU hdom PreOC s0 A q hA hq (co q A hA hq))
      (farFactsS_pin Lq hL20 hL64 R cfg hdom hp hcan)
  · beta_reduce
    rw [if_pos (not_lt.mp hq)]
    exact (jRunSoundX_one R _ (extSU Lq hL20 R cfg cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20))
      (fun _ _ _ _ => True) q A hA).trans le_add_self

include hL64 hp hcan in
open Classical in
/-- **D105'S FORM OVER THE RESTATED BUNDLE**, when the allowance fits: `totQ + 4 + 8,220 + sQ ≤ 2^28` and
`totCB 3909225842 + 129,218,400 + sF ≤ 2^33` give `q·2^-100 + 2^-95`. At S's openings (`sQ = 32,768,008`, `sF ≥
613·(17,039,364 + 15,728,644)`) the second fit FAILS (`fixed_overS`): FOR VICTOR. -/
theorem jDeployedSU_knowledgeSoundF3D {K' : Type} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra GF K'] (U : K')
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {SrcC FP : Type} (π : K' → GF) {α : Type}
    (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α) (s0 : ClsStmt Hdr)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB Lq) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (sQ sF : ℕ) (hQ : totQ + 4 + 8220 + sQ ≤ 2 ^ 28) (hF : totCB 3909225842 + 129218400 + sF ≤ 2 ^ 33)
    (b4f : AdvS Hdr Lq → (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ A, ∀ k < blocks, (jb4Base (b4f A) k).Pb = jcPbJ hR k)
    (vd : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7DataTQS (laterChainR lrV2) (Sg := SigJ PB (viDS cfg) (pDS cfg)) U cfg.key cfg.domain (hs_of_domS hdom)
        (hL_of_domS hdom hL20)
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        jcsEv (XfS Lq hL20 R cfg U PreOC s0 A) (b4f A)
        (InSatA Lq hL20 R cfg (hs_of_domS hdom) (hL_of_domS hdom hL20) π s0 A (XfS Lq hL20 R cfg U PreOC s0 A))
        (OutSatA Lq R π s0 A (XfS Lq hL20 R cfg U PreOC s0 A)) π jcIxJ (aProj s0 A) (aSg (aProj s0 A)) q vOC
        (((sQ * q + sF : ℕ) : ℝ≥0∞) * uJ))
    (co : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7CenOpS Lq U hbij (fit64S hL20) (fitJS hL20) cfg.key cfg.domain (hL_of_domS hdom hL20)
        (fitRS hL20) (fit2S hL20) (fit3S hL20) (fitBS hL20) (fitMS hL20) cfg.pubAt cfg.baseEntry cfg.hw
        (icsDS hL20 cfg) (tgS cfg) (kJS cfg) 21 PreOC (aProj s0 A) q) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) := by
  refine knowledgeSound_of_runSoundX R _ (shieldU1_circuitIff R hR hIn hOut hWeights)
    (jDeployedSU_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (by rw [shdU1_blks_length hR]; omega)
    (extSU Lq hL20 R cfg cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20))
    (fun _ _ _ _ => True) _ ?_
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · exact (badSU_leS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB (hs_of_domS hdom) (hL_of_domS hdom hL20)
      (icsDS hL20 cfg) (laterChainR lrV2) U π jcsEv vOC s0 A q hA hq sQ sF (XfS Lq hL20 R cfg U PreOC s0 A) (b4f A)
      (hPb A) (vd q A hA hq)
      (cenSU_le2 Lq hL20 R cfg U hbij (vd q A hA hq).hU hdom PreOC s0 A q hA hq (co q A hA hq))
      (farFactsS_pin Lq hL20 hL64 R cfg hdom hp hcan)).trans (foldS_d105 q sQ sF hQ hF)
  · exact (jRunSoundX_one R _ (extSU Lq hL20 R cfg cfg.key cfg.domain (hs_of_domS hdom) (hL_of_domS hdom hL20))
      (fun _ _ _ _ => True) q A hA).trans (one_le_εJ95_of_ge (not_lt.mp hq))

end Thm

/-! ## Non-vacuity -/

/-- At S's least OUT-C offset `o = 613`: the per-query units with the allowance fit `2^28` and the fixed part exceeds
`2^33` (the witness of the decision). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises o := o = 613
  honestAccepts o := totQ + 4 + 8220 + 32768008 ≤ 2 ^ 28
    ∧ ¬ (totCB 3909225842 + 129218400 + (613 * 17039364 + o * 15728644) ≤ 2 ^ 33)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(613 : ℕ), rfl, ?_, fixed_overS 613 le_rfl⟩
  have h := fitQ_S
  rw [h.1]
  exact h.2

/-- **Failure control**: without the allowance (the old `q`-independent budget only) the fixed part fits `2^33`. -/
theorem fx_old_fits : totCB 3909225842 + 129218400 ≤ 2 ^ 33 := by rw [totCB_NC]; norm_num

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ3
