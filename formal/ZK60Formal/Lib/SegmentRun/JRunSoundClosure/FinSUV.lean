/-
Profile J v2 (D109), the reduction lane: **the SUV wrapper** (the final protocol is the verdict-checked
`DeployedV2V.jDeployedShieldProtocolSUV`; the bundle's OUT-C relation at S is the weakened `SWOutSat.OutSatVS`,
ruling (b) on FINDING J7c-5).

* **`suv_verify_su`**: an accepted `SUV` run is an accepted `SU` run at a statement of verdict `≤ 1` (DeployedV2V (ii)
  and `JDeployedSU.jDeployedSU_verify`);
* **`su_opensIn_suv`**, **`jRelX_suv_of_su`**: `SU`'s input opening is `SUV`'s (the same radius-`768` opening), so
  `JRelX` at `SU` gives `JRelX` at `SUV` (the public output is `S`'s at both);
* **`suv_opensOut_acc`**: the output opening on `SUV`'s accepted transcripts;
* **`badSUV_leS`**: `FinalCSJ3.badSU_leS` at `SUV` over the bundle with `OutSat := OutSatVS` (the run relation carries
  the verdict bound, which turns `OutSatVS` into `OutSatA` where the extraction reads it); the same bound
  `(q·(totQ + 4 + 8,220 + sQ) + (totCB 3909225842 + 129,218,400 + sF))·2^-128`.

No premise carries a conclusion (`badSUV_leS`'s inputs are `badSU_leS`'s: the bundle `vd`, the census bound `hCen`,
the far facts `ff`). Constant unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a verdict-`0` statement passes the verdict check; failure control: a
verdict-`2` statement does not (the wrapper's verdict bound is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalCSJ3
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutSat
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2V
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinSUV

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
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (jDeployedShieldProtocolSUV jDeployedSUV_verify_sound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSat (OutSatVS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ3 (jrunTQ_le_εJB1S foldS)
open ZK60.RunShape.Shield (shieldS0)

section Wrap

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0)
  (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **An accepted `SUV` run is an accepted `SU` run at a statement of verdict `≤ 1`.** -/
theorem suv_verify_su (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (rc : Except Unit JFrames)
    (h : (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () st rc = true) :
    (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () st rc = true ∧ ∃ s, st = some s ∧ s.verdict ≤ 1 := by
  obtain ⟨s, hst, hb, hS⟩ := jDeployedSUV_verify_sound Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G st rc h
  refine ⟨?_, s, hst, hb⟩
  rw [ZK60.Lib.SegmentRun.JPrivacy.JDeployedSU.jDeployedSU_verify]
  exact hS

/-- **`SU`'s input opening is `SUV`'s** (both the salted opening at radius `768`). -/
theorem su_opensIn_suv (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (x : shieldS0.Tok → ℕ) (r : EpxSalt 6)
    (h : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G st x r) : (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensIn G st x r := by
  cases st with
  | none => exact h
  | some s => exact h

/-- **`JRelX` at `SU` gives `JRelX` at `SUV`.** -/
theorem jRelX_suv_of_su (J : Prop) (G : QB Lq → Dig) (st : Option (ClsStmt Hdr)) (e : RunExt shieldS0 (EpxSalt 6))
    (h : JRelX R (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) J G st e) : JRelX R (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) J G st e :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    su_opensIn_suv Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G st _ _ h.2.2.2.2.2⟩

/-- **The output opening on `SUV`'s accepted transcripts.** -/
theorem suv_opensOut_acc :
    ∀ G s pf y r, (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () s pf = true → (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut G s y r := fun G s pf y r hv =>
  jDeployedSU_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s pf y r
    (suv_verify_su Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G s pf hv).1

end Wrap

/-! ## The one-prover bound at `SUV` -/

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
theorem badSUV_leS (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100) (sQ sF : ℕ)
    (X : (QB Lq → Dig) → ℕ → K')
    (b4 : (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ k < blocks, (jb4Base b4 k).Pb = jcPbJ hR k)
    (vd : J7DataTQS LC (Sg := SigJ PB Vi prt) U cfg.key cfg.domain hs hL
      (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
      (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      ev X b4 (InSatA Lq hL20 R cfg hs hL π s0 A X) (OutSatVS Lq R π s0 A X) π jcIxJ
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
        (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G ()
          (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ JRelX R (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) True G
            (A.runLog G).1.1 (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1
              (A.runLog G).1.2))
      ≤ (((q * (totQ + 4 + 8220 + sQ) + (totCB 3909225842 + 129218400 + sF) : ℕ) : ℝ≥0∞)) * uJ := by
  let Jr : (QB Lq → Dig) → Prop := fun G =>
    JRelD U cfg.key cfg.domain hs hL
      (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
      (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
      blocks (aSg (aProj s0 A)) ev X (jb4Base b4) (InSatA Lq hL20 R cfg hs hL π s0 A X) (OutSatVS Lq R π s0 A X)
      π jcIxJ G
  let Jrel : List (QB Lq × Dig) → Option (ClsStmt Hdr) → Except Unit JFrames → (QB Lq → Dig) → Prop :=
    fun _ st _ G => Jr G ∧ ∃ s', st = some s' ∧ s'.verdict ≤ 1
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
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, s', hs', hb'⟩ := hjr
    have hb : s.verdict ≤ 1 := by
      cases hs'
      exact hb'
    have h3' : jcsOutRel R π jcsPix0 s.verdict X G := by
      have h3a := h3 (by rw [hsOf]; exact hb)
      rw [← hsOf]
      exact h3a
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
  have hsplit : prH (fun G => (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true
        ∧ ¬ JRelX R (jDeployedShieldProtocolSUV Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) True G (A.runLog G).1.1
            (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2))
      ≤ prH (fun G => (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true ∧ ¬ Jr G)
        + prH (fun G => (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () (A.runLog G).1.1 (A.runLog G).1.2 = true
          ∧ Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G
          ∧ ¬ JRelX R (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB) (Jrel (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2 G) G (A.runLog G).1.1
              (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL (A.runLog G).2 (A.runLog G).1.1 (A.runLog G).1.2)) := by
    refine le_trans (prH_mono (fun G hG => ?_)) (prH_or_le _ _)
    obtain ⟨hv, hx⟩ := hG
    obtain ⟨hvU, s, hst, hb⟩ := suv_verify_su Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB G _ _ hv
    by_cases hj : Jr G
    · exact Or.inr ⟨hvU, ⟨hj, s, hst, hb⟩, fun h => hx (jRelX_suv_of_su Lq hL20 R hR hWeights hIn hOut cfg dBase
        rJ tJ rB tB True G _ _ ⟨trivial, h.2⟩)⟩
    · exact Or.inl ⟨hvU, hj⟩
  calc _ ≤ _ := hsplit
    _ ≤ (εJB 3909225842 q + ((4 * q : ℕ) : ℝ≥0∞) * uJ + ((sQ * q + sF : ℕ) : ℝ≥0∞) * uJ)
          + jfxEpsFarD (q + 15719) :=
        add_le_add hrun (hext.trans hfar)
    _ = _ := foldS q sQ sF


end Final

/-! ## Non-vacuity -/

section NonVac

/-- Premises (failure control): a verdict-`2` statement fails the verdict check `SUV` adds. Honest: a verdict-`0`
statement passes it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := s.verdict = 2 → ¬ s.verdict ≤ 1
  honestAccepts s := s.verdict ≤ 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fun h => by rw [h]; decide, Nat.zero_le 1⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinSUV
