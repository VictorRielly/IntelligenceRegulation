/-
Profile J v2 (D109), the reduction lane, the lc restatement (ruling J7b-2 (a)), part 4: **the final deployed
soundness theorem at SU, with the J7 bundle at an oracle family of later chains `LC`**.

`FinalSJ.jDeployedSU_knowledgeSound` consumes the bundle `BundleSJ.J7DataTQ`, whose bridge and block covers are fixed
to v1's later chain. Here it is restated over `LC` (`BundleLG.J7DataTQG LC`); the proof is `FinalSJ`'s, and the only
use of the bundle is `BundleLG.jrunTQ_le_εJBG` (no tower semantics):

* **`badSU_leG`**: for a `q`-query prover, `q < 2^100`, `Pr[SU verifies ∧ ¬ JRelX] ≤ q·2^-100 + 2^-95`;
* **`jDeployedSU_knowledgeSoundG`**: `KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU …)
  (q·2^-100 + 2^-95)` for every `LC`;
* **`jDeployedSU_knowledgeSoundR`**: the instance at S's later chain, `LC := laterChainR lrV2`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FinalSJ`'s (the error is below `1` at `q = 0`; failure control: it
is at least `1` at `q = 2^100`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinalSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BundleLG
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinalLG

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
/-- **ONE PROVER**: for a `q`-query prover, `q < 2^100`, accepting while the strengthened relation fails at the
extractor `extSU` has probability at most `q·2^-100 + 2^-95`. -/
theorem badSU_leG (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100)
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
        blocks (aSg (aProj s0 A)) U ev X G) ≤ εCenJ q)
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
  have hrun := jrunTQ_le_εJBG LC (vd := vd) (hqa := hq) (hAcc := hAcc) (hCen := hCen)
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
    _ ≤ (εJB 3909225842 q + ((3 * q : ℕ) : ℝ≥0∞) * uJ) + jfxEpsFarD (q + 15719) :=
        add_le_add hrun (hext.trans hfar)
    _ ≤ _ := foldSU q

/-! ## 3. The theorem -/

open Classical in
/-- **THE FINAL DEPLOYED SOUNDNESS THEOREM AT SU**: `KnowledgeSound (classifyModelP R)
(jDeployedShieldProtocolSU …) (q·2^-100 + 2^-95)`, from the J7 bundle at S's families read at the prover's statement
(`vd`, with its matrix `Xf A` and block instances `b4f A`), the census term at those families (`hCen`) and the far
case's public facts (`ff`). -/
theorem jDeployedSU_knowledgeSoundG
    (Xf : AdvS Hdr Lq → (QB Lq → Dig) → ℕ → K')
    (b4f : AdvS Hdr Lq → (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ A, ∀ k < blocks, (jb4Base (b4f A) k).Pb = jcPbJ hR k)
    (vd : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7DataTQG LC (Sg := SigJ PB Vi prt) U cfg.key cfg.domain hs hL
        (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        ev (Xf A) (b4f A) (InSatA Lq hL20 R cfg hs hL π s0 A (Xf A)) (OutSatA Lq R π s0 A (Xf A)) π jcIxJ
        (aProj s0 A) (aSg (aProj s0 A)) q vOC)
    (hCen : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 → prH (fun G : QB Lq → Dig =>
      RunAcc (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        blocks (aSg (aProj s0 A)) G
      ∧ ¬ CensusOK (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        blocks (aSg (aProj s0 A)) U ev (Xf A) G) ≤ εCenJ q)
    (ff : FarFactsS Lq R cfg Ics hs hL) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) := by
  refine knowledgeSound_of_runSoundX R _ (shieldU1_circuitIff R hR hIn hOut hWeights)
    (jDeployedSU_opensOut_acc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (by rw [shdU1_blks_length hR]; omega) (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL)
    (fun _ _ _ _ => True) _ ?_
  intro q A hA
  by_cases hq : q < 2 ^ 100
  · exact badSU_leG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hs hL Ics LC U π ev vOC s0 A q hA hq (Xf A)
      (b4f A) (hPb A) (vd q A hA hq) (hCen q A hA hq) ff
  · exact (jRunSoundX_one R _ (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL) (fun _ _ _ _ => True) q A hA).trans
      (one_le_εJ95_of_ge (not_lt.mp hq))


open Classical in
/-- **THE FINAL DEPLOYED SOUNDNESS THEOREM AT SU, AT S'S LATER CHAIN** (`LC := laterChainR lrV2`): the J7 bundle
at S's families read at the prover's statement, with its bridge and block covers at the rule-`lr` later chain. -/
theorem jDeployedSU_knowledgeSoundR
    (Xf : AdvS Hdr Lq → (QB Lq → Dig) → ℕ → K')
    (b4f : AdvS Hdr Lq → (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ A, ∀ k < blocks, (jb4Base (b4f A) k).Pb = jcPbJ hR k)
    (vd : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7DataTQG (laterChainR lrV2) (Sg := SigJ PB Vi prt) U cfg.key cfg.domain hs hL
        (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        ev (Xf A) (b4f A) (InSatA Lq hL20 R cfg hs hL π s0 A (Xf A)) (OutSatA Lq R π s0 A (Xf A)) π jcIxJ
        (aProj s0 A) (aSg (aProj s0 A)) q vOC)
    (hCen : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 → prH (fun G : QB Lq → Dig =>
      RunAcc (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        blocks (aSg (aProj s0 A)) G
      ∧ ¬ CensusOK (aF (sES (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sRS cfg Ics) (aProj s0 A))
        (aF (sBS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sIS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        (aF (sBTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A)) (aF (sJTS (Vi := Vi) (prt := prt) cfg) (aProj s0 A))
        blocks (aSg (aProj s0 A)) U ev (Xf A) G) ≤ εCenJ q)
    (ff : FarFactsS Lq R cfg Ics hs hL) :
    KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
      (fun q => (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95) :=
  jDeployedSU_knowledgeSoundG Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hs hL Ics (laterChainR lrV2) U π ev
    vOC s0 Xf b4f hPb vd hCen ff

end Final

/-! ## Non-vacuity -/

/-- The theorem's non-vacuity is `FinalSJ`'s: its error is below `1` at `q = 0`; failure control: the error is at
least `1` at `q = 2^100`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := FinalSJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := FinalSJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinalLG
