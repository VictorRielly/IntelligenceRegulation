/-
Profile J v2 (D109), the reduction lane, item 5: **THE FINAL DEPLOYED SOUNDNESS THEOREM AT SU**,
`KnowledgeSound (classifyModelP R) (jDeployedShieldProtocolSU …) (q·2^-100 + 2^-95)`, with no `hStmtReduce` and no
`hExtractSound`.

How the two old premises are replaced:
* **the prover's statement choice** (`hStmtReduce`): J's run relation is taken at S's families READ AT THE STATEMENT
  THE PROVER OUTPUTS (`FinASJ.aF … (aProj s0 A)`), so the closed run bound (`BundleSJ.jrunTQ_le_εJB`) applies to
  the prover as it is; acceptance gives `RunAcc` there pointwise (`FinASJ.aRunAccS`). No reduction to a fixed
  statement is used.
* **extraction** (`hExtractSound`): the log-reading extractor `JDeployedSUX.extSU`; `JExtractX.JRunSoundX` is proved
  with the run relation `True` (it does not enter `KnowledgeSound`), and, for each prover, the event splits into
  `verify ∧ ¬ JRelD` (the run bound) and `verify ∧ JRelD ∧ ¬ JRelX` (`JDeployedSUX.hExt_le_farSU`, with
  `CloseExtJ.planesOk_of_jrelD` on the close case), the latter at most the far case `FinASJ.farSU_le`.

* `sOfA`, `tokA`, `ZA`, `ClA`, **`InSatA`**, **`OutSatA`**: the IN-C and OUT-C relations at the prover's statement
  and own log (`InSat G := (jcsInRel … ∧ ZeroInJS) ∨ ¬ CloseInJS`, `OutSat G := jcsOutRel … verdict`);
* `jDeployedSU_opensOut_acc`: the output opening holds on accepted transcripts;
* **`badSU_le`**: for a `q`-query prover, `q < 2^100`, `Pr[SU verifies ∧ ¬ JRelX] ≤ q·2^-100 + 2^-95`;
* **`jDeployedSU_knowledgeSound`**: the theorem.

Premises (named inputs): public facts (`hs`, `hL`, the IN-C contracts `Ics`, the field, `π`, `ev`, the replay pass
`vOC`, the pin `hPb` of the block instances to `R.blks[k].pub`, `FinASJ.FarFactsS`); the J7 bundle at S's families
read at the prover's statement (`vd`, one `BundleSJ.J7DataTQ` per prover, with its `X` and `b4`); and the census term
at those families (`hCen`), which this lane has bounded at a FIXED statement only (`CenCenTSJ.cenJL_le`, range
`qa ≤ 2^64`): its adaptive, `qa < 2^100` form is the lane's open item (reported as a finding).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the error is below `1` at `q = 0`; failure control: it is at least `1`
at `q = 2^100`, and at the statement `none` the strengthened relation fails whatever the extraction
(`fx_jRelX_none`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinASJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJT
import ZK60Formal.Lib.SegmentRun.JPrivacy.JExtractX
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BundleSJ (J7DataTQ jrunTQ_le_εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg aRunAccS FarFactsS farSU_le
  foldSU)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDecJ (jfxEpsFarD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJB (εJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunG (εCenJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJT (εJ95 εJ95_lt_one one_le_εJ95_of_ge)
open ZK60.Exec.Block.Join.W16U1 (CtU1 CwU1)
open ZK60.Circuit (GF gP)

/-- The prover type of the deployed protocol. -/
abbrev AdvS (Hdr : Type) (Lq : ℕ) : Type := OC (QB Lq) Dig (Option (ClsStmt Hdr) × Except Unit JFrames)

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

/-! ## 1. The stage relations at the prover's statement and own log -/

/-- The prover's statement (`s0` for `none`). -/
def sOfA (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (G : QB Lq → Dig) : ClsStmt Hdr := ((aProj s0 A).run G).1

/-- IN-C's token words decoded at the prover's statement from its own log. -/
noncomputable def tokA (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) : (QB Lq → Dig) → shieldS0.Tok → GF := fun G =>
  jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
    (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key cfg.domain hs hL (A.runLog G).2 (sOfA Lq s0 A G))

/-- The zero condition at the prover's statement and own log. -/
def ZA (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) : (QB Lq → Dig) → Prop := fun G =>
  ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
    cfg.domain hs hL (sOfA Lq s0 A G) (A.runLog G).2

/-- IN-C's input closeness at the prover's statement and own log. -/
def ClA (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) : (QB Lq → Dig) → Prop := fun G =>
  CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
    cfg.domain hs hL (sOfA Lq s0 A G) (A.runLog G).2

/-- **IN-C's relation in the bundle**: `(jcsInRel … ∧ ZA) ∨ ¬ ClA`. -/
def InSatA {K' : Type} [Field K'] (π : K' → GF) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (X : (QB Lq → Dig) → ℕ → K') :
    (QB Lq → Dig) → Prop := fun G =>
  (jcsInRel R π jcsPix0 (tokA Lq hL20 R cfg hs hL s0 A) X G ∧ ZA Lq hL20 R cfg hs hL s0 A G)
    ∨ ¬ ClA Lq hL20 R cfg hs hL s0 A G

/-- **OUT-C's relation in the bundle**: `jcsOutRel` at the prover's statement's verdict. -/
def OutSatA {K' : Type} [Field K'] (π : K' → GF) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (X : (QB Lq → Dig) → ℕ → K') :
    (QB Lq → Dig) → Prop := fun G =>
  jcsOutRel R π jcsPix0 (sOfA Lq s0 A G).verdict X G

/-- **The output opening on accepted transcripts** (`opensOut` at `some s` is `opensUnit`). -/
theorem jDeployedSU_opensOut_acc :
    ∀ G s pf y r, (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () s pf
      = true → (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).opensOut G s y r := by
  intro G st pf y r hv
  cases st with
  | none =>
    have hf : (jDeployedShieldProtocolSU Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).verify G () none pf
        = false := by cases pf <;> rfl
    rw [hf] at hv
    exact absurd hv Bool.false_ne_true
  | some s => exact True.intro

/-! ## 2. One prover -/

variable {Vi : IncV} {prt : RtPart}
  (Ics : ∀ s : ClsStmt Hdr, RtIncL lrV2 Lq (fun _ : Unit => Vi) (fun _ => gIn (cfg.pubAt s)) prt)
  {K' : Type} [Field K'] [Fintype K'] [Algebra GF K'] (U : K') {SrcC FP : Type} (π : K' → GF)
  (ev : (ℕ → K') → ℕ → ℕ → List K' → K') {α : Type} (vOC : ClsStmt Hdr × JFrames → OC (QB Lq) Dig α)
  (s0 : ClsStmt Hdr)

open Classical in
/-- **ONE PROVER**: for a `q`-query prover, `q < 2^100`, accepting while the strengthened relation fails at the
extractor `extSU` has probability at most `q·2^-100 + 2^-95`. -/
theorem badSU_le (A : AdvS Hdr Lq) (q : ℕ) (hA : A.Bounded q) (hq : q < 2 ^ 100)
    (X : (QB Lq → Dig) → ℕ → K')
    (b4 : (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ k < blocks, (jb4Base b4 k).Pb = jcPbJ hR k)
    (vd : J7DataTQ (Sg := SigJ PB Vi prt) U cfg.key cfg.domain hs hL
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
  have hrun := jrunTQ_le_εJB (vd := vd) (hqa := hq) (hAcc := hAcc) (hCen := hCen)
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
theorem jDeployedSU_knowledgeSound
    (Xf : AdvS Hdr Lq → (QB Lq → Dig) → ℕ → K')
    (b4f : AdvS Hdr Lq → (k : ℕ) → BlkInst4 K' Lq SrcC FP (shieldShape (jcLyJ k)) (jcLayJ k))
    (hPb : ∀ A, ∀ k < blocks, (jb4Base (b4f A) k).Pb = jcPbJ hR k)
    (vd : ∀ q (A : AdvS Hdr Lq), A.Bounded q → q < 2 ^ 100 →
      J7DataTQ (Sg := SigJ PB Vi prt) U cfg.key cfg.domain hs hL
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
  · exact badSU_le Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hs hL Ics U π ev vOC s0 A q hA hq (Xf A)
      (b4f A) (hPb A) (vd q A hA hq) (hCen q A hA hq) ff
  · exact (jRunSoundX_one R _ (extSU Lq hL20 R cfg cfg.key cfg.domain hs hL) (fun _ _ _ _ => True) q A hA).trans
      (one_le_εJ95_of_ge (not_lt.mp hq))

end Final

/-! ## Non-vacuity -/

/-- The theorem's non-vacuity: its error is below `1` at `q = 0` (so the theorem is not the trivial bound there);
failure control: the error is at least `1` at `q = 2^100`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 0
  honestAccepts q := (q : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95 < 1
    ∧ 1 ≤ ((2 ^ 100 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 100 + (2⁻¹ : ℝ≥0∞) ^ 95

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, εJ95_lt_one, one_le_εJ95_of_ge le_rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ
