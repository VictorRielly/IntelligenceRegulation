/-
Profile J v2 (D109), D105's own-query route (3), step (c), rulings J7c-7 / J7-rep1 (a): **IN-C's opening (C) at an
EXTENDED window prover** (the IN-C twin of `OpnOutW`; J7c's `Pr[XinSdSE]` needs it at the final window prover).

`OpnInBS.opnIC_mem` covers IN-C's opening event at `(ApSS …).bind (ret ∘ f)`: the cover (`OpnCvS.jso_coverIS`) and
its good case (`OpnClS.jso_clmIS`) are taken AT THE WINDOW PROVER'S LOG, and the window prover's log enters only as
"the IN-C replay's log followed by more questions" (`OpnInBS.logS_ext`): the extraction facts move there by
`OpnICg.rhXOkS_app` & co and the kinds' facts by `OpnICg.cutEq_of_absIn`, both for ANY appended part. So a window
prover whose log is `ApSS`'s followed by ANY questions keeps the whole argument (no key condition, no endpoint
semantics append lemma):

* **`JIvW`** (the event at a generic window `W`), **`opnIC_memW`** (it lies in `OpnInBS`'s seven events; input
  `hlogE`: `W`'s log is `ApSS`'s followed by any `V`), **`jcsOpenBndInW`** (`Pr ≤ OpnInBS.epsInS`, the same bound);
* at the extended run provers: **`hlogI_SE`** (`ApSE`), **`hlogI_SE2`** (`OpnOutE2.ApSE2`, over `vOCSE2`),
  **`jcsOpenBndInSE`**, **`jcsOpenBndInSE2`** (its `hopsA` is the one at `ApSE`, moved by
  `OpnOutE2.apSE2_bind_run`, so J7c's `SWOpsI.hopsA_SE` applies unchanged).

Named inputs, none a conclusion: `OpnInBS.jcsOpenBndInS`'s (public facts, `hcan`: `HcanS.hcanS`, the reader's
`hopsA`). Constant: `epsInS` unchanged (`SideFitS3`'s `εI`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty append meets `hlogE`; failure control: a log is not the
prefix of a log one question shorter.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnInBS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOutE2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInW

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV IncPub IncGeo StageGeom IncCtx incHeadDraws StageSeg)
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL shdP_IinR_pX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (sInRepS stgInS okS_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (XOpS xOpS_u126 xokS_AH xokS_M xokS_X sInRepXS sInRepXS_trace
  sInRepXS_bounded bindX_log RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt qRIS bndInS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (decOS JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA ClA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS RtSS_hdr ApSS epSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT pre0T jInHead_opsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen (JcsOpenInOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIS (jcsOpenEvInG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnDS (jsoDIS jso_DIS_valid)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnCvS (jso_coverIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClS (jso_clmIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIcS (jso_inc_opAS jso_inc_opHS jso_inc_MS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ClmI (jso_posI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.BndI (jso_hdr_abs1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg (AbsIn cutEq_of_absIn kr_dm_cutEq kr_al_cutEq rhXOkS_app
  rhXMOkS_app rhXOkCS_app)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ (RhXOkCS)
open ZK60.Exec.StageV (StageSeg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc)

open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)

/-! ## 1. The event at an extended window prover, and its inclusion -/

section Bnd

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
/-- **IN-C's opening event at a window prover `W`** (`OpnIS.jcsOpenEvInG` at S's objects read at each oracle's
statement, `W`'s log and transcript; the event `OpnInBS.jcsOpenBndInS` bounds at `(ApSS …).bind (ret ∘ f)`). -/
def JIvW (U : K) (sJ0 : ClsStmt Hdr) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) {β' : Type} (W : OC (QB Lq) Dig β')
    (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  jcsOpenEvInG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain
    hs hL (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4)
    ogStage.lc ogStage.h ogStage.Q ogStage.e 41 (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) W ops G

include hhf in
/-- **IN-C'S OPENING EVENT AT THE WINDOW PROVER LIES IN SEVEN EVENTS**: on every oracle where S's run accepts at the
families read at the prover's statement and IN-C's opening facts at `cxS` and `epSS` fail at the window prover's log
and transcript, one of the four salted extraction events of the IN-C replay with its segment (`A`, `H`, `M`, the
input endpoint) holds, or one of the three opening kinds (`opB`, `M`, `opA`) has its event at the IN-C replay on an
accepted run. -/
theorem opnIC_memW (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    {β' : Type} (W : OC (QB Lq) Dig β') (ops : β' → List Op) (G : QB Lq → Dig)
    (hlogE : ∃ V, (W.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (hopsA : ∀ (T : TrIS Lq hL20 R cfg s0 A G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (W.run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (hG : jcsOpenEvInG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain
      hs hL (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4)
      ogStage.lc ogStage.h ogStage.Q ogStage.e 41 (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
      W ops G) :
    XAS Lq hL20 R cfg hs hL s0 A sJ0 G ∨ XHS Lq hL20 R cfg hs hL s0 A sJ0 G ∨ XMS Lq hL20 R cfg hs hL s0 A G
      ∨ XXS Lq hL20 R cfg hs hL s0 A sJ0 G
      ∨ KEvS Lq hL20 R cfg s0 A (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) G
      ∨ KEvS Lq hL20 R cfg s0 A (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) G
      ∨ KEvS Lq hL20 R cfg s0 A (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) G := by
  obtain ⟨hacc, -, hnot⟩ := hG
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  -- the window prover's log, the replay's absorbs and output
  obtain ⟨⟨X0, hlog0⟩, habsR, hrunR⟩ := logS_ext Lq hL20 R cfg hhf hs hL hL64 sJ0 decOut d0 o0 s0 A id G T
  obtain ⟨V, hWV⟩ := hlogE
  obtain ⟨X, hlogW⟩ : ∃ X, (W.runLog G).2 = ((RPS Lq R cfg s0 A).runLog G).2 ++ X :=
    ⟨X0 ++ V, by rw [hWV, ← runLog_bindRet G (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) id, hlog0, List.append_assoc]⟩
  obtain ⟨rest, -, hopsE⟩ := hopsA T
  have hops : ops (W.run G)
      = bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T
        ++ stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1)) ++ rest := hopsE
  -- IN-C's acceptance at the bind prefix, its shape and the profile's goodness
  have hacc0 : jIncVerify (liftH G) (viDS cfg) (sOfA Lq s0 A G).inRoot T.inSeg.1
      (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T))
      = .ok ((T.inRecs, T.pending), T.tr1) := by
    have h1 := ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH.stagePub_inC (H := liftH G)
      (V := cfg.pubAt (sOfA Lq s0 A G)) T.hinC
    rw [← jInHead_opsT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T]
    exact h1
  have hpok := okS_of_acc Lq cfg (sOfA Lq s0 A G) hL20 (liftH G) T.inSeg _ _ _ _ hacc0
  have hg : RtGood Lq (jsoPfI 10 0 (pDS cfg))
      (bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T, [jIncData (viDS cfg) rcCx0 T.inSeg.1]) := by
    refine ⟨?_, ?_, ?_, List.Forall₂.cons hpok List.Forall₂.nil⟩
    · show (clsHdrOf cfg.hw (sOfA Lq s0 A G) ++ jBindOps _ _).length = 10
      rw [List.length_append]
      rfl
    · show sqN (clsHdrOf cfg.hw (sOfA Lq s0 A G) ++ jBindOps _ _) = 0
      rw [sqN_append]
      rfl
    · intro op hop
      rcases List.mem_append.mp hop with h | h
      · exact (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hhdrFit op h
      · exact ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd.jcsr_bind_fit _ _ hL20 op h
  have hcn := hcan (sOfA Lq s0 A G) G _ _ _ _ (decS_trace Lq hL20 R cfg hhf s0 A G T).2
  -- the profile's transcript at the window prover and at the replay
  have hτW := jso_rtTr_I Lq 10 0 (pDS cfg) cfg.key cfg.domain ops G
    (W.run G) _ _ rest hops hg
  have hopsR : (id : List Op → List Op) ((RPS Lq R cfg s0 A).run G)
      = bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T
        ++ stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1))
        ++ stgInS cfg (sOfA Lq s0 A G) := hrunR
  have hτR := jso_rtTr_I Lq 10 0 (pDS cfg) cfg.key cfg.domain (id : List Op → List Op) G ((RPS Lq R cfg s0 A).run G) _ _
    _ hopsR hg
  -- roots read at the profile's transcript are absorbed in the replay's log
  have hroot : ∀ (n i : ℕ) (r : List UInt8), i < n →
      Block.absAt ((rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) G
        (W.run G)).take n) i = some r →
      ∃ e ∈ ((RPS Lq R cfg s0 A).runLog G).2,
        Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1 = some r := by
    intro n i r hi h
    rw [ssh_absAt_take _ _ _ hi, hτW] at h
    exact habsR i r h
  have hpre0 := (icsDS hL20 cfg sJ0).hpre () rcCx0
  obtain ⟨-, hpA, hpH, hpM, hpX, -⟩ := jso_posI 10 0 (pDS cfg) (incHeadDraws (viDS cfg).pub) (by omega)
  -- the replay with its segment outputs the run's segment and statement
  have hout : ((RXS Lq R cfg s0 A).run G).2 = (some T.inSeg, sOfA Lq s0 A G) := by
    rw [OC.run_bind]
    exact sInRepXS_trace Lq cfg hL20 (sOfA Lq s0 A G) cfg.baseEntry G T
  have hlogX : ((RXS Lq R cfg s0 A).runLog G).2 = ((RPS Lq R cfg s0 A).runLog G).2 := bindX_log Lq cfg (aProj s0 A) G
  by_cases hXA : XAS Lq hL20 R cfg hs hL s0 A sJ0 G
  · exact Or.inl hXA
  by_cases hXH : XHS Lq hL20 R cfg hs hL s0 A sJ0 G
  · exact Or.inr (Or.inl hXH)
  by_cases hXM : XMS Lq hL20 R cfg hs hL s0 A G
  · exact Or.inr (Or.inr (Or.inl hXM))
  by_cases hXX : XXS Lq hL20 R cfg hs hL s0 A sJ0 G
  · exact Or.inr (Or.inr (Or.inr (Or.inl hXX)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  -- the four extraction facts at the replay's log, moved to the window prover's
  have hrtA : rtA ((RXS Lq R cfg s0 A).run G) = some T.inSeg.1.core.aRoot := by simp only [rtA, hout, Option.map_some]
  have hclA : clA ((RXS Lq R cfg s0 A).run G) = T.inSeg.1.core.aOpen.columns := by
    simp only [clA, hout, Option.map_some, Option.getD_some]
  have hrtH : rtH ((RXS Lq R cfg s0 A).run G) = some T.inSeg.1.core.hRoot := by simp only [rtH, hout, Option.map_some]
  have hclH : clH ((RXS Lq R cfg s0 A).run G) = T.inSeg.1.core.hOpen.columns := by
    simp only [clH, hout, Option.map_some, Option.getD_some]
  have hrtM : rtM ((RXS Lq R cfg s0 A).run G) = some T.inSeg.1.core.maskRoot := by simp only [rtM, hout, Option.map_some]
  have hclM : clM ((RXS Lq R cfg s0 A).run G) = T.inSeg.1.core.maskOpen.columns := by
    simp only [clM, hout, Option.map_some, Option.getD_some]
  have hrtX : rtX ((RXS Lq R cfg s0 A).run G) = some (sOfA Lq s0 A G).inRoot := by simp only [rtX, hout]
  have hclX : clX ((RXS Lq R cfg s0 A).run G) = (T.inSeg.1.closes.headD ZK60.Exec.StageV.IncV.ozk0).columns := by
    simp only [clX, hout, Option.map_some, Option.getD_some]
  have hIA := shdP_IinR_pA U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow
  have hIH := shdP_IinR_pH U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow
  have hIX := shdP_IinR_pX U cfg.P₀.stageTag (Hdr := Unit) lrV2 Lq hL20 cfg.P₀.statement cfg.P₀.embeddingDigest
    cfg.P₀.embeddingFold cfg.P₀.inRow
  have habA := (jso_inc_opAS U cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (viDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0) hIA rcCx0
    (sOfA Lq s0 A G).inRoot 10 0 hv ops G _ _ T.inSeg.1 rest hops hg _ _ _ hacc0 T.inSeg.2 hcn.1
    ((W.runLog G).2)).1
  have habH := (jso_inc_opHS U cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (viDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0) hIH rcCx0
    (sOfA Lq s0 A G).inRoot 10 0 hv ops G _ _ T.inSeg.1 rest hops hg _ _ _ hacc0 T.inSeg.2 hcn.1
    ((W.runLog G).2)).1
  obtain ⟨-, -, -, habM, -⟩ := jso_inc_MS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (viDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0) rfl
    (viDS cfg).lay.nFunctionals rfl rcCx0 (sOfA Lq s0 A G).inRoot 10 0 hv ops G _ _ T.inSeg.1 rest hops hg _ _ _ hacc0
    T.inSeg.2 hcn.1 ((W.runLog G).2)
  have hPA := hroot _ _ _ hpA habA
  have hPH := hroot _ _ _ (by omega) habH
  have hPM := hroot _ _ _ hpM habM
  -- `A`, `H`, `M`, endpoint facts at the window prover's log
  have hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (10 + 2) = some T.inSeg.1.core.aRoot.toList →
      RhXOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (rkAt ogStage (icsDS hL20 cfg sJ0).pA.rows (10 + 2))
        ((W.runLog G).2) G hd
        T.inSeg.1.core.aOpen T.inSeg.1.core.aRoot := by
    intro hd habs
    rw [hlogW]
    refine rhXOkS_app cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL _ _ X G hd _ _ habs hPA ?_
    rw [← hlogX]
    exact xokS_AH cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (icsDS hL20 cfg sJ0).pA.rows
      (hrA_S Lq hL20 R cfg sJ0) rtA clA (RXS Lq R cfg s0 A) G _ rfl _ _ hXA hrtA hclA (by norm_num [rkAt, ogStage])
      (by norm_num [rkAt, ogStage]) hd habs
  have hxH : ∀ hd : List (TItem × Dig),
      Block.absAt hd (10 + (2 + (4 + incHeadDraws (viDS cfg).pub))) = some T.inSeg.1.core.hRoot.toList →
      RhXOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (rkAt ogStage (icsDS hL20 cfg sJ0).pH.rows (10 + (2 + (4 + incHeadDraws (viDS cfg).pub))))
        ((W.runLog G).2) G hd
        T.inSeg.1.core.hOpen T.inSeg.1.core.hRoot := by
    intro hd habs
    rw [hlogW]
    refine rhXOkS_app cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL _ _ X G hd _ _ habs hPH ?_
    rw [← hlogX]
    exact xokS_AH cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (icsDS hL20 cfg sJ0).pH.rows
      (hrH_S Lq hL20 R cfg sJ0) rtH clH (RXS Lq R cfg s0 A) G _ rfl _ _ hXH hrtH hclH (by norm_num [rkAt, ogStage])
      (by norm_num [rkAt, ogStage]) hd habs
  have hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) fs,
      MaskOkL lrV2 (liftH G) cfg.P₀.stageTag (rootFp 9) (rootFp 12) T.inSeg.1.core.maskRoot (pDS cfg).S fs
        (toMO T.inSeg.1.core.maskOpen) tM tA →
      Block.absAt hd (10 + (2 + 3)) = some T.inSeg.1.core.maskRoot.toList →
      RhXMOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (pDS cfg).S (10 + (2 + 3))
        ((W.runLog G).2) G hd tM
        T.inSeg.1.core.maskOpen := by
    intro hd tM tA fs hok habs
    rw [hlogW]
    refine rhXMOkS_app cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL _ _ _ X G hd tM _ _ habs hPM ?_
    rw [← hlogX]
    exact xokS_M cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (pDS cfg).S (hrM_S Lq hL20 R cfg)
      rtM clM (RXS Lq R cfg s0 A) G _ _ hXM hrtM hclM _ hd tM tA fs hok habs
  -- the endpoint: its root is the statement's input root, absorbed in the header's message at position `1`
  have habs1 : Block.absAt ((rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) G
      (W.run G)).take
        ((jsoPfI 10 0 (pDS cfg)).off 0 + ((jsoPfI 10 0 (pDS cfg)).part 0).oX)) 1
      = some (abExpMsg (cfg.hw (sOfA Lq s0 A G).hdr).inDig (sOfA Lq s0 A G).inRoot) := by
    rw [ssh_absAt_take _ _ 1 hpX, hτW]
    show Block.absAt (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      ((clsHdrOf cfg.hw (sOfA Lq s0 A G) ++ jBindOps _ _) ++ _)) 1 = _
    rw [List.append_assoc, jso_hdr_abs1]
  have hPX : ∃ e ∈ ((RPS Lq R cfg s0 A).runLog G).2,
      absMOf Lq cfg.key cfg.domain hs hL abRdIn e.1 = some (sOfA Lq s0 A G).inRoot := by
    obtain ⟨e, he, h⟩ := hroot _ 1 _ hpX habs1
    refine ⟨e, he, ?_⟩
    unfold absMOf
    rw [h, Option.bind_some, abRdIn_expMsg]
  have habsX : (Block.absAt ((rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) G
      (W.run G)).take
        ((jsoPfI 10 0 (pDS cfg)).off 0 + ((jsoPfI 10 0 (pDS cfg)).part 0).oX)) 1).bind abRdIn
      = some (sOfA Lq s0 A G).inRoot := by
    rw [habs1, Option.bind_some, abRdIn_expMsg]
  have hxX : RhXOkCS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL abRdIn
      (rkAt ogEp (icsDS hL20 cfg sJ0).pX.rows 1) (hrX_S Lq hL20 R cfg sJ0)
      ((W.runLog G).2) G
      ((rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) ops) G
        (W.run G)).take
          ((jsoPfI 10 0 (pDS cfg)).off 0 + ((jsoPfI 10 0 (pDS cfg)).part 0).oX))
      (T.inSeg.1.closes.headD ZK60.Exec.StageV.IncV.ozk0) (sOfA Lq s0 A G).inRoot := by
    rw [hlogW]
    refine rhXOkCS_app cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL abRdIn _ _ _ X G _ _ _ habsX
      hPX ?_
    rw [← hlogX]
    exact xokS_X cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (icsDS hL20 cfg sJ0).pX.rows
      (hrX_S Lq hL20 R cfg sJ0) abRdIn rtX clX (RXS Lq R cfg s0 A) G _ rfl _ _ hXX hrtX hclX
      (by norm_num [rkAt, ogEp]) (by norm_num [rkAt, ogEp]) _ habsX
  -- the cover at the window prover
  have hD := DIS_valid Lq hL20 R cfg hs hL U hK hv sJ0
  have hcov := jso_coverIS U hU hbij cfg.P₀.stageTag (le64_of_le20S hL20) hL64 cfg.key cfg.domain hs hL (viDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0)
    (hrX_S Lq hL20 R cfg sJ0) (viDS cfg).lay.nFunctionals rcCx0 (sOfA Lq s0 A G).inRoot 10 0 hv hD ops G _ _
    T.inSeg.1 rest hops hg _ _ _ hacc0 T.inSeg.2 hcn.1
    ((W.runLog G).2) hIA hIH hIX hcn.2 rfl rfl
    hxA hxH hxX hxM
  -- the logs cut alike at the profile's transcript
  have hcut : CutEq (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (bindPreT (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T
          ++ stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 T.inSeg.1))))
      ((W.runLog G).2)
      ((RPS Lq R cfg s0 A).runLog G).2 := by
    rw [hlogW]
    exact cutEq_of_absIn _ _ _ X habsR
  have hAF := (runAcc_aF_of (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A) blocks
      (fun G => ((aProj s0 A).run G).2) G hacc)
  rcases hcov with hB | hM | hA | ⟨hnM, hnA⟩
  · rw [hτW] at hB
    have hd := kr_dm_cutEq (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hB.1
    have ha := kr_al_cutEq (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hB.2
    refine Or.inl ⟨hAF, (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).ev_of_parts _ G ?_ ?_⟩
    · rw [hτR]
      exact hd
    · rw [hτR]
      exact ha
  · rw [hτW] at hM
    have hd := kr_dm_cutEq (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hM.1
    have ha := kr_al_cutEq (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hM.2
    refine Or.inr (Or.inl ⟨hAF, (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).ev_of_parts _ G ?_ ?_⟩)
    · rw [hτR]
      exact hd
    · rw [hτR]
      exact ha
  · rw [hτW] at hA
    have hd := kr_dm_cutEq (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hA.1
    have ha := kr_al_cutEq (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id) _ _ _ _ hcut hA.2
    refine Or.inr (Or.inr ⟨hAF, (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).ev_of_parts _ G ?_ ?_⟩)
    · rw [hτR]
      exact hd
    · rw [hτR]
      exact ha
  · exfalso
    have hclm := jso_clmIS U hU hbij cfg.P₀.stageTag (le64_of_le20S hL20) hL64 cfg.key cfg.domain hs hL (viDS cfg)
      (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt sJ0)) (pDS cfg) (icsDS hL20 cfg sJ0)
      (hrX_S Lq hL20 R cfg sJ0) (viDS cfg).lay.nFunctionals rcCx0 (sOfA Lq s0 A G).inRoot 10 0 hv hD ops G _ _
      T.inSeg.1 rest hops hg _ _ _ hacc0 T.inSeg.2 hcn.1
      ((W.runLog G).2)
      (ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum.hmI_S cfg) rfl (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
      hIA hIH hIX hcn.2 rfl rfl hxA hxH hxX hxM hnM hnA
    rw [rowsA_S Lq hL20 R cfg sJ0] at hclm
    apply hnot
    rw [RtSS_hdr Lq hL20 R cfg hhf]
    exact hclm


include hhf in
/-- **(C): IN-C'S OPENING EVENT AT THE WINDOW PROVER IS RARE** (`OpnIS.JcsOpenBndInG` at S's objects read at each
oracle's statement, the window prover `(ApSS …).bind (ret ∘ f)`, header length `|hdr| + 4`, `rA = 41`,
`rH = (icsDS hL20 cfg sJ0).pH.rows`, `S = (pDS cfg).S`): `Pr ≤ epsInS … qa`, for an adversary of `qa` queries with
`qa + qRIS + 1 ≤ 2^102`. Inputs: the public facts (`hL64`, `hK`, `hv`, `hp`), the decoder's canonicity `hcan`
(`FinalCSJ3`'s) and the window system's `hopsA` (as in `SWInCS.hcInSd_S`). This is the bound `SWTruS.xinSdS_bound`
takes as `hopen`. -/
theorem jcsOpenBndInW (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    {β' : Type} (W : OC (QB Lq) Dig β') (ops : β' → List Op)
    (hlogE : ∀ G : QB Lq → Dig, ∃ V, (W.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (hopsA : ∀ (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (W.run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qRIS cfg + 1 ≤ 2 ^ 102) :
    prH (JIvW Lq hL20 R cfg hhf hs hL U sJ0 s0 A W ops)
      ≤ epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa := by
  have hP := aProj_bounded s0 hA
  have hRX : (RXS Lq R cfg s0 A).Bounded (qa + qRIS cfg) :=
    hP.bind (k := atStmt (sInRepXS Lq cfg)) (fun b => sInRepXS_bounded Lq cfg b.1 b.2)
  have hq' : qa + qRIS cfg + 1 ≤ 2 ^ 102 := hq
  have bA := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hrA_S Lq hL20 R cfg sJ0)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtA clA (qa + qRIS cfg) hq' (RXS Lq R cfg s0 A) hRX
  have bH := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hrH_S Lq hL20 R cfg sJ0)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtH clH (qa + qRIS cfg) hq' (RXS Lq R cfg s0 A) hRX
  have bM := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hrM_S Lq hL20 R cfg)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtM clM (qa + qRIS cfg) hq' (RXS Lq R cfg s0 A) hRX
  have bX := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hrX_S Lq hL20 R cfg sJ0)
    (absMOf Lq cfg.key cfg.domain hs hL abRdIn) rtX clX (qa + qRIS cfg) hq' (RXS Lq R cfg s0 A) hRX
  have kB : prH (KEvS Lq hL20 R cfg s0 A (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id))
      ≤ bndB (KBS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2 :=
    bndInS Lq hL20 cfg hp hs hL _ rfl (B := aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (BT := aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (JT := aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (l := blocks) (aProj s0 A) qa hP
  have kM : prH (KEvS Lq hL20 R cfg s0 A (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id))
      ≤ bndB (KMS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2 :=
    bndInS Lq hL20 cfg hp hs hL _ rfl (B := aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (BT := aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (JT := aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (l := blocks) (aProj s0 A) qa hP
  have kA : prH (KEvS Lq hL20 R cfg s0 A (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id))
      ≤ bndB (KAS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 id).toFirstKind qa (qRIS cfg) 2 :=
    bndInS Lq hL20 cfg hp hs hL _ rfl (B := aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (BT := aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (JT := aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (l := blocks) (aProj s0 A) qa hP
  have h7 := (prH_or_le _ _).trans (add_le_add kM kA)
  have h6 := (prH_or_le _ _).trans (add_le_add kB h7)
  have h5 := (prH_or_le _ _).trans (add_le_add bX h6)
  have h4 := (prH_or_le _ _).trans (add_le_add bM h5)
  have h3 := (prH_or_le _ _).trans (add_le_add bH h4)
  have h2 := (prH_or_le _ _).trans (add_le_add bA h3)
  refine le_trans (prH_mono ?_) h2
  intro G hG
  exact opnIC_memW Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK hv sJ0 decOut d0 o0 s0 A hcan W ops G (hlogE G) (hopsA G) hG


end Bnd

/-! ## 2. At the extended run provers -/

section SE

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (repE ApSE apSE_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2 apSE2_log apSE2_bind_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (repL towRecs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **`hlogE` at `ApSE`** (over `vOCSE`): its log is `ApSS`'s followed by the run-key replay. -/
theorem hlogI_SE (G : QB Lq → Dig) :
    ∃ V, (((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (id a))).runLog G).2
      = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V :=
  ⟨((repE cfg Lq nE (sOfA Lq s0 A G).verdict ((runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)).run G)).runLog G).2,
    by rw [runLog_bindRet, apSE_log]⟩

/-- **`hlogE` at `ApSE2`** (over `vOCSE2`): its log is `ApSS`'s followed by the run-key replay and the block chains'
replays. -/
theorem hlogI_SE2 (G : QB Lq → Dig) :
    ∃ V, (((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (id a))).runLog G).2
      = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V :=
  ⟨((repE cfg Lq nE (sOfA Lq s0 A G).verdict ((runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)).run G)).runLog G).2
    ++ ((repL (L := Lq) (some kO) nT (towRecs dT dA dP ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).run G))).runLog G).2,
    by rw [runLog_bindRet, apSE2_log, apSE_log, List.append_assoc]⟩

include hhf in
/-- **(C) FOR IN-C AT `ApSE`** (over `vOCSE`, ruling J7c-7): `Pr ≤ OpnInBS.epsInS … qa` at any reader `ops` with
`hopsA` there (J7c's `SWOpsI.hopsA_SE`). -/
theorem jcsOpenBndInSE (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (ops : OutS → List Op)
    (hopsA : ∀ (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (id a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qRIS cfg + 1 ≤ 2 ^ 102) :
    prH (JIvW Lq hL20 R cfg hhf hs hL U sJ0 s0 A ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (id a)))
        ops)
      ≤ epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa :=
  jcsOpenBndInW Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK hv hp sJ0 decOut d0 o0 s0 A hcan _ ops
    (hlogI_SE Lq R cfg sJ0 decOut d0 o0 nE s0 A) hopsA qa hA hq

include hhf in
/-- **(C) FOR IN-C AT THE FINAL WINDOW PROVER** (over `vOCSE2`, ruling J7-rep1 (a)): `Pr ≤ OpnInBS.epsInS … qa`, with
`hopsA` stated at `ApSE` (the output is the same: `OpnOutE2.apSE2_bind_run`). -/
theorem jcsOpenBndInSE2 (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (ops : OutS → List Op)
    (hopsA : ∀ (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (id a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qRIS cfg + 1 ≤ 2 ^ 102) :
    prH (JIvW Lq hL20 R cfg hhf hs hL U sJ0 s0 A
        ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (id a))) ops)
      ≤ epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa :=
  jcsOpenBndInW Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK hv hp sJ0 decOut d0 o0 s0 A hcan _ ops
    (hlogI_SE2 Lq R cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A)
    (fun G T => by
      rw [apSE2_bind_run]
      exact hopsA G T) qa hA hq

end SE

/-! ## Non-vacuity -/

section NonVac

/-- Premises (failure control): a one-question log is not the empty log followed by anything shorter (`hlogE` is not
automatic: `W`'s log must START with `ApSS`'s). Honest: the empty append meets it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (QB 64 × Dig)
  premises x := ¬ ∃ V, ([] : List (QB 64 × Dig)) = ((((none : Option Dig), (⟨[], by simp⟩ : {l : List UInt8 // l.length ≤ 64})), zeroDig) :: x) ++ V
  honestAccepts x := ∃ V, x = x ++ V

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], fun ⟨V, h⟩ => by simp at h, ⟨[], (List.append_nil []).symm⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInW
