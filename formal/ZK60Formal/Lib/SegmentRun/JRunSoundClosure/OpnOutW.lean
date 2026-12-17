/-
Profile J v2 (D109), D105's own-query route (3), step (c), ruling J7c-7 (`vOC := vOCSE`): **OUT-C's opening (C) at
an EXTENDED window prover**, by the cut step (no fallback; the constant does not move).

`OpnOutBS` bounds OUT-C's opening event at the window prover over `vOCS` (`SWInCS.ApSS`). The final instance's window
prover runs `SWPassE.vOCSE`, whose log is `ApSS`'s followed by a replay of the run chain's operations from a fresh
keyed transcript (`SWPassE.apSE_log`), all under the run key. Here the window prover is a parameter `W` with:

* `hlogE`: `W`'s log is `ApSS`'s log followed by questions whose keys are neither the stage tag's leaf key nor its node
  key (`OkOApp.KeyOff`);
* `hopsO`: `W`'s operations are the run's prefix, OUT-C's part steps, then more (J7c's form).

The cover (`OpnClOS.jso_coverOS`) is taken at `ApSS`'s log with `W`'s transcript; the kinds' and extraction cases are
`OpnOutBS`'s events unchanged (at OUT-C's replay with its segment and at OUT-C's stage prover); the good case
(`OpnClOS.jso_clmOS`: `JcsOpenOutOkG` at `ApSS`'s log) moves to `W`'s log by `OkOApp.jcsOpenOutOkG_app`.

* **`JOvW`** (the event at `W`), **`opnOC_memW`** (it lies in `OpnOutBS`'s six events), **`jcsOpenBndOutW`** (`Pr ≤
  OpnOutBS.epsOutS`, the same bound);
* at the final window prover over `vOCSE`: **`repE_keys`** (the replay asks only run-key questions),
  **`hlogE_SE`**, **`jcsOpenBndOutSE`** (`W := (ApSE …).bind (ret ∘ id)`, `ops := ropsS`; `hopsO` by
  `SWOpsO.hopsO_SE`, `hv` by `PfVS.hvOS`, `hdecO` by `SWDecO.hdecO_S`, key separation by `FarDepSJ.keySepS`: no
  premise beyond `OpnOutBS`'s public ones, `A`'s query bound and `qa + qROS + 1 ≤ 2^102`).

No premise carries a conclusion. Constant: `epsOutS` unchanged (`SideFitS3`'s `εO`); the fallback (at most 41,376
units) is not needed. A later extension of the pass (more appended questions) needs only `hlogE` again: its questions'
keys off the stage tag's leaf and node keys.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty append meets `KeyOff` and the appended run-key replay is
non-empty at a fitting domain (`jcNewOC` asks one question); failure control: a question under the tag's node key
fails `KeyOff`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOutBS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OkOApp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPassE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpsO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDecO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PfVS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutW

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV IncV StageSeg OutcPub OutcGeo outcAGroups outcHGroups outcLay)
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds2 (jsoKB2 jsoKA2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF (JcsOpenOutOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOS (jcsOpenEvOutG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (XOpS xOpS_u126 xokS_AH xokS_M RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MaskOkL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClOS (jsoDOS jso_DOS_valid jso_coverOS jso_clmOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlOS (jso_outc_opAS jso_outc_opHS jso_outc_MS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOXS (sOutRepTXS sOutRepTXS_bounded sOutRepTXS_trace bindXO_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOLg (logO_eqS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (rcPcsAtR_stage runAcc_aF_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS oPubS pAG pHG pOS pO_eqG h15S hOutS stagePub_outCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS TrS W0S w0S_len w0S_sq w0S_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (qROS bndOutS hlS_const hqS_const)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS icsDS iRL_pos iRL_state iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (jst_opsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar (jpS_hM jpS_hgeom sRS_hdecS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS (vd_clsHdr)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutBS
open ZK60.Lib.SegmentRun.JRunSoundClosure.OkOApp (KeyOff keyOff_of_sep jcsOpenOutOkG_app)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ (jOpsOC_keys jcNewOC_keys)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (repE opsE ropsS ApSE apSE_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)


/-! ## 1. The event at an extended window prover, and its inclusion -/

section Bnd

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **OUT-C's opening event at a window prover `W`** (the verdict below `256`; `OpnOS.jcsOpenEvOutG` at S's objects
read at each oracle's statement, `W`'s log and transcript, header `hlS cfg sJ0 + 2`, `rA = 76`, `rH = 38`, `S = 8`). -/
def JOvW (U : K) (sJ0 : ClsStmt Hdr) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) {β' : Type} (W : OC (QB Lq) Dig β')
    (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  (sOfA Lq s0 A G).verdict < 256
    ∧ jcsOpenEvOutG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.key cfg.domain hs hL
      (voS cfg (sOfA Lq s0 A G).verdict) (hlS cfg sJ0 + 2) ogStage.lc ogStage.h ogStage.Q ogStage.e 76 38 8
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) W ops G

include hhf in
/-- **OUT-C'S OPENING EVENT AT AN EXTENDED WINDOW PROVER LIES IN THE SAME SIX EVENTS**: at a window prover `W` whose
log is `ApSS`'s followed by questions under keys off the stage tag's leaf and node keys (`hlogE`), and whose
operations are the run's prefix, OUT-C's part steps and more (`hopsO`), where the verdict is below `256`, S's run
accepts and OUT-C's opening facts at `cxS` fail at `W`'s log and transcript, one of `OpnOutBS`'s three salted extraction
events or three kinds' events holds. The cover is taken at `ApSS`'s log; its good case moves to `W`'s log by
`OkOApp.jcsOpenOutOkG_app` (the cut step). -/
theorem opnOC_memW (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr)
    (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hdecO : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) (raw : List UInt8) (a c : Dig) (y : StageSeg × List UInt8 × Dig),
      (sRS cfg (icsDS hL20 cfg) s G).decodeOut raw a c = some y →
        Block.CoreCanon y.1.core ∧ StageFS.SlotsShape (voS cfg s.verdict).bp.geom y.1.core)
    {β' : Type} (W : OC (QB Lq) Dig β') (ops : β' → List Op) (G : QB Lq → Dig)
    (hlogE : ∃ V, (W.runLog G).2 = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V ∧ KeyOff cfg.P₀.stageTag Lq V)
    (hopsO : ∀ T : TrS Lq hL20 cfg (sOfA Lq s0 A G) (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G,
      ∃ rest : List Op,
        ops (W.run G)
          = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart (pOS cfg))
            (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg)) ++ rest)
    (hG : JOvW Lq hL20 cfg hs hL U sJ0 s0 A W ops G) :
    XAO Lq hL20 cfg hs hL d0 s0 A sJ0 G ∨ XHO Lq hL20 cfg hs hL d0 s0 A sJ0 G ∨ XMO Lq hL20 cfg hs hL d0 s0 A sJ0 G
      ∨ KEvO Lq hL20 cfg d0 s0 A sJ0 (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv) G
      ∨ KEvO Lq hL20 cfg d0 s0 A sJ0 (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv) G
      ∨ KEvO Lq hL20 cfg d0 s0 A sJ0 (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv) G := by
  obtain ⟨hv256, hacc, hnot⟩ := hG
  have hAF := runAcc_aF_of (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A) blocks
    (aSg (aProj s0 A)) G hacc
  obtain ⟨T⟩ : Nonempty (TrS Lq hL20 cfg (sOfA Lq s0 A G) (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G) :=
    ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  -- the replay's segment and operations on the trace; the header is a prefix of the run's prefix
  obtain ⟨hseg, hrunR, hpfx⟩ := sOutRepTXS_trace Lq hL20 cfg hhf (sJ := sOfA Lq s0 A G) (s := sOfA Lq s0 A G)
    (l := blocks) (segs := aSg (aProj s0 A)) (G := G) d0 (pOS cfg) T
  rw [← hlS_const cfg sJ0 (sOfA Lq s0 A G), ← hqS_const cfg sJ0 (sOfA Lq s0 A G)] at hseg
  obtain ⟨rest, hops⟩ := hopsO T
  -- OUT-C's acceptance at the run's prefix
  have hst : (T.st ZK60.J.blocks).1
      = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (W0S Lq hL20 cfg hhf T) :=
    jst_opsG (Rt := rtSJ Lq hL20 cfg hhf (sOfA Lq s0 A G)) (mS := fun _ => 23) (hM := jpS_hM cfg (sOfA Lq s0 A G))
      (hgeom := jpS_hgeom cfg (sOfA Lq s0 A G))
      (hdecS := fun G' k raw b' p' fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) (sOfA Lq s0 A G) G' k
        raw b' p' fr fin h) T ZK60.J.blocks le_rfl
  have hacc0 := stagePub_outCS (H := liftH G) (V := cfg.pubAt (sOfA Lq s0 A G)) T.houtC
  rw [hst] at hacc0
  obtain ⟨hcan, hsh⟩ := hdecO (sOfA Lq s0 A G) G T.rawO _ _ _ T.hdecOut
  -- the profile's goodness at the run's prefix
  have hg : RtGood Lq (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg))
      (W0S Lq hL20 cfg hhf T, [rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg]) := by
    refine ⟨?_, ?_, w0S_fit Lq hL20 cfg hhf T, List.Forall₂.cons (hOutS Lq hL20 cfg T) List.Forall₂.nil⟩
    · show (W0S Lq hL20 cfg hhf T).length = hlS cfg sJ0
      rw [w0S_len, hlS_const cfg (sOfA Lq s0 A G) sJ0]
    · show sqN (W0S Lq hL20 cfg hhf T) = hqS cfg sJ0
      rw [w0S_sq, hqS_const cfg (sOfA Lq s0 A G) sJ0]
  -- the profile's transcript at the window prover and at the replay
  have hτW := jso_rtTr_I Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) cfg.key cfg.domain ops G
    (W.run G) _ _ rest hops hg
  have hrunR' : (id : List Op → List Op)
      (((aProj s0 A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))).run G)
      = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart (pOS cfg))
          (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg)) ++ [] := by
    rw [List.append_nil, OC.run_bind]
    exact hrunR
  have hτR := jso_rtTr_I Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) cfg.key cfg.domain (id : List Op → List Op) G
    (((aProj s0 A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))).run G) _ _ [] hrunR' hg
  -- the logs: the window prover's is the stage prover's, which is the replay with its segment's
  have hd0 : (decOS Lq cfg (sOfA Lq s0 A G) T.raw0
      (Tr.state (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G))))
      ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (clsHdrOf cfg.hw (sOfA Lq s0 A G)))).run G)).run G = some (T.inSeg, T.root, T.end0) := by
    have ht0 : runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G)) = T.tr0 :=
      (jHdr_start cfg.domain cfg.key cfg.hw (sOfA Lq s0 A G) (liftH G) T.tr0 T.htr0).symm
    have hdec : (iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).decodeIn T.raw0
        ((iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).state T.tr0)
        ((iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).pos T.tr0)
        = some (T.inSeg, T.root, T.end0) := T.hdecIn
    rw [iRL_decodeIn (lrV2OC (L := Lq)), iRL_state, iRL_pos] at hdec
    rw [ht0]
    exact hdec
  have hlogW : (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2)
      = ((RXO Lq cfg d0 s0 A sJ0).runLog G).2 := by
    rw [← runLog_bindRet G (ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A) (fun a => a),
      logO_eqS Lq R cfg hs hL (le_trans (by norm_num) hL20) sJ0 d0 o0 s0 A (pOS cfg) (fun a => a) G T.raw0 T.hraw0 _
        hd0]
    exact (bindXO_log Lq hL20 cfg hhf sJ0 d0 (aProj s0 A) G T).symm
  have hlogR : (((aProj s0 A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))).runLog G).2
      = ((RXO Lq cfg d0 s0 A sJ0).runLog G).2 := (bindXO_log Lq hL20 cfg hhf sJ0 d0 (aProj s0 A) G T).symm
  -- the replay's segment
  have hseg' : ((RXO Lq cfg d0 s0 A sJ0).run G).2.map Prod.fst = some T.outSeg := by
    rw [OC.run_bind]
    exact hseg
  obtain ⟨y, hy, hy1⟩ := Option.map_eq_some_iff.mp hseg'
  have hrtA : rtAO ((RXO Lq cfg d0 s0 A sJ0).run G) = some T.outSeg.core.aRoot := by
    simp only [rtAO, hy, Option.map_some, hy1]
  have hclA : clAO ((RXO Lq cfg d0 s0 A sJ0).run G) = T.outSeg.core.aOpen.columns := by
    simp only [clAO, hy, Option.map_some, Option.getD_some, hy1]
  have hrtH : rtHO ((RXO Lq cfg d0 s0 A sJ0).run G) = some T.outSeg.core.hRoot := by
    simp only [rtHO, hy, Option.map_some, hy1]
  have hclH : clHO ((RXO Lq cfg d0 s0 A sJ0).run G) = T.outSeg.core.hOpen.columns := by
    simp only [clHO, hy, Option.map_some, Option.getD_some, hy1]
  have hrtM : rtMO ((RXO Lq cfg d0 s0 A sJ0).run G) = some T.outSeg.core.maskRoot := by
    simp only [rtMO, hy, Option.map_some, hy1]
  have hclM : clMO ((RXO Lq cfg d0 s0 A sJ0).run G) = T.outSeg.core.maskOpen.columns := by
    simp only [clMO, hy, Option.map_some, Option.getD_some, hy1]
  by_cases hXA : XAO Lq hL20 cfg hs hL d0 s0 A sJ0 G
  · exact Or.inl hXA
  by_cases hXH : XHO Lq hL20 cfg hs hL d0 s0 A sJ0 G
  · exact Or.inr (Or.inl hXH)
  by_cases hXM : XMO Lq hL20 cfg hs hL d0 s0 A sJ0 G
  · exact Or.inr (Or.inr (Or.inl hXM))
  refine Or.inr (Or.inr (Or.inr ?_))
  -- the extraction facts at the window prover's log
  have hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hlS cfg sJ0 + 2) = some T.outSeg.core.aRoot.toList →
      RhXOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (rkAt ogStage (pAO cfg (sOfA Lq s0 A G).verdict).rows (hlS cfg sJ0 + 2))
        (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2) G hd
        T.outSeg.core.aOpen T.outSeg.core.aRoot := by
    intro hd habs
    rw [hlogW]
    exact xokS_AH cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL 76 (hr76 Lq hL20) rtAO clAO
      (RXO Lq cfg d0 s0 A sJ0) G _ (rowsAO cfg _) _ _ hXA hrtA hclA (by norm_num [rkAt, ogStage])
      (by norm_num [rkAt, ogStage]) hd habs
  have hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hlS cfg sJ0 + (2 + (4 + 2))) = some T.outSeg.core.hRoot.toList →
      RhXOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (rkAt ogStage (pHO cfg (sOfA Lq s0 A G).verdict).rows (hlS cfg sJ0 + (2 + (4 + 2))))
        (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2) G hd
        T.outSeg.core.hOpen T.outSeg.core.hRoot := by
    intro hd habs
    rw [hlogW]
    exact xokS_AH cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL 38 (hr38 Lq hL20) rtHO clHO
      (RXO Lq cfg d0 s0 A sJ0) G _ (rowsHO cfg _) _ _ hXH hrtH hclH (by norm_num [rkAt, ogStage])
      (by norm_num [rkAt, ogStage]) hd habs
  have hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) cfg.P₀.stageTag (rootFp 9) (rootFp 12) T.outSeg.core.maskRoot (pOS cfg).S fs
        (toMO T.outSeg.core.maskOpen) tM tA →
      Block.absAt hd (hlS cfg sJ0 + (2 + 3)) = some T.outSeg.core.maskRoot.toList →
      RhXMOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (pOS cfg).S (hlS cfg sJ0 + (2 + 3))
        (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2) G hd tM
        T.outSeg.core.maskOpen := by
    intro hd tM tA fs hok habs
    rw [hlogW]
    exact xokS_M cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL 8 (hr20 Lq hL20) rtMO clMO
      (RXO Lq cfg d0 s0 A sJ0) G _ _ hXM hrtM hclM _ hd tM tA fs hok habs
  -- the verifier read off the header at the single phase's end
  have hW : vdWout (voS cfg) ((rtTr cfg.key cfg.domain Lq (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg))
      (jsoRdI Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) ops) G
      (W.run G)).take
        (hlS cfg sJ0 + (jIncPart (pOS cfg)).pre)) = voS cfg (sOfA Lq s0 A G).verdict := by
    have h8 : 8 ≤ hlS cfg sJ0 := by unfold hlS; omega
    have h6 : 6 < hlS cfg sJ0 + (jIncPart (pOS cfg)).pre := by omega
    rw [hτW]
    obtain ⟨r0, hr0⟩ := hpfx
    rw [← hr0, List.append_assoc]
    exact vd_clsHdr (liftH G) _ (cfg.hw (sOfA Lq s0 A G).hdr) (sOfA Lq s0 A G).inRoot (sOfA Lq s0 A G).verdict _ _
      h6 hv256 (voS cfg)
  -- the cover at the window prover
  obtain ⟨hwA, hmA, hwH, hmH⟩ := wAO_v cfg (sOfA Lq s0 A G).verdict
  have hD := DOS_valid Lq hL20 cfg hs hL U hK sJ0 hv
  have hcnt : ∀ (H : HIn → Dig) (core : Block.Core) (t : Tr) (ch : List Fp2) (recs : List Block.SlotRec)
      (acc : Block.Acc) (t4 : Tr), StageFS.stageSlots H (voS cfg (sOfA Lq s0 A G).verdict).bp 2 OutcV.bga core t
        = .ok (ch, recs, acc, t4) → core.slots.length = (voS cfg (sOfA Lq s0 A G).verdict).bp.geom.slots.length →
        acc.claims.a.length = 29 ∧ (acc.claims.h ++ [(voS cfg (sOfA Lq s0 A G).verdict).lay.logupSumClaim]).length = 10 :=
    fun H core t ch recs acc t4 h hsl => by
      obtain ⟨hA, hH, -, -⟩ := rc_outcSlots_counts H (voS cfg (sOfA Lq s0 A G).verdict) core t ch recs acc t4 h hsl
      exact ⟨hA, hH⟩
  have hgeomO : ∀ k, k < (voS cfg (sOfA Lq s0 A G).verdict).bp.geom.slots.length →
      1 ≤ (Block.slotShape (voS cfg (sOfA Lq s0 A G).verdict).bp k).2.2 :=
    fun k hk => (rc_outcBounds (voS cfg (sOfA Lq s0 A G).verdict) k hk).1
  have hcov := jso_coverOS U hU hbij cfg.P₀.stageTag (le64_of_le20S hL20) hL64 cfg.key cfg.domain hs hL
    (voS cfg (sOfA Lq s0 A G).verdict) (pOS cfg) 29 10 (pAO cfg (sOfA Lq s0 A G).verdict)
    (pHO cfg (sOfA Lq s0 A G).verdict) 14 (hlS cfg sJ0) (hqS cfg sJ0) (pAO cfg 0).rows (pHO cfg 0).rows
    (hrAO Lq hL20 cfg) (vdWout (voS cfg)) (voS cfg 0).lay.logupSumClaim hv hD ops G
    (W.run G)
    (W0S Lq hL20 cfg hhf T) T.outSeg rest hops hg _ _ _ hacc0 hsh hcan
    (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2)
    hwA hmA hwH hmH hcnt hgeomO rfl (kMO cfg _) (pAO_stage cfg U _) (pHO_stage cfg U _) hW
    (lscO_v cfg _) (rowsAO_v cfg _) (rowsHO_v cfg _) (preO_v cfg _) hxA hxH hxM
  rcases hcov with hB | hM | hA | ⟨hnM, hnA⟩
  · rw [hτW, hlogW, ← hlogR, ← hτR] at hB
    exact Or.inl ⟨hAF, (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).ev_of_parts _ G hB.1 hB.2⟩
  · rw [hτW, hlogW, ← hlogR, ← hτR] at hM
    exact Or.inr (Or.inl ⟨hAF, (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).ev_of_parts _ G hM.1 hM.2⟩)
  · rw [hτW, hlogW, ← hlogR, ← hτR] at hA
    exact Or.inr (Or.inr ⟨hAF, (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).ev_of_parts _ G hA.1 hA.2⟩)
  · exfalso
    have hclm := jso_clmOS U hU hbij cfg.P₀.stageTag (le64_of_le20S hL20) hL64 cfg.key cfg.domain hs hL
      (voS cfg (sOfA Lq s0 A G).verdict) (pOS cfg) 29 10 (pAO cfg (sOfA Lq s0 A G).verdict)
      (pHO cfg (sOfA Lq s0 A G).verdict) 14 (hlS cfg sJ0) (hqS cfg sJ0) (pAO cfg 0).rows (pHO cfg 0).rows
      (hrAO Lq hL20 cfg) (vdWout (voS cfg)) (voS cfg 0).lay.logupSumClaim hv hD ops G
      (W.run G)
      (W0S Lq hL20 cfg hhf T) T.outSeg rest hops hg _ _ _ hacc0 hsh hcan
      (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2)
      hwA hmA hwH hmH hcnt hgeomO rfl (kMO cfg _) (pAO_stage cfg U _) (pHO_stage cfg U _) hW
      (lscO_v cfg _) (rowsAO_v cfg _) (rowsHO_v cfg _) (preO_v cfg _) (rc_outcGeom_gt _) hxA hxH hxM hnM hnA
    rw [rowsAO, rowsHO] at hclm
    obtain ⟨V, hWV, hoff⟩ := hlogE
    rw [hWV] at hnot
    exact hnot ((jcsOpenOutOkG_app U cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL _ _ _ _ _ _ _
      _ _ G _ V hoff _).mpr hclm)

end Bnd

/-! ## 2. The bound -/

section Eps

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

include hhf in
/-- **(C) FOR OUT-C AT AN EXTENDED WINDOW PROVER**: `Pr[JOvW … W ops] ≤ OpnOutBS.epsOutS … qa` (the same bound as at
`ApSS`), for every window prover `W` meeting `hlogE` and `hopsO` at every oracle. -/
theorem jcsOpenBndOutW (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr)
    (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hdecO : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) (raw : List UInt8) (a c : Dig) (y : StageSeg × List UInt8 × Dig),
      (sRS cfg (icsDS hL20 cfg) s G).decodeOut raw a c = some y →
        Block.CoreCanon y.1.core ∧ StageFS.SlotsShape (voS cfg s.verdict).bp.geom y.1.core)
    {β' : Type} (W : OC (QB Lq) Dig β') (ops : β' → List Op)
    (hlogE : ∀ G : QB Lq → Dig, ∃ V, (W.runLog G).2
      = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V ∧ KeyOff cfg.P₀.stageTag Lq V)
    (hopsO : ∀ (G : QB Lq → Dig) (T : TrS Lq hL20 cfg (sOfA Lq s0 A G) (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G),
      ∃ rest : List Op,
        ops (W.run G)
          = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart (pOS cfg))
            (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg)) ++ rest)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    prH (JOvW Lq hL20 cfg hs hL U sJ0 s0 A W ops)
      ≤ epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv qa := by
  have hP := aProj_bounded s0 hA
  have hRX : (RXO Lq cfg d0 s0 A sJ0).Bounded (qa + qROS) :=
    hP.bind (k := atStmt fun s => sOutRepTXS Lq cfg s s d0 (pOS cfg) (hlS cfg sJ0) (hqS cfg sJ0))
      (fun b => sOutRepTXS_bounded Lq cfg b.1 b.1 d0 (pOS cfg) (hlS cfg sJ0) (hqS cfg sJ0) b.2)
  have bA := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hr76 Lq hL20)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtAO clAO (qa + qROS) hq (RXO Lq cfg d0 s0 A sJ0) hRX
  have bH := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hr38 Lq hL20)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtHO clHO (qa + qROS) hq (RXO Lq cfg d0 s0 A sJ0) hRX
  have bM := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hr20 Lq hL20)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtMO clMO (qa + qROS) hq (RXO Lq cfg d0 s0 A sJ0) hRX
  have kB : prH (KEvO Lq hL20 cfg d0 s0 A sJ0 (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv))
      ≤ bndB (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56 :=
    bndOutS Lq hL20 cfg hs hL hhf sJ0 d0 _ rfl (l := blocks) (aProj s0 A) qa hP
  have kM : prH (KEvO Lq hL20 cfg d0 s0 A sJ0 (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv))
      ≤ bndB (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56 :=
    bndOutS Lq hL20 cfg hs hL hhf sJ0 d0 _ rfl (l := blocks) (aProj s0 A) qa hP
  have kA : prH (KEvO Lq hL20 cfg d0 s0 A sJ0 (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv))
      ≤ bndB (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56 :=
    bndOutS Lq hL20 cfg hs hL hhf sJ0 d0 _ rfl (l := blocks) (aProj s0 A) qa hP
  have h5 := (prH_or_le _ _).trans (add_le_add kM kA)
  have h4 := (prH_or_le _ _).trans (add_le_add kB h5)
  have h3 := (prH_or_le _ _).trans (add_le_add bM h4)
  have h2 := (prH_or_le _ _).trans (add_le_add bH h3)
  have h1 := (prH_or_le _ _).trans (add_le_add bA h2)
  refine le_trans (prH_mono ?_) h1
  intro G hG
  exact opnOC_memW Lq hL20 cfg hhf hs hL hL64 U hU hbij hK sJ0 hv d0 o0 s0 A hdecO W ops G (hlogE G) (hopsO G) hG

end Eps

/-! ## 3. At the final window prover over `vOCSE` -/

section SE

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **The extended pass's replay asks only run-key questions.** -/
theorem repE_keys (nE v : ℕ) (out : OutS) (G : QB Lq → Dig) :
    ∀ e ∈ ((repE cfg Lq nE v out).runLog G).2, e.1.1 = cfg.key := by
  intro e he
  unfold repE at he
  rw [OC.runLog_bind] at he
  rcases List.mem_append.mp he with h | h
  · exact (jcNewOC_keys (L := Lq) G cfg.domain cfg.key).1 e h
  · rw [jOpsOC_keys (L := Lq) G ((jcNewOC cfg.domain cfg.key).run G) ((opsE cfg v out).take nE) e h]
    exact (jcNewOC_keys (L := Lq) G cfg.domain cfg.key).2

/-- **`hlogE` at the final window prover**: `(ApSE …).bind (ret ∘ id)`'s log is `ApSS`'s, then run-key questions. -/
theorem hlogE_SE (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr)
    (A : AdvS Hdr Lq) (G : QB Lq → Dig) :
    ∃ V, (((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).bind (fun a => OC.ret (id a))).runLog G).2
      = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V ∧ KeyOff cfg.P₀.stageTag Lq V := by
  refine ⟨((repE cfg Lq nE (sOfA Lq s0 A G).verdict
      ((runP (aProj s0 A) (vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0)).run G)).runLog G).2, ?_,
    keyOff_of_sep cfg.P₀.stageTag Lq (FarDepSJ.keySepS cfg) _ (repE_keys Lq cfg nE _ _ G)⟩
  rw [runLog_bindRet, apSE_log]

include hhf in
/-- **(C) FOR OUT-C AT THE FINAL WINDOW PROVER** (over `vOCSE`, ruling J7c-7): `Pr ≤ OpnOutBS.epsOutS … qa` with
every window input discharged (`hopsO` by `SWOpsO.hopsO_SE`, `hv` by `PfVS.hvOS`, `hdecO` by `SWDecO.hdecO_S`). -/
theorem jcsOpenBndOutSE (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    prH (JOvW Lq hL20 cfg hs hL U sJ0 s0 A
        ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).bind (fun a => OC.ret (id a))) ropsS)
      ≤ epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 (PfVS.hvOS cfg sJ0) qa :=
  jcsOpenBndOutW Lq hL20 cfg hhf hs hL hL64 U hU hbij hK sJ0 (PfVS.hvOS cfg sJ0) d0 o0 s0 A
    (SWDecO.hdecO_S Lq hL20 cfg) _ ropsS (hlogE_SE Lq cfg sJ0 d0 o0 nE s0 A)
    (fun G T => SWOpsO.hopsO_SE Lq hL20 R cfg hhf sJ0 d0 o0 s0 A nE G T) qa hA hq

end SE

/-! ## Non-vacuity -/

section NonVac

/-- Premises (failure control): a one-question log under the tag's node key fails `KeyOff`. Honest: the empty log
meets it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := MTag × Dig × {l : List UInt8 // l.length ≤ 64}
  premises x := x.1.node = some x.2.1 → ¬ KeyOff x.1 64 [(((some x.2.1 : Option Dig), x.2.2), x.2.1)]
  honestAccepts x := KeyOff x.1 64 []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨none, none, some zeroDig⟩, zeroDig, ⟨[], by simp⟩), fun hn h => (h _ List.mem_cons_self).2 hn.symm,
    fun _ h => by simp at h⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutW
