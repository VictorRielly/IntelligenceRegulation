/-
Profile J v2 (D109), D105's own-query route (3), step (c), ruling J7-rep1 (a) (`vOC := vOCSE2`): **OUT-C's opening
(C) at the final window prover over `vOCSE2`**.

`RDSe2.vOCSE2` is `SWPassE.vOCSE` followed by the block chains' fresh-start replays under `some kO` (`RDSe2.repL`),
with `vOCSE`'s output unchanged. `OpnOutW.jcsOpenBndOutW` bounds OUT-C's opening event at any window prover whose log
is `ApSS`'s followed by questions under keys off the stage tag's leaf and node keys (`hlogE`). Here:

* **`ApSE2`** (the run prover at `vOCSE2`), **`apSE2_run`** (its output is `ApSE`'s), **`apSE2_bind_run`**,
  **`apSE2_log`** (its log is `ApSE`'s followed by the block chains' replays);
* **`repL_keys`** (every question of `repL key nT xs` is under `key`), **`keyOff_of_key`** (questions under one key
  off the tag's leaf and node keys meet `KeyOff`);
* **`hlogE_SE2`**: `hlogE` at `(ApSE2 …).bind (ret ∘ id)`, from `SWPassE.apSE_log`, `apSE2_log`, `FarDepSJ.keySepS`
  for the run-key replay, and `hkO` (`some kO` is neither the stage tag's leaf key nor its node key) for the rest;
* **`kO_offS`**: `hkO` at S's `kO := cfg.P₀.blockKey` (S's first-opening key, `KeyTailS.pubAt_blockKey`), from the
  pinned v2 keys (`JDeployedConfigS.hkeys`), no premise;
* **`jcsOpenBndOutSE2`**: `Pr[JOvW … ((ApSE2 …).bind (ret ∘ id)) ropsS] ≤ OpnOutBS.epsOutS … qa`, every window input
  discharged (`hopsO` by `SWOpsO.hopsO_SE` through `apSE2_bind_run`, `hv` by `PfVS.hvOS`, `hdecO` by
  `SWDecO.hdecO_S`); its only premise beyond `OpnOutW.jcsOpenBndOutSE`'s is `hkO`; **`jcsOpenBndOutSE2S`** discharges
  it at `kO := cfg.P₀.blockKey`.

No premise carries a conclusion. Constant: `epsOutS` unchanged (`SideFitS3`'s `εO`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's deployed configuration (`SWTr.fxCfgS`) the first-opening key is
off the stage tag's leaf and node keys; failure control: the stage tag's own node key is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOutW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyTailS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutW (JOvW jcsOpenBndOutW repE_keys)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (repL towRecs vOCSE2 vOCSE2_run vOCSE2_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE apSE_run)

/-! ## 1. Generic: the fresh-start replays ask under their key -/

section Gen

variable {L : ℕ}

/-- **`repL key nT xs` asks only questions under `key`.** -/
theorem repL_keys (key : Option Dig) (nT : ℕ) (G : QB L → Dig) :
    ∀ (xs : List (List UInt8 × List Op)), ∀ e ∈ ((repL (L := L) key nT xs).runLog G).2, e.1.1 = key
  | [], e, he => by simp [repL, OC.runLog] at he
  | x :: xs, e, he => by
    have he' : e ∈ ((((jcNewOC (L := L) x.1 key).bind fun t => jcOpsN nT t x.2).bind fun _ =>
        repL key nT xs).runLog G).2 := he
    rw [OC.runLog_bind, OC.runLog_bind] at he'
    rcases List.mem_append.mp he' with h | h
    · rcases List.mem_append.mp h with h | h
      · exact (jcNewOC_keys (L := L) G x.1 key).1 e h
      · rw [jOpsOC_keys (L := L) G ((jcNewOC x.1 key).run G) _ e h]
        exact (jcNewOC_keys (L := L) G x.1 key).2
    · exact repL_keys key nT G xs e h

/-- **Questions under one key off the tag's leaf and node keys meet `KeyOff`.** -/
theorem keyOff_of_key (tag : MTag) (L : ℕ) (k : Option Dig) (hk : k ≠ tag.leaf ∧ k ≠ tag.node)
    (V : List (QB L × Dig)) (hV : ∀ e ∈ V, e.1.1 = k) : KeyOff tag L V :=
  fun e he => by rw [hV e he]; exact hk

end Gen

/-! ## 2. The run prover at `vOCSE2` -/

section Run

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **The run prover at `vOCSE2`** (`SWInCS.ApSS` at the final pass). -/
noncomputable abbrev ApSE2 : OC (QB Lq) Dig OutS :=
  runP (aProj s0 A) (vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP)

/-- **Its output is `ApSE`'s.** -/
theorem apSE2_run (G : QB Lq → Dig) :
    (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G = (ApSE Lq cfg sJ decOut d0 o0 nE s0 A).run G := by
  show ((aProj s0 A).bind _).run G = ((aProj s0 A).bind _).run G
  rw [OC.run_bind, OC.run_bind, vOCSE2_run]

theorem apSE2_bind_run {β' : Type} (f : OutS → β') (G : QB Lq → Dig) :
    ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (f a))).run G
      = ((ApSE Lq cfg sJ decOut d0 o0 nE s0 A).bind (fun a => OC.ret (f a))).run G := by
  rw [OC.run_bind G (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A),
    OC.run_bind G (ApSE Lq cfg sJ decOut d0 o0 nE s0 A), apSE2_run]

/-- **Its log is `ApSE`'s followed by the block chains' replays.** -/
theorem apSE2_log (G : QB Lq → Dig) :
    ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).runLog G).2
      = ((ApSE Lq cfg sJ decOut d0 o0 nE s0 A).runLog G).2
        ++ ((repL (L := Lq) (some kO) nT (towRecs dT dA dP ((ApSE Lq cfg sJ decOut d0 o0 nE s0 A).run G))).runLog
          G).2 := by
  have e : (ApSE Lq cfg sJ decOut d0 o0 nE s0 A).run G
      = (vOCSE cfg Lq sJ decOut d0 o0 nE ((aProj s0 A).run G)).run G := OC.run_bind _ _ _
  rw [e]
  show (((aProj s0 A).bind _).runLog G).2 = (((aProj s0 A).bind _).runLog G).2 ++ _
  rw [OC.runLog_bind, OC.runLog_bind, vOCSE2_log, List.append_assoc]

end Run

/-! ## 3. OUT-C's opening (C) at the final window prover -/

section SE2

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **`hlogE` at the final window prover**: `(ApSE2 …).bind (ret ∘ id)`'s log is `ApSS`'s, then the run-key replay
and the block chains' replays under `some kO`, all off the stage tag's leaf and node keys. -/
theorem hlogE_SE2 (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig)
    (nT : ℕ) (dT dA dP : List UInt8)
    (hkO : some kO ≠ cfg.P₀.stageTag.leaf ∧ some kO ≠ cfg.P₀.stageTag.node) (s0 : ClsStmt Hdr)
    (A : AdvS Hdr Lq) (G : QB Lq → Dig) :
    ∃ V, (((ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (id a))).runLog
        G).2 = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V
      ∧ KeyOff cfg.P₀.stageTag Lq V := by
  refine ⟨((repE cfg Lq nE (sOfA Lq s0 A G).verdict
      ((runP (aProj s0 A) (vOCS Lq cfg sJ0 (decOutS Lq cfg) d0 o0)).run G)).runLog G).2
    ++ ((repL (L := Lq) (some kO) nT (towRecs dT dA dP
      ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).run G))).runLog G).2, ?_, ?_⟩
  · rw [runLog_bindRet, apSE2_log, apSE_log, List.append_assoc]
  · exact OkOApp.keyOff_append cfg.P₀.stageTag Lq _ _
      (keyOff_of_sep cfg.P₀.stageTag Lq (FarDepSJ.keySepS cfg) _ (repE_keys Lq cfg nE _ _ G))
      (keyOff_of_key cfg.P₀.stageTag Lq (some kO) hkO _ (repL_keys (some kO) nT G _))

include hhf in
/-- **(C) FOR OUT-C AT THE FINAL WINDOW PROVER** (over `vOCSE2`, ruling J7-rep1 (a)): `Pr ≤ OpnOutBS.epsOutS … qa`
with every window input discharged; the only added premise is `hkO`. -/
theorem jcsOpenBndOutSE2 (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (hkO : some kO ≠ cfg.P₀.stageTag.leaf ∧ some kO ≠ cfg.P₀.stageTag.node) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    prH (JOvW Lq hL20 cfg hs hL U sJ0 s0 A
        ((ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (id a))) ropsS)
      ≤ epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 (PfVS.hvOS cfg sJ0) qa :=
  jcsOpenBndOutW Lq hL20 cfg hhf hs hL hL64 U hU hbij hK sJ0 (PfVS.hvOS cfg sJ0) d0 o0 s0 A
    (SWDecO.hdecO_S Lq hL20 cfg) _ ropsS (hlogE_SE2 Lq cfg sJ0 d0 o0 nE kO nT dT dA dP hkO s0 A)
    (fun G T => by
      rw [apSE2_bind_run]
      exact SWOpsO.hopsO_SE Lq hL20 R cfg hhf sJ0 d0 o0 s0 A nE G T) qa hA hq

/-- **`hkO` AT S**: S's first-opening key `cfg.P₀.blockKey` is off the stage tag's leaf and node keys (the pinned v2
keys), no premise. -/
theorem kO_offS (cfg' : JDeployedConfigS Hdr PB Θ R) :
    some cfg'.P₀.blockKey ≠ cfg'.P₀.stageTag.leaf ∧ some cfg'.P₀.blockKey ≠ cfg'.P₀.stageTag.node := by
  rw [cfg'.hkeys.stageTag, cfg'.hkeys.blockKey]
  exact ⟨by decide, by decide⟩

include hhf in
/-- **(C) FOR OUT-C AT S'S FINAL WINDOW PROVER** (`kO := cfg.P₀.blockKey`): no premise beyond
`OpnOutW.jcsOpenBndOutSE`'s. -/
theorem jcsOpenBndOutSE2S (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE nT : ℕ) (dT dA dP : List UInt8) (s0 : ClsStmt Hdr)
    (A : AdvS Hdr Lq) (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    prH (JOvW Lq hL20 cfg hs hL U sJ0 s0 A
        ((ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE cfg.P₀.blockKey nT dT dA dP s0 A).bind
          (fun a => OC.ret (id a))) ropsS)
      ≤ epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 (PfVS.hvOS cfg sJ0) qa :=
  jcsOpenBndOutSE2 Lq hL20 cfg hhf hs hL hL64 U hU hbij hK sJ0 d0 o0 nE cfg.P₀.blockKey nT dT dA dP (kO_offS cfg) s0
    A qa hA hq

end SE2

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises (failure control): the stage tag's own node key is not off its node key (`hkO` is load-bearing).
Honest: at S's deployed configuration the first-opening key is off the stage tag's leaf and node keys. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (fxCfgS.P₀.stageTag.node ≠ fxCfgS.P₀.stageTag.node)
  honestAccepts _ := some fxCfgS.P₀.blockKey ≠ fxCfgS.P₀.stageTag.leaf
    ∧ some fxCfgS.P₀.blockKey ≠ fxCfgS.P₀.stageTag.node

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun h => h rfl, kO_offS fxCfgS⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2
