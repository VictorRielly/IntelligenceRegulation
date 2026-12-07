/-
Profile J v2 (D109; D108), the J7 bundle at S, item 2 (ruling J7b-1 (a)): **the recording pass's replay at the generic
tower**, so that `SBGateS.jBr_of_replaysG`'s `ReplaysG` follows from facts of the block computation and the record.

* the block computation's premises at the tower `jBlockTowerG (liftH G) (LC (liftH G)) …` (twins of `BlkRep`'s and
  `BridgeH`'s): `JcLenRepG` (the cap), `JcSrcRepG`, `JcTermRepG`, `JcBlkRepG`;
* **`jcSrcRep_any`**: the source part `SrcRep.jcSrcOC` returns the stage's source claims on an accepted block stage at
  ANY block tower (the proof never reads the tower); `jcSrcRepsG` (the skip-on-error twin `SrcSkip.jcSrcOCs`);
* **`prj_jcTermTowerOCHT_gen`**, **`jcTermTowerOCHT_runG`**: at any authenticator `au` whose later chain runs as
  `LC (liftH G)` (`hLC`, a run equation of the computation), the recording terminal's value is `jTowerTermG` at
  `LC (liftH G)` and the first rung `F.fH (liftH G)`; **`jcTermRepG`** (from the cap);
* **`jcBlkRep_ofG`** (twin of `Hdr4.jcBlkRep_ofH`, `M` through `SBTrace.MaskOps`), **`jcBlkRepG_T`**: the recording
  block computation `prj ∘ blkOCJT au …` meets `JcBlkRepG`;
* the replay on a generic trace: `jcBlksOpsG`, `jcLoop_tracePG`, `jcRep_runPG`, **`jcRepOC_runHG`** (twins of
  `RepOC.jcLoop_traceP` / `jcRep_runP` / `jcRepOC_runH`);
* **`pass_replaysG`**: block `k`'s `JOut` in the recording pass `VSingT.vOCJsTG` (any authenticator, decoders and
  first rung) is the run's operations before block `k` and its frame, on every trace of the generic tower;
  **`replaysG_of_pass`**: a block prover whose value is that `JOut` meets `SBTrace.ReplaysG`.

No premise carries a conclusion: `hLC`, `hpos`, `hdi`, `hdf` are run equations of the record's computations, `hM`,
`hRs`, `hd`, `hnB` facts of J's parameters and record. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RepOC`'s (the oracle replay at the empty run answers its default and is
not bounded by `2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrace
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcSkip
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepOC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingTR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRep

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC jcRepOC jcRepOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind jcOBind_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (FirstOC jcDecTowerOC jcDecTowerOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC jcLaterChainOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermTowerOCHT jcTermOCHT jcBlkOCT prj_jcBlkOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (vSingOC vSingOC_proj projOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (vSingOCF vSingOCF_fst)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vSingOCT vSingOCT_proj vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (fOutT)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc decodeTower bindBlock context LaterGeo Batch LaterTail)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.ProtocolClassify (RtPart)

/-! ## 1. The block computation's premises at the generic tower -/

section Prem

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The block computation replays every accepted block stage at the generic tower** (`Rep4.JcBlkRepH` at
`jBlockTowerG (liftH G) (LC (liftH G))`). -/
def JcBlkRepG (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J)
      (jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) s b j tr c tr' c'),
    (blkOC j Bk.fr tr).run G
      = (jStageOps j (bdig0 j) ++ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS Bk, tr')

/-- **The cap** at the generic tower (`Base.JcLenRepH`). -/
def JcLenRepG (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (mS : ℕ → ℕ) (nB : ℕ → ℕ) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J)
      (jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) s b j tr c tr' c'),
    (jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS Bk).length ≤ nB j

/-- **The source part's premise** at the generic tower (`Hdr4.JcSrcRepH`). -/
def JcSrcRepG (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2)) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J)
      (jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) s b j tr c tr' c'),
    (srcOC j Bk.fr ((R G).absorbStage j tr)).run G = Bk.sc

/-- **The terminal part's premise** at the generic tower (`Base.JcTermRepH`). -/
def JcTermRepG (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J)
      (jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) s b j tr c tr' c'),
    (termOC j Bk.fr Bk.sc Bk.tM).run G = (jTowerTermG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G) Bk.sc.1) Bk.tM
      Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD Bk.tM

end Prem

/-! ## 2. The source part at any tower -/

section Src

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **The source part returns the stage's source claims at ANY block tower** (`SrcRep.jcSrcRep`'s proof, which never
reads the tower), given that the slot count fits the cap. -/
theorem jcSrcRep_any (G : QB L → Dig) (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2)
    (BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8))
    (s : List Bytes) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps (liftH G) J) BT s b j tr c tr' c') (hsl : Bk.fr.1.slots.length ≤ nB j) :
    (jcSrcOC J nB d0 j Bk.fr (R.absorbStage j tr)).run G = Bk.sc := by
  obtain ⟨hH, -⟩ := blockRun_slotsG (liftH G) J BT R s b j tr c tr' c' Bk
  have hA : Bk.tA = absorbSource (liftH G) (R.absorbStage j tr) labA Bk.fr.1.aRoot (J j).srcA := by
    have h1 : some (absorbSource (liftH G) (R.absorbStage j tr) labA Bk.fr.1.aRoot (J j).srcA) = some Bk.tA :=
      Bk.hA
    exact (Option.some.inj h1).symm
  have hbga : jBga (liftH G) (J j) Bk.fr.1 (R.absorbStage j tr) = (Bk.ch, Bk.tC) := by
    have hch := Bk.hch
    rw [hA] at hch
    exact congrArg Prod.swap hch
  have hch := jBga_eq (liftH G) (J j) Bk.fr.1 (R.absorbStage j tr)
  rw [hbga] at hch
  have hloop : ∃ rs, jSlotsLoop (liftH G) (J j).P j Bk.ch.1 Bk.ch.2.1 Bk.ch.2.2 [] 0 Bk.fr.1.slots {} [] Bk.tH
      = .ok (rs, Bk.acc, Bk.recs, Bk.tS) := by
    have hsl' := Bk.hslots
    simp only [jBlockSteps] at hsl'
    split at hsl'
    · rename_i rs acc ios t' heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hsl'
      obtain ⟨rfl, rfl, rfl⟩ := hsl'
      exact ⟨rs, heq⟩
    · cases hsl'
  obtain ⟨rs, hloop⟩ := hloop
  have hsc : jSourceClaims (J j) Bk.acc.claims.a (Bk.acc.claims.h ++ [(J j).P.logupSumClaim]) = some Bk.sc := by
    have h1 := Bk.hsc
    simp only [jBlockSteps] at h1
    exact h1
  have e1 : (jcOpsN (L := L) 7 (R.absorbStage j tr) (jRootOpsA (J j).srcA Bk.fr.1)).run G
      = runOps (liftH G) (R.absorbStage j tr) (jRootOpsA (J j).srcA Bk.fr.1) :=
    jcOpsN_run G 7 _ _ (by simp [jRootOpsA, srcOps])
  have hTH : Bk.tH = runOps (liftH G) ((((runOps (liftH G) (R.absorbStage j tr)
      (jRootOpsA (J j).srcA Bk.fr.1)).squeeze (liftH G)).2.squeeze (liftH G)).2.squeeze (liftH G)).2
      (jRootOpsH (J j).srcH Bk.fr.1) := by
    rw [hH, jRootOps, runOps_append, runOps_append]
    simp only [runOps]
  have e2 : ∀ t : Tr, (jcOpsN (L := L) 6 t (jRootOpsH (J j).srcH Bk.fr.1)).run G
      = runOps (liftH G) t (jRootOpsH (J j).srcH Bk.fr.1) :=
    fun t => jcOpsN_run G 6 _ _ (by simp [jRootOpsH, srcOps])
  rw [jcSrcOC, ite_eq_left_of_eq_true _ _ (eq_true hsl)]
  simp only [OC.run_bind, e1, jcSqOC_run, e2, jcSlotsLoopOC_run, OC.run]
  rw [← hTH]
  have hb : Bk.ch = (challengeFp2Of ((runOps (liftH G) (R.absorbStage j tr)
      (jRootOpsA (J j).srcA Bk.fr.1)).squeeze (liftH G)).1,
      challengeFp2Of (((runOps (liftH G) (R.absorbStage j tr)
        (jRootOpsA (J j).srcA Bk.fr.1)).squeeze (liftH G)).2.squeeze (liftH G)).1,
      challengeFp2Of ((((runOps (liftH G) (R.absorbStage j tr)
        (jRootOpsA (J j).srcA Bk.fr.1)).squeeze (liftH G)).2.squeeze (liftH G)).2.squeeze (liftH G)).1) := hch
  rw [hb] at hloop
  rw [hloop, jcSrcOut, hsc]
  rfl

/-- **`JcSrcRepG` for the skip-on-error source part `jcSrcOCs`** from the cap. -/
theorem jcSrcRepsG (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (mS : ℕ → ℕ) (nB : ℕ → ℕ) (hnB : JcLenRepG R J LC tags cfg fH mS nB)
    (d0 : SrcC × List Fp2 × List Fp2) :
    JcSrcRepG R J LC tags cfg fH (jcSrcOCs J nB d0) := by
  intro G s b j hj tr c tr' c' Bk
  have hlen := hnB G s b j hj tr c tr' c' Bk
  have hsl : Bk.fr.1.slots.length ≤ nB j := by
    have h1 := jcFullOps_length (J j).P 0 Bk.fr.1.slots
    simp only [jBlkOpsG, List.length_append] at hlen
    omega
  rw [jcSrcOCs_run_eq]
  exact jcSrcRep_any G (R G) J nB d0 _ s b j tr c tr' c' Bk hsl

end Src

/-! ## 3. The recording terminal at an authenticator whose later chain runs as `LC` -/

section Term

variable {L : ℕ} {SrcC FP : Type}

/-- **The recording terminal's projection**, at any authenticator: the v1 terminal's shape with the twin's later chain
projected. -/
theorem prj_jcTermTowerOCHT_gen (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP)
    (sc : SrcC) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    prj (jcTermTowerOCHT au tags cfg F sc outer aRoot hRoot va vh bytes)
      = jcOBind (jcDecTowerOC cfg.later (F.dec sc aRoot hRoot) bytes) fun d =>
          jcOBind (jcBindBlockOC cfg.kOpen outer aRoot hRoot va vh cfg.allowZero) fun r =>
            (jcContextOC cfg.kOpen cfg.later r.2.1).bind fun cx =>
              jcOBind (F.rep sc cx r.2.2 aRoot hRoot d.1) fun b2 =>
                prj (jcLaterChainOCT au tags cfg.nttLog cfg.later (F.w2 sc d.1) b2 d.2) := by
  simp only [jcTermTowerOCHT, prj_wOBind, prj_wBind, prj_wLift, F.repT_prj]

/-- **The recording terminal's value is `jTowerTermG` at `LC (liftH G)`** when the twin's later chain runs as `LC`. -/
theorem jcTermTowerOCHT_runG (G : QB L → Dig) (au : AuOC L) (LC : (HIn → Dig) → LaterCh)
    (hLC : ∀ (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail),
      (prj (jcLaterChainOCT au tags nttLog Gm w2Root b2 p)).run G = LC (liftH G) tags nttLog Gm w2Root b2 p)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP)
    (sc : SrcC) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (prj (jcTermTowerOCHT au tags cfg F sc outer aRoot hRoot va vh bytes)).run G
      = jTowerTermG (liftH G) (LC (liftH G)) tags cfg (F.fH (liftH G) sc) outer aRoot hRoot va vh bytes := by
  rw [prj_jcTermTowerOCHT_gen]
  unfold jTowerTermG
  rw [jcOBind_run, jcDecTowerOC_run, F.dec_fun G sc aRoot hRoot]
  cases decodeTower cfg.later ((F.fH (liftH G) sc).decode aRoot hRoot) bytes with
  | none => rfl
  | some d =>
    obtain ⟨fp, tail⟩ := d
    rw [jcOB_some]
    dsimp only
    rw [jcOBind_run, jcBindBlockOC_run]
    cases bindBlock (liftH G) cfg.kOpen outer aRoot hRoot va vh cfg.allowZero with
    | none => rfl
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      simp only [jcOB_some]
      rw [OC.run_bind, jcContextOC_run, jcOBind_run, F.rep_run]
      cases (F.fH (liftH G) sc).replay (context (liftH G) cfg.kOpen cfg.later parent) ws aRoot hRoot fp with
      | none => rfl
      | some b2 =>
        simp only [jcOB_some]
        rw [hLC, F.w2_eq]

variable {Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **THE RECORDING TERMINAL PART MEETS `JcTermRepG`** from the cap (twin of `Base.jcTermRepH`). -/
theorem jcTermRepG (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (au : AuOC L) (LC : (HIn → Dig) → LaterCh)
    (hLC : ∀ (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
      (p : LaterTail),
      (prj (jcLaterChainOCT au tags nttLog Gm w2Root b2 p)).run G = LC (liftH G) tags nttLog Gm w2Root b2 p)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (mS : ℕ → ℕ) (nB : ℕ → ℕ)
    (hnB : JcLenRepG R J LC tags cfg F.fH mS nB) :
    JcTermRepG R J LC tags cfg F.fH (fun j fr sc t => prj (jcTermOCHT au tags cfg F nB j fr sc t)) := by
  intro G s b j hj tr c tr' c' Bk
  have hlen := hnB G s b j hj tr c tr' c' Bk
  have hv : Bk.sc.2.1.length + Bk.sc.2.2.length ≤ nB j := by
    simp only [jBlkOpsG, List.length_append, jTowerOps_length] at hlen
    omega
  have hproof : Bk.fr.2 = some Bk.proof := by
    have h1 := Bk.htd
    simp only [jBlockSteps] at h1
    exact h1
  dsimp only
  rw [jcTermOCHT, ite_eq_left_of_eq_true _ _ (eq_true hv), prj_wBind, OC.run_bind, jcTermTowerOCHT_runG G au LC (hLC G), hproof,
    Option.getD_some]
  rfl

end Term

/-! ## 4. The block computation -/

section Blk

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **THE BLOCK'S COMPUTATION MEETS `JcBlkRepG`** (twin of `Hdr4.jcBlkRep_ofH`; `M` through `MaskOps`). -/
theorem jcBlkRep_ofG (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (LC : (HIn → Dig) → LaterCh) (tags : Role → MTag) (cfg : BlockCfg)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (mS : ℕ → ℕ) (hM : MaskOps J mS)
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hd : ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G)))
        s b j tr c tr' c'),
      ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J j).P i).2.2)
    (nB : ℕ → ℕ) (hnB : JcLenRepG R J LC tags cfg fH mS nB)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (hsrc : JcSrcRepG R J LC tags cfg fH srcOC)
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (hterm : JcTermRepG R J LC tags cfg fH termOC) :
    JcBlkRepG R J LC tags cfg fH mS bdig0 (jcBlkOC J mS bdig0 nB srcOC termOC) := by
  intro G s b j hj tr c tr' c' Bk
  have hst : (R G).absorbStage j tr = runOps (liftH G) tr (jStageOps j (bdig0 j)) := by
    rw [hRs G]
    exact jStageAbsC_ops (liftH G) bdig0 j tr
  have hops := blockRun_opsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS hM (R G) s b j tr c tr' c' Bk
    (hd G s b j tr c tr' c' Bk)
  have htM := jc_tMG (liftH G) J mS hM _ (R G) s b j tr c tr' c' Bk (hd G s b j tr c tr' c' Bk)
  have hsplit := jcBlkOps_splitG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS Bk
  have hlen := hnB G s b j hj tr c tr' c' Bk
  rw [hsplit, List.length_append] at hlen
  have hle1 : (jcPreOps J mS j Bk.fr).length ≤ nB j := by omega
  have hle2 : (jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 ((jTowerTermG (liftH G) (LC (liftH G)) tags
      cfg (fH (liftH G) Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD Bk.tM)).length
      ≤ nB j := by
    omega
  have e1 : (jcOpsN (L := L) 2 tr (jStageOps j (bdig0 j))).run G = (R G).absorbStage j tr := by
    rw [jcOpsN_run G 2 tr _ (by simp [jStageOps]), hst]
  have e3 : (jcOpsN (L := L) (nB j) ((R G).absorbStage j tr) (jcPreOps J mS j Bk.fr)).run G = Bk.tM := by
    rw [jcOpsN_run G (nB j) _ _ hle1, htM]
  have e5 : (jcOpsN (L := L) (nB j) Bk.tM (jTowerOps Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.sc.2.1 Bk.sc.2.2
      ((jTowerTermG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G) Bk.sc.1) Bk.tM Bk.fr.1.aRoot Bk.fr.1.hRoot
        Bk.sc.2.1 Bk.sc.2.2 Bk.proof).getD Bk.tM))).run G = tr' := by
    rw [jcOpsN_run G (nB j) _ _ hle2]
    refine Eq.trans ?_ hops.symm
    rw [hsplit, runOps_append, ← htM]
  simp only [jcBlkOC, OC.run_bind, e1, hsrc G s b j hj tr c tr' c' Bk, e3, hterm G s b j hj tr c tr' c' Bk, e5, OC.run]
  rw [hsplit]

/-- **THE RECORDING BLOCK COMPUTATION MEETS `JcBlkRepG`**: `prj ∘ blkOCJT au …` (any authenticator whose later chain
runs as `LC`, any recording first rung `F`), from the cap and J's mask, stage and slot-degree facts. -/
theorem jcBlkRepG_T {Bytes' InSeg' OutSeg' Blk' WideClaims' JointProof' : Type}
    (R : (QB L → Dig) → RunSteps (jSig BlockSrc Bytes' InSeg' OutSeg' Blk' WideClaims' JointProof'))
    (J : ℕ → JParams BlockSrc FP) (au : AuOC L) (LC : (HIn → Dig) → LaterCh)
    (hLC : ∀ (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
      (p : LaterTail),
      (prj (jcLaterChainOCT au tags nttLog Gm w2Root b2 p)).run G = LC (liftH G) tags nttLog Gm w2Root b2 p)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP) (hM : MaskOps J (fun _ => 23))
    (bdig0 : ℕ → Dig) (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hd : ∀ (G : QB L → Dig) (s : List Bytes') (b : Dig) (j : ℕ) (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
      (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTowerG (liftH G) (LC (liftH G)) tags cfg
        (F.fH (liftH G))) s b j tr c tr' c'),
      ∀ i, i < Bk.fr.1.slots.length → 1 ≤ (slotShape (J j).P i).2.2)
    (nB : ℕ → ℕ) (hnB : JcLenRepG R J LC tags cfg F.fH (fun _ => 23) nB) (d0 : BlockSrc × List Fp2 × List Fp2) :
    JcBlkRepG R J LC tags cfg F.fH (fun _ => 23) bdig0
      (fun j fr t => prj (blkOCJT au J bdig0 nB d0 tags cfg F j fr t)) := by
  have e : (fun j fr t => prj (blkOCJT au J bdig0 nB d0 tags cfg F j fr t))
      = jcBlkOC J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0)
          (fun j fr sc t => prj (jcTermOCHT au tags cfg F nB j fr sc t)) := by
    funext j fr t
    exact prj_jcBlkOCT J _ bdig0 nB _ _ _ (fun _ _ _ _ => rfl) j fr t
  rw [e]
  exact jcBlkRep_ofG R J LC tags cfg F.fH (fun _ => 23) hM bdig0 hRs hd nB hnB _
    (jcSrcRepsG R J LC tags cfg F.fH (fun _ => 23) nB hnB d0) _
    (jcTermRepG R J au LC hLC tags cfg F (fun _ => 23) nB hnB)

end Blk

/-! ## 5. The replay on a trace of the generic tower -/

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- The run's operations of blocks `0, …, n − 1` on a trace of the generic tower. -/
def jcBlksOpsG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (n : ℕ) : List Op :=
  (List.range n).flatMap fun j =>
    if hj : j < ZK60.J.blocks then
      jStageOps j (Rt.bdig G j) ++ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj)
    else []

/-- **The block loop on a trace of the generic tower** (twin of `RepOC.jcLoop_traceP`). -/
theorem jcLoop_tracePG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) {G : QB L → Dig}
    (hbd : Rt.bdig G = bdig0) (pos0 st0 : Tr → Dig) (hst : (R G).state = st0) (hpos : (R G).pos = pos0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepG R J LC tags cfg fH mS bdig0 blkOC)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (ops0 : List Op) :
    ∀ n, n ≤ ZK60.J.blocks →
      (jcLoop decF pos0 (st0 T.tr0) blkOC (segs G) ((T.st 0).1, ops0) n).run G
        = ((T.st n).1, ops0 ++ jcBlksOpsG Rt mS T n)
  | 0, _ => by simp [jcLoop, OC.run, jcBlksOpsG]
  | n + 1, hn => by
    have hn' : n < ZK60.J.blocks := hn
    have ih := jcLoop_tracePG Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T ops0 n (Nat.le_of_lt hn')
    have hraw := (T.blk n hn').hraw
    have hdec : decF n (T.blk n hn').raw (st0 T.tr0) (pos0 (T.st n).1)
        = some ((T.blk n hn').fr, (T.blk n hn').fin) := by
      rw [← hst, ← hpos, ← hdf]
      exact (T.blk n hn').hdec
    rw [jcLoop, OC.run_bind, ih]
    dsimp only
    rw [hraw]
    dsimp only
    rw [hdec]
    dsimp only
    rw [OC.run_bind, hblk G (segs G) _ n hn' _ _ _ _ (T.blk n hn')]
    simp only [OC.run, jcBlksOpsG, List.range_succ, List.flatMap_append, List.flatMap_singleton, hn', ↓reduceDIte,
      List.append_assoc, hbd]

/-- **The replay meets `hrep` on a trace of the generic tower** (twin of `RepOC.jcRep_runP`). -/
theorem jcRep_runPG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (G : QB L → Dig) (stmtD0 : Dig → Dig)
    (hsd : Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig) (hbd : Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig)
    (hst : (R G).state = st0) (hpos : (R G).pos = pos0) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : (R G).decodeIn = decIn0) (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepG R J LC tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k (segs G)).run G
      = ((preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1) := by
  have h0 : (jOpsOC (Tr.newKeyed (liftH G) domain key) Rt.hdr).run G = T.tr0 := by
    rw [jOpsOC_run]
    exact (Rt.hstart G T.tr0 T.htr0).symm
  have hdin := T.hdecIn
  rw [hdi, hst, hpos] at hdin
  obtain ⟨e1, hlen, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  have hbind := Rt.hbind G ((R G).state T.tr0) T.root T.tr0
  rw [hsd, hst] at hbind
  have h1 : (jcOpsN (2 + Rt.inLen) T.tr0 (jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg)).run G
      = (T.st 0).1 := by
    rw [jcOpsN_run]
    · rw [T.hst0, runOps_append, ← hbind, ← hst, ← e1]
    · rw [List.length_append, hlen]
      simp [jBindOps]
  have hl := jcLoop_tracePG Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T
    (Rt.hdr ++ jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg) k (Nat.le_of_lt hk)
  have hraw := (T.blk k hk).hraw
  have hdec : decF k (T.blk k hk).raw (st0 T.tr0) (pos0 (T.st k).1) = some ((T.blk k hk).fr, (T.blk k hk).fin) := by
    rw [← hst, ← hpos, ← hdf]
    exact (T.blk k hk).hdec
  rw [jcRep, OC.run_bind, jcNewOC_run, OC.run_bind, h0]
  dsimp only
  rw [T.hraw0]
  dsimp only
  rw [hdin]
  dsimp only
  rw [OC.run_bind, h1, OC.run_bind, hl]
  dsimp only
  rw [hraw]
  dsimp only
  rw [hdec]
  simp only [OC.run, preOpsG, jcBlksOpsG, hsd, hst, hbd, List.append_assoc]

/-- **THE ORACLE REPLAY MEETS `hrep` ON EVERY TRACE OF THE GENERIC TOWER** (twin of `RepOC.jcRepOC_runH`). -/
theorem jcRepOC_runHG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (G : QB L → Dig) (stmtD0 : Dig → Dig)
    (hsd : Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig) (hbd : Rt.bdig G = bdig0) (st0 : Tr → Dig)
    (hst : (R G).state = st0) (posC : Tr → OC (QB L) Dig Dig) (hpos : (R G).pos = fun t => (posC t).run G)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (hdi : (R G).decodeIn = fun r b s => (decInC r b s).run G)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (hdf : (R G).decodeFrame = fun j r b p => (decFC j r b p).run G)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepG R J LC tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    (jcRepOC domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 k (segs G)).run G
      = ((preOpsG Rt mS T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1) := by
  rw [jcRepOC_run]
  exact jcRep_runPG Rt mS G stmtD0 hsd bdig0 hbd st0 _ hst hpos _ hdi _ hdf blkOC hblk o0 T k hk

end Trace

/-! ## 6. The recording pass replays the run -/

section Pass

variable {L : ℕ} {PB FP OutSeg Blk WideClaims JointProof : Type} {Vi : IncV} {p : RtPart}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig BlockSrc (List UInt8) (JInSeg Vi p) OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (BlockSrc × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams BlockSrc FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {l : ℕ} {segs : (QB L → Dig) → List (List UInt8)}

/-- **BLOCK `k`'s `JOut` IN THE RECORDING PASS IS THE RUN'S REPLAY** on every trace at `G` of the generic tower, at any
authenticator `au`, decoders and recording first rung `F`: the run's operations before block `k` (its stage operations
appended) and block `k`'s frame. Premises: the record's run equations at `G` and `JcBlkRepG` of the pass's block
computation. -/
theorem pass_replaysG (Rt : JRt key domain L E R I) (G : QB L → Dig) (au : AuOC L) (cx0 : IncCtx)
    (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (F : FirstOCT L BlockSrc FP) (o0 : JOut)
    (hinOps : Rt.inOps = inOpsJ Vi p cx0) (hinLen : Rt.inLen = (jIncPart p).len)
    (hsd : Rt.stmtD G = V.stmtDigest) (hbd : Rt.bdig G = V.blockDigest) (hst : (R G).state = Tr.state)
    (hpos : (R G).pos = fun t => (posOC t).run G) (hdi : (R G).decodeIn = fun r b s => (decIn r b s).run G)
    (hdf : (R G).decodeFrame = fun j r b q => (decF j r b q).run G)
    (hblk : JcBlkRepG R J LC tags cfg F.fH (fun _ => 23) V.blockDigest
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)))
    (T : JTraceG E R I JT J LC tags cfg F.fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    fOutT o0 k ((vOCJsTG au domain key Rt.hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (segs G)).run G)
      = ((preOpsG Rt (fun _ => 23) T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1) := by
  have h1 : ((vOCJsTG au domain key Rt.hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (segs G)).run G).1
      = (vSingOCF domain key Rt.hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC
          decIn decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 ZK60.J.blocks decOut
          (segs G)).run G := by
    have h := congrArg (fun A => OC.run G A) (vSingOCT_proj (L := L) decF posOC
      (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      (segs G) domain key Rt.hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn ZK60.J.blocks decOut)
    rw [OC.run_bind] at h
    exact h
  have hr := jcRepOC_runHG Rt (fun _ => 23) G V.stmtDigest hsd V.blockDigest hbd Tr.state hst posOC hpos decIn hdi
    decF hdf _ hblk o0 T k hk
  rw [hinOps, hinLen] at hr
  unfold fOutT
  rw [h1, vSingOCF_fst]
  exact (vSingOC_proj G domain key Rt.hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state
    posOC decIn decF _ o0 ZK60.J.blocks decOut (segs G) k hk).trans hr

/-- **`ReplaysG` from the pass**: a block prover whose value at `G` is block `k`'s `JOut` of the recording pass
replays the run at `G` (`SBTrace.ReplaysG`, the premise of `SBGateS.jBr_of_replaysG`). -/
theorem replaysG_of_pass (Rt : JRt key domain L E R I) (G : QB L → Dig) (au : AuOC L) (cx0 : IncCtx)
    (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (F : FirstOCT L BlockSrc FP) (o0 : JOut)
    (hinOps : Rt.inOps = inOpsJ Vi p cx0) (hinLen : Rt.inLen = (jIncPart p).len)
    (hsd : Rt.stmtD G = V.stmtDigest) (hbd : Rt.bdig G = V.blockDigest) (hst : (R G).state = Tr.state)
    (hpos : (R G).pos = fun t => (posOC t).run G) (hdi : (R G).decodeIn = fun r b s => (decIn r b s).run G)
    (hdf : (R G).decodeFrame = fun j r b q => (decF j r b q).run G)
    (hblk : JcBlkRepG R J LC tags cfg F.fH (fun _ => 23) V.blockDigest
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)))
    (T : JTraceG E R I JT J LC tags cfg F.fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) (A : OC (QB L) Dig JOut)
    (hA : A.run G
      = fOutT o0 k ((vOCJsTG au domain key Rt.hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 (segs G)).run G)) :
    ReplaysG Rt (fun _ => 23) A G T k hk := by
  unfold ReplaysG
  rw [hA]
  exact pass_replaysG Rt G au cx0 V decIn decF decOut nB d0 F o0 hinOps hinLen hsd hbd hst hpos hdi hdf hblk T k hk

end Pass

/-! ## 7. Non-vacuity -/

/-- The component's non-vacuity: `RepOC`'s (the oracle replay at the empty run answers its default and is not bounded
by `2`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRep
