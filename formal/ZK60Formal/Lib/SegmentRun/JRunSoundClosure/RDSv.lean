/-
D108, the S bundle's window system (the J7 instance lane), the replay's tower values, piece 2: **the replay's tower
values are the accepting verifier's claim values at S**.

* generic: **`jcBlkOC_runT`** (when a block computation's operations number at most `2 + nB j`, no cap drops an
  operation: its output is the stage absorbs, `jcPreOps` and the tower's operations on the source part's values at the
  transcript after the stage absorbs, and its transcript is `runOps` of them); **`jcSrcOC_acc`** (on block `k`'s
  acceptance `JAccWG` at an output `out`, the source part at `out`'s frame and the transcript `runOps` of `out`'s
  header returns the acceptance's claim values: `acc.claims.a.map value` and `acc.claims.h.map value ++ [0]`);
* at S (`jpS`, `nBS`, the rule-`lrV2` frame decoder at ANY statement): `QtS` (the block's operations on the source
  part's values at the transcript it ran at, `156` values, the slot count within the cap), **`blkS_opsT`**,
  **`vOCS_recT`** (S's pass satisfies `RDTr.RecT` at `QtS` from the fresh keyed transcript), **`vOCS_accOps`**: on
  block `k`'s acceptance at its recorded output (header length `hdrLenS k`), block `k`'s per-block operations are
  `opsK ++ (jStageOps ++ (jcPreOps ++ jTowerOps … (acc.claims.a.map value) (acc.claims.h.map value ++ [0]) term))`,
  with `156` values.

Named premises (none carries a conclusion): `hL20`, `hd0`, `h0` (free choices, as in `SBHs2`), the header length (the
acceptance's first conjunct), the acceptance itself, and the verifier parameters' value equations `hP`, `hsA`, `hsH`,
`hsE` (`rfl` at S's block instances). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the trailing balance claim splits off a one-claim list (`fxSv_ok`, the
step `jcSrcOC_acc` reads); failure control `fxSv_bad`: an empty claim list has none.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDTr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDSv

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcSrcOC_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcCnt_sums)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq jcBlkOC_run_src)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT jcTermOCHT prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG JBlockAccG towerStepG jBlockVerifyG_ok)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_run firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDTr (RecT recT_getD vOCJsTG_recT)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role)

/-! ## 1. Generic -/

section Gen

variable {L : ℕ} {SrcC FP : Type}

/-- **A block computation with no operation dropped by a cap**: when its operations number at most `2 + nB j`, they
are the stage absorbs, `jcPreOps` and the tower's on the source part's values at the transcript after the stage
absorbs, and its transcript is `runOps` of them. -/
theorem jcBlkOC_runT (G : QB L → Dig) (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr)
    (hL : ((jcBlkOC J mS bdig0 nB srcOC termOC j fr t).run G).1.length ≤ 2 + nB j) :
    ∃ term : Tr, ((jcBlkOC J mS bdig0 nB srcOC termOC j fr t).run G).1
        = jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot
          ((srcOC j fr (runOps (liftH G) t (jStageOps j (bdig0 j)))).run G).2.1
          ((srcOC j fr (runOps (liftH G) t (jStageOps j (bdig0 j)))).run G).2.2 term)
      ∧ ((jcBlkOC J mS bdig0 nB srcOC termOC j fr t).run G).2
        = runOps (liftH G) t ((jcBlkOC J mS bdig0 nB srcOC termOC j fr t).run G).1 := by
  simp only [jcBlkOC, OC.run_bind, OC.run] at hL ⊢
  have hst : (jStageOps j (bdig0 j)).length ≤ 2 := le_refl _
  rw [jcOpsN_run G 2 t _ hst] at hL ⊢
  generalize (srcOC j fr (runOps (liftH G) t (jStageOps j (bdig0 j)))).run G = sc at hL ⊢
  have hpre : (jcPreOps J mS j fr).length ≤ nB j := by
    rw [List.length_append, List.length_append, show (jStageOps j (bdig0 j)).length = 2 from rfl] at hL
    omega
  rw [jcOpsN_run G (nB j) _ _ hpre] at hL ⊢
  generalize (termOC j fr sc (runOps (liftH G) (runOps (liftH G) t (jStageOps j (bdig0 j)))
    (jcPreOps J mS j fr))).run G = term at hL ⊢
  have htw : (jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term).length ≤ nB j := by
    rw [List.length_append, List.length_append, show (jStageOps j (bdig0 j)).length = 2 from rfl] at hL
    omega
  rw [jcOpsN_run G (nB j) _ _ htw]
  exact ⟨term, rfl, by rw [runOps_append, runOps_append]⟩

/-- **THE SOURCE PART RETURNS THE ACCEPTANCE'S CLAIM VALUES**: on block `k`'s acceptance `JAccWG` at an output
`((hdr, fr.2), fr.1)` (verifier parameters `Jv` with the replay's block parameters, source shapes and source
evaluation), the source part at the frame `fr` and the transcript `runOps` of `hdr` returns `acc.claims.a.map value`
and `acc.claims.h.map value ++ [0]`. -/
theorem jcSrcOC_acc (G : QB L → Dig) (J : ℕ → JParams SrcC FP) (nB : ℕ → ℕ) (d0 : SrcC × List Fp2 × List Fp2)
    (k : ℕ) {FP' : Type} (Jv : JParams SrcC FP') (hP : Jv.P = (J k).P) (hsA : Jv.srcA = (J k).srcA)
    (hsH : Jv.srcH = (J k).srcH) (hsE : Jv.srcEval = (J k).srcEval)
    (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8) (hdrLen : ℕ) (hdr : List Op)
    (fr : Core × Option (List UInt8)) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC key domain Jv k hdrLen G ((hdr, fr.2), fr.1) bga rs acc) (hsl : fr.1.slots.length ≤ nB k) :
    ((jcSrcOC J nB d0 k fr (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G).2.1
        = acc.claims.a.map Block.ZClaim.value
      ∧ ((jcSrcOC J nB d0 k fr (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G).2.2
        = acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] := by
  obtain ⟨⟨-, -, ios, t', hv⟩, hbga, t4, t5, bytes, t'', hW, -, -, -, ht⟩ := hw
  dsimp only at hv hbga hW ht
  generalize runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr = t0 at hv hbga hW ⊢
  obtain ⟨-, -, -, -, -, -, bytes', recs, accJ, accW, t4', t5', -, hsl', hW', -, ha, hh, -⟩ :=
    jBlockVerifyG_ok (liftH G) (LC (liftH G)) Jv k fr.1 fr.2 t0 ios t' hv
  -- the W16R2 slot loops agree: `acc` is the verifier's
  rw [hbga, hW'] at hW
  simp only [Except.ok.injEq, Prod.mk.injEq] at hW
  obtain ⟨-, rfl, -⟩ := hW
  -- the J slot loop at the header
  have hJS : jSlotsLoop (liftH G) Jv.P k (jBga (liftH G) Jv fr.1 t0).1.1 (jBga (liftH G) Jv fr.1 t0).1.2.1
      (jBga (liftH G) Jv fr.1 t0).1.2.2 [] 0 fr.1.slots {} [] (jHdr (liftH G) Jv fr.1 t0)
      = .ok (recs, accJ, ios, t4') := by
    unfold jBlockSlots at hsl'
    dsimp only at hsl'
    revert hsl'
    cases jSlotsLoop (liftH G) Jv.P k (jBga (liftH G) Jv fr.1 t0).1.1 (jBga (liftH G) Jv fr.1 t0).1.2.1
        (jBga (liftH G) Jv fr.1 t0).1.2.2 [] 0 fr.1.slots {} [] (jHdr (liftH G) Jv fr.1 t0) with
    | error e => intro h; cases h
    | ok r =>
      intro h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.2]
  rw [jHdr_eq, jBga_eq, hP, hsA, hsH, jRootOps, runOps_append, runOps_append] at hJS
  simp only [runOps] at hJS
  -- the replay's source part
  have e1 : (jcOpsN (L := L) 7 t0 (jRootOpsA (J k).srcA fr.1)).run G
      = runOps (liftH G) t0 (jRootOpsA (J k).srcA fr.1) :=
    jcOpsN_run G 7 _ _ (by simp [jRootOpsA, srcOps])
  have e2 : ∀ t : Tr, (jcOpsN (L := L) 6 t (jRootOpsH (J k).srcH fr.1)).run G
      = runOps (liftH G) t (jRootOpsH (J k).srcH fr.1) :=
    fun t => jcOpsN_run G 6 _ _ (by simp [jRootOpsH, srcOps])
  rw [jcSrcOC, ite_eq_left_of_eq_true _ _ (eq_true hsl)]
  simp only [OC.run_bind, e1, jcSqOC_run, e2, jcSlotsLoopOC_run, OC.run]
  erw [hJS]
  -- the source claims
  have hT := ht
  simp only [towerStepG, jSplitLast_append, Option.bind_eq_bind, Option.bind_some] at hT
  simp only [jcSrcOut, jSourceClaims, jSplitLast_append, Option.bind_eq_bind, Option.bind_some, ha, hh]
  rw [← hP, ← hsE]
  by_cases hbal : balanceOk Jv.P.logupSumClaim = true
  · cases hev : Jv.srcEval accW.claims.a accW.claims.h Jv.P.logupSumClaim with
    | none => simp [hbal, hev] at hT
    | some sc0 => simp [hbal]
  · simp [hbal] at hT

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2)

/-- S's source part's value for block `j` at frame `fr`, the block having run at transcript `t`. -/
noncomputable def scS (G : QB Lq → Dig) (bdig0 : ℕ → Dig) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    BlockSrc × List Fp2 × List Fp2 :=
  (jcSrcOC (L := Lq) (jpS cfg sJ) (nBS cfg sJ) d0 j fr (runOps (liftH G) t (jStageOps j (bdig0 j)))).run G

/-- **S's block at the transcript it ran at**: the frame's slots within the cap, `156` source values, and the stage
absorbs, `jcPreOps` and the tower's operations on those values. -/
def QtS (G : QB Lq → Dig) (bdig0 : ℕ → Dig) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (zo : List Op) :
    Prop :=
  fr.1.slots.length ≤ nBS cfg sJ j
    ∧ (scS Lq cfg sJ d0 G bdig0 j fr t).2.1.length + (scS Lq cfg sJ d0 G bdig0 j fr t).2.2.length = 156
    ∧ ∃ term : Tr, zo = jStageOps j (bdig0 j) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) j fr
      ++ jTowerOps fr.1.aRoot fr.1.hRoot (scS Lq cfg sJ d0 G bdig0 j fr t).2.1 (scS Lq cfg sJ d0 G bdig0 j fr t).2.2
        term)

/-- **On every frame S's decoder returns, S's projected block computation meets `QtS` and leaves `runOps` of its
operations.** -/
theorem blkS_opsT (au : AuOC Lq) (bdig0 : ℕ → Dig) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (tags : Role → MTag) (bc : BlockCfg) (F : FirstOCT Lq BlockSrc FirstRungP) (s' : ClsStmt Hdr) (G : QB Lq → Dig)
    (j : ℕ) (raw : List UInt8) (b p : Dig) (d : (Core × Option (List UInt8)) × Dig)
    (h : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s') j raw b p).run G = some d) (t : Tr) :
    QtS Lq cfg sJ d0 G bdig0 j d.1 t
        ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).1
      ∧ ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).2
        = runOps (liftH G) t ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).1 := by
  have hc := (SBHs2.blkS_count Lq cfg sJ au bdig0 d0 hd0 tags bc F s' G j raw b p d h t).2
  have h' := h
  rw [decFrameOCA_run] at h'
  obtain ⟨hsl, -⟩ := jDecFrame_shape (fun k => (jpS cfg sJ k).P) _ _ _ _ (SBPar.jpS_hgt cfg sJ)
    (SBPar.jpS_noLegacy cfg sJ) j raw b p d.1 d.2
    (SBPar.decodeFrameR_ref lrV2 (liftH G) (cfg.pubAt s') j raw b p d h')
  have e : prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)
      = jcBlkOC (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ) (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0)
          (fun j' fr sc t' => prj (jcTermOCHT au tags bc F (nBS cfg sJ) j' fr sc t')) j d.1 t :=
    prj_jcBlkOCT _ _ _ _ _ _ _ (fun _ _ _ _ => rfl) j d.1 t
  rw [e, jcBlkOC_run_src G _ _ _ _ _ (jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0) _
    (fun j' fr' t' => jcSrcOCs_run_eq G _ _ d0 j' fr' t')] at hc ⊢
  obtain ⟨term, h1, h2⟩ := jcBlkOC_runT G (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ)
    (jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0) _ j d.1 t (le_of_eq (by rw [hc, SBHs2.nBS_c]))
  refine ⟨⟨?_, ?_, term, h1⟩, h2⟩
  · rw [hsl, SBHs2.jpS_slots_len, SBHs2.nBS_c]
    norm_num
  · have hn := SBHs2.jpS_slots_len cfg sJ j
    have hl := jcSrcOC_len (jpS cfg sJ) (nBS cfg sJ) d0 j d.1 (runOps (liftH G) t (jStageOps j (bdig0 j))) G
      (jCntA j) (jCntH j) (SBPar.jpS_hdefA cfg sJ j) (SBPar.jpS_hdefH cfg sJ j)
      (by rw [hsl, hn, (jcCnt_sums j).1, (jcCnt_sums j).2]; exact hd0)
    rw [hsl, hn] at hl
    unfold scS
    rw [hl.1, hl.2, (jcCnt_sums j).1, (jcCnt_sums j).2]

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (o0 : JOut)

/-- **S's pass's paired record satisfies `RDTr.RecT` at `QtS`**, from the fresh keyed transcript. -/
theorem vOCS_recT (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    RecT (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (QtS Lq cfg sJ d0 G (cfg.pubAt b.1).blockDigest)
      (cfg.pubAt b.1).blockDigest o0
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.1.1 ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1 :=
  vOCJsTG_recT G (QtS Lq cfg sJ d0 G (cfg.pubAt b.1).blockDigest) (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key
    (clsHdrOf cfg.hw b.1) (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt b.1) (decOS Lq cfg b.1)
    (decFrameOCA lrV2OC (cfg.pubAt b.1)) (decOut b.1) (jpS cfg sJ) (nBS cfg sJ) d0 (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2
    (fun raw a p' d hd => le_of_eq (SBHs2.hinS Lq cfg hL20 G b.1 raw a p' d hd).1)
    (fun j raw b' p' d hd t => blkS_opsT Lq cfg sJ d0 (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt b.1).blockDigest hd0
      (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1))
      b.1 G j raw b' p' d hd t)

/-- **THE REPLAY'S TOWER VALUES ARE THE ACCEPTANCE'S**: on block `k`'s acceptance at its recorded output (header
length `hdrLenS k`), block `k`'s per-block operations are the operations `opsK` before it, its stage absorbs,
`jcPreOps` and the tower's operations on `acc.claims.a.map value` and `acc.claims.h.map value ++ [0]` (`156` values). -/
theorem vOCS_accOps (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (k : ℕ) (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig)
    (hlen : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k)
    {FP' : Type} (Jv : JParams BlockSrc FP') (hP : Jv.P = (jpS cfg sJ k).P) (hsA : Jv.srcA = (jpS cfg sJ k).srcA)
    (hsH : Jv.srcH = (jpS cfg sJ k).srcH) (hsE : Jv.srcEval = (jpS cfg sJ k).srcEval)
    (LC : (HIn → Dig) → LaterCh) (hdrLen : ℕ) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hw : JAccWG LC cfg.key cfg.domain Jv k hdrLen G (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)) bga rs
      acc) :
    ∃ (opsK : List Op) (fr : Core × Option (List UInt8)) (term : Tr),
      (acc.claims.a.map Block.ZClaim.value).length + (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]).length
        = 156
      ∧ fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)
        = ((opsK ++ jStageOps k ((cfg.pubAt b.1).blockDigest k), fr.2), fr.1)
      ∧ ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k ((cfg.pubAt b.1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
          ++ jTowerOps fr.1.aRoot fr.1.hRoot (acc.claims.a.map Block.ZClaim.value)
            (acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero]) term)) := by
  rcases recT_getD _ _ _ _ _ (vOCS_recT Lq cfg sJ d0 decOut o0 hL20 hd0 b G) k with
    e | ⟨opsK, zo, fr, ⟨hsl, h156, term, hz⟩, he, hls⟩
  · unfold fOutT at hlen
    rw [e, h0, SBHs2.hdrLenS_eq] at hlen
    simp at hlen
  · have hjo : fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)
        = ((opsK ++ jStageOps k ((cfg.pubAt b.1).blockDigest k), fr.2), fr.1) := he
    rw [hjo] at hw
    have hv := jcSrcOC_acc G (jpS cfg sJ) (nBS cfg sJ) d0 k Jv hP hsA hsH hsE LC cfg.key cfg.domain hdrLen _ fr bga
      rs acc hw hsl
    rw [runOps_append] at hv
    unfold scS at h156 hz
    refine ⟨opsK, fr, term, ?_, hjo, ?_⟩
    · rw [← hv.1, ← hv.2]
      exact h156
    · rw [hls, hz, hv.1, hv.2]

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's claim: value `0`, no parts. -/
def fxCl : Block.ZClaim := { parts := [], value := Fp2.zero }

/-- **Witness**: the trailing balance claim splits off a one-claim list (the step `jcSrcOC_acc` reads). -/
theorem fxSv_ok : splitLast ([fxCl] ++ [fxCl]) = some ([fxCl], fxCl) := jSplitLast_append _ _

/-- **Failure control**: an empty claim list has no balance claim to split off (the verifier refuses). -/
theorem fxSv_bad : splitLast ([] : List Block.ZClaim) = none := rfl

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Block.ZClaim
  premises x := x.length = 1
  honestAccepts x := splitLast (x ++ [fxCl]) = some (x, fxCl) ∧ splitLast ([] : List Block.ZClaim) = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[fxCl], rfl, jSplitLast_append _ _, fxSv_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDSv
