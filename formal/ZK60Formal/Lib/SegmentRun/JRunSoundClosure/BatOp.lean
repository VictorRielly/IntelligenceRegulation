/-
D108, the S bundle's window system (the J7 instance lane), the bind window at S, piece 4: **block `k`'s recorded
operations at S's recording pass split as the bind window's `hops`** (`BatSZ.bindHdZ_zJS`), with no cut premise.

* generic (any recording pass `VSingF.vSingOCF`, hence `VSingT.vOCJsTG`): `RecP Qb` (every recorded `JOut` is `o0`,
  or it is the operations `opsK` before the block with the block's stage absorbs and a decoded frame `fr`, and the
  block's per-block operations are `opsK` followed by a list `zo` with `Qb i fr zo`), `recP_snoc`, `recP_rep`,
  `recP_getD`, **`spLoopF_recP`**, **`vSingOCF_recP`**, **`vOCJsTG_recP`**;
* at S (`jpS`, `nBS`, the rule-`lrV2` frame decoder at ANY statement): **`blkS_ops`** (on every decoded frame S's
  projected block computation returns the stage absorbs, `jcPreOps` and `jTowerOps` with `|va| + |vh| = 156`),
  **`vOCS_ops`**: block `k`'s `JOut` at S's pass, when its header has S's length `hdrLenS k`, is
  `((opsK ++ jStageOps k d, fr.2), fr.1)` and its per-block operations are `opsK ++ (jStageOps k d ++ (jcPreOps …
  ++ jTowerOps … va vh term))` with `|va| + |vh| = 156`; **`vSJ_recS`**, **`vOCS_hops`**: the per-block operations are
  `stpsOps (vSJ pr jo) ++ stpsOps (ab ++ [.sq 156]) ++ stpsOps T` with `ab`, `T` absorb-only (`BatSO.abOnly_ab1/2`),
  at any profile `pr : JMProf J'` with `pr.S = 23` whose parameters' `P`, `srcA`, `srcH` are `jpS`'s.

Named premises (none carries a conclusion): `hL20`, `hd0`, `h0 : o0.1.1 = []` (free choices, as in `SBHs2`), the
header length `hdrLenS k` (block `k`'s acceptance's first conjunct), the profile's `S = 23` and three parameter
equations. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-entry record whose entry is `o0` with an empty per-block list
satisfies `RecP` at the predicate true of nothing (`fxOp_ok`); failure control `fxOp_bad`: a record with one entry
and no per-block list does not (the lists are index-aligned).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatOp

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN sqN_append fullSq full_shape)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkOC_ops jcSrcOC_len jcSq_stage)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcCnt_sums)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq jcBlkOC_run_src)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT jcTermOCHT prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_run firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (towAb1 towAb2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSO (towerOps_split abOnly_ab1 abOnly_ab2)
open ZK60.Lib.SegmentRun.JTower (AbOnly)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)

/-! ## 1. The paired record (generic) -/

section Rec

variable (Qb : ℕ → Core × Option (List UInt8) → List Op → Prop) (bdig0 : ℕ → Dig) (o0 : JOut)

/-- **The paired record**: index-aligned `JOut`s and per-block operations; every `JOut` is `o0`, or it is the
operations `opsK` before the block with its stage absorbs and a frame `fr`, and the per-block operations are `opsK`
followed by a list `zo` with `Qb i fr zo`. -/
def RecP (js : List JOut) (ls : List (List Op)) : Prop :=
  js.length = ls.length ∧ ∀ i jo, js[i]? = some jo → jo = o0
    ∨ ∃ (opsK zo : List Op) (fr : Core × Option (List UInt8)), Qb i fr zo
      ∧ jo = ((opsK ++ jStageOps i (bdig0 i), fr.2), fr.1) ∧ ls[i]? = some (opsK ++ zo)

theorem recP_snoc {js : List JOut} {ls : List (List Op)} (jo' : JOut) (l' : List Op) (h : RecP Qb bdig0 o0 js ls)
    (hn : jo' = o0 ∨ ∃ (opsK zo : List Op) (fr : Core × Option (List UInt8)), Qb js.length fr zo
      ∧ jo' = ((opsK ++ jStageOps js.length (bdig0 js.length), fr.2), fr.1) ∧ l' = opsK ++ zo) :
    RecP Qb bdig0 o0 (js ++ [jo']) (ls ++ [l']) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [hl], fun i jo hi => ?_⟩
  rcases Nat.lt_or_ge i js.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    rcases h i jo hi with e | ⟨opsK, zo, fr, hq, he, hls⟩
    · exact Or.inl e
    · refine Or.inr ⟨opsK, zo, fr, hq, he, ?_⟩
      rw [List.getElem?_append_left (by rw [← hl]; exact hlt), hls]
  · rw [List.getElem?_append_right hge] at hi
    rcases hk : i - js.length with _ | m
    · rw [hk] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have e : i = js.length := by omega
      subst e
      rcases hn with e | ⟨opsK, zo, fr, hq, he, hls⟩
      · exact Or.inl e
      · refine Or.inr ⟨opsK, zo, fr, hq, he, ?_⟩
        rw [List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self, hls]
        rfl
    · rw [hk] at hi
      simp at hi

theorem recP_rep (nb : ℕ) : RecP Qb bdig0 o0 (List.replicate nb o0) (List.replicate nb []) :=
  ⟨by simp, fun _ jo hi => Or.inl (List.eq_of_mem_replicate (List.mem_of_getElem? hi))⟩

theorem recP_getD {js : List JOut} {ls : List (List Op)} (h : RecP Qb bdig0 o0 js ls) (k : ℕ) :
    js.getD k o0 = o0 ∨ ∃ (opsK zo : List Op) (fr : Core × Option (List UInt8)), Qb k fr zo
      ∧ js.getD k o0 = ((opsK ++ jStageOps k (bdig0 k), fr.2), fr.1) ∧ ls.getD k [] = opsK ++ zo := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : js[k]? with _ | jo
  · exact Or.inl rfl
  · rcases h.2 k jo hi with e | ⟨opsK, zo, fr, hq, he, hls⟩
    · exact Or.inl e
    · refine Or.inr ⟨opsK, zo, fr, hq, he, ?_⟩
      rw [List.getD_eq_getElem?_getD, hls]
      rfl

end Rec

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **THROUGH THE LOOP**: when every decoded frame's block computation returns a list `zo` with `Qb j fr zo`, the loop's
`JOut`s and per-block operations satisfy `RecP Qb`. -/
theorem spLoopF_recP (G : QB L → Dig) (Qb : ℕ → Core × Option (List UInt8) → List Op → Prop)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d → ∀ t, Qb j d.1 ((blkOC j d.1 t).run G).1)
    (x : Tr × List Op) :
    ∀ n, ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1.length = n
      ∧ RecP Qb bdig0 o0 ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1
        ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.2
  | 0 => ⟨rfl, ⟨rfl, fun _ _ h => by simp [spLoopF, OC.run] at h⟩⟩
  | n + 1 => by
    obtain ⟨h2, h3⟩ := spLoopF_recP G Qb decFC posC b blkOC bdig0 o0 segs hc x n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at h2 h3
    unfold spStepF
    have hdflt : (y.2.1 ++ [o0]).length = n + 1 ∧ RecP Qb bdig0 o0 (y.2.1 ++ [o0]) (y.2.2 ++ [y.1.2]) :=
      ⟨by rw [List.length_append, h2]; rfl, recP_snoc Qb bdig0 o0 o0 _ h3 (Or.inl rfl)⟩
    rcases segs[n + 1]? with _ | raw
    · exact hdflt
    · simp only [OC.run_bind]
      rcases hd : (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact hdflt
      · dsimp only
        rw [OC.run_bind]
        have hq := hc n raw b _ d hd y.1.1
        generalize (blkOC n d.1 y.1.1).run G = z at hq
        dsimp only [OC.run]
        refine ⟨by rw [List.length_append, h2]; rfl, recP_snoc Qb bdig0 o0 _ _ h3 (Or.inr ⟨y.1.2, z.1, d.1, ?_, ?_,
          rfl⟩)⟩
        · rw [h2]
          exact hq
        · rw [h2]

/-- **The pass's paired record satisfies `RecP`.** -/
theorem vSingOCF_recP (G : QB L → Dig) (Qb : ℕ → Core × Option (List UInt8) → List Op → Prop) (domain : List UInt8)
    (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d → ∀ t, Qb j d.1 ((blkOC j d.1 t).run G).1) :
    RecP Qb bdig0 o0
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).1.1
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).2.1 := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0
  rcases segs[0]? with _ | raw0
  · exact recP_rep Qb bdig0 o0 nb
  · simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact recP_rep Qb bdig0 o0 nb
    · dsimp only
      rw [OC.run_bind]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
      rw [OC.run_bind]
      have h3 := (spLoopF_recP G Qb decFC posC (st0 t0) blkOC bdig0 o0 segs hc
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).2
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at h3
      unfold outOCF outOC
      rw [OC.run_bind]
      rcases segs[nb + 1]? with _ | raw
      · exact h3
      · simp only [OC.run_bind]
        exact h3

end Loop

section J

variable {L : ℕ} {PB FPj : Type}

/-- **`vSingOCF_recP` on J's recording pass** (`.1.1.1` its `JOut`s, `.1.2.1` its per-block operations). -/
theorem vOCJsTG_recP (G : QB L → Dig) (Qb : ℕ → Core × Option (List UInt8) → List Op → Prop) (au : AuOC L)
    (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8))
    (hc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → ∀ t,
      Qb j d.1 ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1) :
    RecP Qb V.blockDigest o0
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.1.1
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.2.1 := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_recP G Qb domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs hc

end J

/-! ## 2. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (jpS_slots_len hdrLenS_eq)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- **S's block's operations**: the stage absorbs, `jcPreOps` and `jTowerOps` at the frame's roots, with
`|va| + |vh| = 156`. -/
def QbS (bdig0 : ℕ → Dig) (j : ℕ) (fr : Core × Option (List UInt8)) (zo : List Op) : Prop :=
  ∃ (va vh : List Fp2) (term : Tr), va.length + vh.length = 156
    ∧ zo = jStageOps j (bdig0 j) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) j fr
      ++ jTowerOps fr.1.aRoot fr.1.hRoot va vh term)

/-- **On every frame S's decoder returns, S's projected block computation's operations are `QbS`'s.** -/
theorem blkS_ops (au : AuOC Lq) (bdig0 : ℕ → Dig) (d0 : BlockSrc × List Fp2 × List Fp2)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (tags : Role → MTag) (bc : BlockCfg)
    (F : FirstOCT Lq BlockSrc FirstRungP) (s' : ClsStmt Hdr) (G : QB Lq → Dig) (j : ℕ) (raw : List UInt8) (b p : Dig)
    (d : (Core × Option (List UInt8)) × Dig)
    (h : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s') j raw b p).run G = some d) (t : Tr) :
    QbS cfg sJ bdig0 j d.1 ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).1 := by
  rw [decFrameOCA_run] at h
  obtain ⟨hsl, -⟩ := jDecFrame_shape (fun k => (jpS cfg sJ k).P) _ _ _ _ (SBPar.jpS_hgt cfg sJ)
    (SBPar.jpS_noLegacy cfg sJ) j raw b p d.1 d.2 (SBPar.decodeFrameR_ref lrV2 (liftH G) (cfg.pubAt s') j raw b p d h)
  have e : prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)
      = jcBlkOC (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ) (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0)
          (fun j' fr sc t' => prj (jcTermOCHT au tags bc F (nBS cfg sJ) j' fr sc t')) j d.1 t :=
    prj_jcBlkOCT _ _ _ _ _ _ _ (fun _ _ _ _ => rfl) j d.1 t
  rw [e, jcBlkOC_run_src G _ _ _ _ _ (jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0) _
    (fun j' fr' t' => jcSrcOCs_run_eq G _ _ d0 j' fr' t')]
  obtain ⟨t0, term, hops⟩ := jcBlkOC_ops (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ)
    (jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0) (fun j' fr sc t' => prj (jcTermOCHT au tags bc F (nBS cfg sJ) j' fr sc t'))
    j d.1 t G
  have hn := jpS_slots_len cfg sJ j
  have hl := jcSrcOC_len (jpS cfg sJ) (nBS cfg sJ) d0 j d.1 t0 G (jCntA j) (jCntH j)
    (SBPar.jpS_hdefA cfg sJ j) (SBPar.jpS_hdefH cfg sJ j)
    (by rw [hsl, hn, (jcCnt_sums j).1, (jcCnt_sums j).2]; exact hd0)
  rw [hsl, hn] at hl
  refine ⟨_, _, term, ?_, hops⟩
  rw [hl.1, hl.2, (jcCnt_sums j).1, (jcCnt_sums j).2]

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **S's pass's paired record satisfies `RecP (QbS …)`.** -/
theorem vOCS_recP (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    RecP (QbS cfg sJ (cfg.pubAt b.1).blockDigest) (cfg.pubAt b.1).blockDigest o0
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.1.1 ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1 :=
  vOCJsTG_recP G (QbS cfg sJ (cfg.pubAt b.1).blockDigest) (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key
    (clsHdrOf cfg.hw b.1) (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt b.1) (decOS Lq cfg b.1)
    (decFrameOCA lrV2OC (cfg.pubAt b.1)) (decOut b.1) (jpS cfg sJ) (nBS cfg sJ) d0 (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2
    (fun j raw b' p' d hd t => blkS_ops Lq cfg sJ (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt b.1).blockDigest d0 hd0
      (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1))
      b.1 G j raw b' p' d hd t)

/-- **BLOCK `k`'S RECORDED OPERATIONS AT S**: when block `k`'s `JOut` has S's header length `hdrLenS k`, it is the
operations `opsK` before the block with its stage absorbs and a frame `fr`, and its per-block operations are `opsK`
followed by the stage absorbs, `jcPreOps` and `jTowerOps` with `|va| + |vh| = 156`. -/
theorem vOCS_ops (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (k : ℕ)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig)
    (hlen : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k) :
    ∃ (opsK : List Op) (fr : Core × Option (List UInt8)) (va vh : List Fp2) (term : Tr),
      va.length + vh.length = 156
      ∧ fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)
        = ((opsK ++ jStageOps k ((cfg.pubAt b.1).blockDigest k), fr.2), fr.1)
      ∧ ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k []
        = opsK ++ (jStageOps k ((cfg.pubAt b.1).blockDigest k) ++ (jcPreOps (jpS cfg sJ) (fun _ => 23) k fr
          ++ jTowerOps fr.1.aRoot fr.1.hRoot va vh term)) := by
  rcases recP_getD _ _ _ (vOCS_recP Lq cfg sJ decOut d0 o0 hd0 b G) k with e | ⟨opsK, zo, fr, hq, he, hls⟩
  · unfold fOutT at hlen
    rw [e, h0, hdrLenS_eq] at hlen
    simp at hlen
  · obtain ⟨va, vh, term, h156, hz⟩ := hq
    refine ⟨opsK, fr, va, vh, term, h156, he, ?_⟩
    rw [hls, hz]

/-- **`vSJ` at the recorded `JOut`**, at a profile whose parameters' `P`, `srcA`, `srcH` are `jpS`'s and `S = 23`. -/
theorem vSJ_recS {SrcC FP : Type} {J' : JParams SrcC FP} (pr : JMProf J') (k : ℕ) (hS : pr.S = 23)
    (hP : J'.P = (jpS cfg sJ k).P) (hA : J'.srcA = (jpS cfg sJ k).srcA) (hH : J'.srcH = (jpS cfg sJ k).srcH)
    (opsK : List Op) (dg : Dig) (fr : Core × Option (List UInt8)) :
    Link.stpsOps (vSJ pr ((opsK ++ jStageOps k dg, fr.2), fr.1))
      = opsK ++ (jStageOps k dg ++ jcPreOps (jpS cfg sJ) (fun _ => 23) k fr) := by
  rw [vSJ, Link.stpsOps_append, Link.stpsOps_opsStps, jAllOps, jcPreOps, hS, hP, hA, hH]
  simp only [List.append_assoc]

/-- **`hops` AT S'S PASS**: block `k`'s per-block operations are `stpsOps (vSJ pr jo) ++ stpsOps (ab ++ [.sq 156])
++ stpsOps T` at its `JOut` `jo`, with `ab`, `T` absorb-only (`BatSZ.bindHdZ_zJS`'s `hops`, `hab`, `hT` at
`wT := 156`). -/
theorem vOCS_hops (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (k : ℕ)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig)
    (hlen : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k)
    {SrcC FP : Type} {J' : JParams SrcC FP} (pr : JMProf J') (hS : pr.S = 23)
    (hP : J'.P = (jpS cfg sJ k).P) (hA : J'.srcA = (jpS cfg sJ k).srcA) (hH : J'.srcH = (jpS cfg sJ k).srcH) :
    ∃ (ab T : List Link.Stp), AbOnly ab ∧ AbOnly T
      ∧ ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k []
        = Link.stpsOps (vSJ pr (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)))
          ++ Link.stpsOps (ab ++ [.sq 156]) ++ Link.stpsOps T := by
  obtain ⟨opsK, fr, va, vh, term, h156, hjo, hls⟩ := vOCS_ops Lq cfg sJ decOut d0 o0 hd0 h0 k b G hlen
  refine ⟨Link.opsStps (towAb1 fr.1.aRoot fr.1.hRoot va vh), Link.opsStps (towAb2 term),
    abOnly_ab1 _ _ _ _, abOnly_ab2 _, ?_⟩
  rw [hls, hjo, vSJ_recS cfg sJ pr k hS hP hA hH, ← h156, towerOps_split]
  simp only [List.append_assoc]

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: a one-entry record of `o0` with an empty per-block list satisfies `RecP` (at the predicate true of
nothing). -/
theorem fxOp_ok : RecP (fun _ _ _ => False) (fun _ => zeroDig) ((([] : List Op), none), Replay.ncCore)
    [((([] : List Op), none), Replay.ncCore)] [[]] :=
  recP_rep _ _ _ 1

/-- **Failure control**: a record with one entry and no per-block list does not (the lists are index-aligned). -/
theorem fxOp_bad : ¬ RecP (fun _ _ _ => False) (fun _ => zeroDig) ((([] : List Op), none), Replay.ncCore)
    [((([] : List Op), none), Replay.ncCore)] [] := by
  rintro ⟨h, -⟩
  simp at h

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (List Op)
  premises ls := ls = [[]]
  honestAccepts ls := RecP (fun _ _ _ => False) (fun _ => zeroDig) ((([] : List Op), none), Replay.ncCore)
      [((([] : List Op), none), Replay.ncCore)] ls
    ∧ ¬ RecP (fun _ _ _ => False) (fun _ => zeroDig) ((([] : List Op), none), Replay.ncCore)
      [((([] : List Op), none), Replay.ncCore)] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[[]], rfl, fxOp_ok, fxOp_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatOp
