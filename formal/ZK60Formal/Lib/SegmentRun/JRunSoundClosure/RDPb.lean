/-
D108, the S bundle's window system (the J7 instance lane), the hposN choice, item 3 part 2: **`hfit` FOR THE RUN RECORD
AT EVERY ORACLE** (`RepSRoot`'s `hfit`: every item of the run record fits `Lq` and none is rekey-shaped, at the rekey
predicate `fun _ => false`).

* **`rtPart_fitD`** (generic): a run part's operations fit `Lq ≥ 2^20` when its part before `M` fits and every vector
  it absorbs (`M`'s two, the three openings' group and proximity vectors) has at most `2^15` words. No acceptance is
  used: the bounds come from the decoders' shapes.
* **`rdCloses_vec`**, **`decodeStage_vec`**: every close `decodeStage` returns has the vector length of its geometry's
  `Dim` (`Block.rdHiding_ok`); **`headD_vec`**: the run's endpoint opening `closes.headD ozk0` then has vectors of at
  most `2^15` words whenever every close `Dim` has.
* **`spLoopF_fitP`**, **`vSingOCF_fitP`**, **`vOCJsTG_fitP`** (generic, every oracle): when the header, the
  `bind_root` absorbs, every decoded IN-C segment's operations and every decoded frame's block computation satisfy a
  predicate, so does every operation of the pass's record.
* AT S: **`inS_fit`** (IN-C: the shaped segment's core, `icsDS`'s slot bounds, the endpoint close of `gIn` at
  `shdP_epDim`, `HcanS`'s decode path), **`blkS_fit`** (every decoded frame: `jDecFrame_core`, `jPkR_geomL`,
  `jPkR_maskVec`, the source values' `111`/`45`), **`outS_fit`** (every value of S's OUT-C decoder: the decoded core's
  shape at `gOut`, `rc_outcBounds`, no close), **`vOCS_fit`**, **`opsE_fitS`**, and **`hfit_SR`**: AT S, EVERY INPUT
  AND ORACLE, every item of the extended record `SWPassE.opsE` (the run chain's operations at `vOCSE` / `vOCSE2`)
  satisfies `NIt.Fits (fun _ => false) Lq (.std key it)` at every key.

Named premises (none carries a conclusion): `hL20 : 2^20 ≤ Lq`, `hL64 : Lq < 2^64`, `hd0` (the default source's
lengths, met by `SBHs2.d0F`), `hhf` (the header words fit; met at S's pinned header by `FarDepSJ.hhf_of_pinS`). No
probability bound; the constant does not move. NO FINDING: `hfit` holds at every adversarial oracle.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `Lq = 2^20` the `bind_root` absorbs fit; failure control: an absorb
of `2^20` data bytes does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDPa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HcanS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatGd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDPb

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN stpsOps stpsOps_append mStps_fit pcsStps_fit)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role NIt)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT prj_jcBlkOCT jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)

/-! ## 1. A run part's operations fit (generic) -/

section Part

/-- **A RUN PART'S OPERATIONS FIT** `Lq ≥ 2^20` when its part before `M` fits and every absorbed vector has at most
`2^15` words. -/
theorem rtPart_fitD (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (p : RtPart) (d : RtData) (hpre : ∀ op ∈ d.pre, op.len ≤ Lq)
    (hmq : d.mo.q.length ≤ 2 ^ 15) (hmp : d.mo.prox.length ≤ 2 ^ 15)
    (hvA : ∀ v ∈ d.aO.groupVecs, v.length ≤ 2 ^ 15) (hpA : d.aO.proxVec.length ≤ 2 ^ 15)
    (hvH : ∀ v ∈ d.hO.groupVecs, v.length ≤ 2 ^ 15) (hpH : d.hO.proxVec.length ≤ 2 ^ 15)
    (hvX : ∀ v ∈ d.xO.groupVecs, v.length ≤ 2 ^ 15) (hpX : d.xO.proxVec.length ≤ 2 ^ 15) :
    ∀ op ∈ stpsOps (rtPartStps p d), op.len ≤ Lq := by
  intro op hop
  rw [rtPartStps_ops] at hop
  rcases List.mem_append.mp hop with h | h
  · exact hpre op h
  · rw [stpsOps_append, stpsOps_append, stpsOps_append] at h
    rcases List.mem_append.mp h with h1 | h1
    · exact mStps_fit p.S d.mo hmq hmp Lq hL20 op h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact pcsStps_fit _ _ d.aO hvA hpA Lq hL20 op h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact pcsStps_fit _ _ d.hO hvH hpH Lq hL20 op h3
        · exact pcsStps_fit _ _ d.xO hvX hpX Lq hL20 op h3

/-- **Every opening `rdCloses` accepts has its `Dim`'s vector length.** -/
theorem rdCloses_vec : ∀ (cs : List (Block.Dim × ℕ × ℕ)) (os : List Block.OpeningZk) (bs rest : List UInt8),
    rdCloses cs bs = .ok (os, rest) → ∀ o ∈ os, ∃ c ∈ cs,
      (∀ v ∈ o.groupVecs, v.length = c.1.vec) ∧ o.proxVec.length = c.1.vec
  | [], os, bs, rest, h => by
    have h' : Block.Rd.ret ([] : List Block.OpeningZk) bs = .ok (os, rest) := h
    obtain ⟨e1, -⟩ := Block.Rd.ret_ok h'
    rw [e1]
    intro o ho
    exact absurd ho List.not_mem_nil
  | c :: cs, os, bs, rest, h => by
    have h' : Block.Rd.bnd (Block.rdHiding c.1 c.2.1 c.2.2)
        (fun o => Block.Rd.bnd (rdCloses cs) fun os => Block.Rd.ret (o :: os)) bs = .ok (os, rest) := h
    obtain ⟨o, m1, e1, e2⟩ := Block.Rd.bnd_ok h'
    obtain ⟨os', m2, e3, e4⟩ := Block.Rd.bnd_ok e2
    obtain ⟨e5, -⟩ := Block.Rd.ret_ok e4
    rw [e5]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hh := Block.rdHiding_ok e1
      exact ⟨c, List.mem_cons_self, hh.2.2.2.1, hh.2.2.2.2.1⟩
    · obtain ⟨c', hc', hv⟩ := rdCloses_vec cs os' m1 m2 e3 x hx
      exact ⟨c', List.mem_cons_of_mem _ hc', hv⟩

/-- **Every close of a segment `decodeStage` accepts has its geometry's vector length.** -/
theorem decodeStage_vec {s : StageGeom} {bnd st : Dig} {bytes : List UInt8} {seg : StageSeg} {e : Dig}
    (h : decodeStage s bnd st bytes = .ok (seg, e)) : ∀ z ∈ seg.closes, ∃ c ∈ s.closes,
      (∀ v ∈ z.groupVecs, v.length = c.1.vec) ∧ z.proxVec.length = c.1.vec := by
  unfold decodeStage at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i r rest hr
      split at h
      · cases h
      · cases h
        unfold rdStageBody at hr
        obtain ⟨u, m1, e1, e2⟩ := Block.Rd.bnd_ok hr
        obtain ⟨br, m2, e3, e4⟩ := Block.Rd.bnd_ok e2
        obtain ⟨c, m3, e5, e6⟩ := Block.Rd.bnd_ok e4
        obtain ⟨cl, m4, e7, e8⟩ := Block.Rd.bnd_ok e6
        obtain ⟨e', m5, e9, e10⟩ := Block.Rd.bnd_ok e8
        obtain ⟨hce, -⟩ := Block.Rd.ret_ok e10
        cases hce
        exact rdCloses_vec _ cl m3 m4 e7

/-- **The endpoint opening `closes.headD ozk0` has vectors of at most `2^15` words** when every close has its `Dim`'s
vector length and every `Dim` has at most `2^15`. -/
theorem headD_vec (cs : List (Block.Dim × ℕ × ℕ)) (os : List Block.OpeningZk)
    (h : ∀ o ∈ os, ∃ c ∈ cs, (∀ v ∈ o.groupVecs, v.length = c.1.vec) ∧ o.proxVec.length = c.1.vec)
    (hcs : ∀ c ∈ cs, c.1.vec ≤ 2 ^ 15) :
    (∀ v ∈ (os.headD IncV.ozk0).groupVecs, v.length ≤ 2 ^ 15) ∧ (os.headD IncV.ozk0).proxVec.length ≤ 2 ^ 15 := by
  cases os with
  | nil => exact ⟨fun v hv => by simp [IncV.ozk0] at hv, by simp [IncV.ozk0]⟩
  | cons o os =>
    obtain ⟨c, hc, hv, hp⟩ := h o List.mem_cons_self
    have hb := hcs c hc
    refine ⟨fun v hv' => ?_, ?_⟩
    · have hv'' : v ∈ o.groupVecs := hv'
      rw [hv v hv'']
      exact hb
    · show o.proxVec.length ≤ 2 ^ 15
      rw [hp]
      exact hb

end Part

/-! ## 2. The pass's record satisfies a predicate (generic, every oracle) -/

section Gen

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **THROUGH THE TWIN LOOP**: every operation of the loop's record satisfies `Pop` when the start's do and every
decoded frame's block computation returns operations satisfying `Pop`. -/
theorem spLoopF_fitP (G : QB L → Dig) (Pop : Op → Prop)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d → ∀ t, ∀ op ∈ ((blkOC j d.1 t).run G).1, Pop op)
    (x : Tr × List Op) (hx : ∀ op ∈ x.2, Pop op) :
    ∀ n, ∀ op ∈ ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).1.2, Pop op
  | 0 => hx
  | n + 1 => by
    have ih := spLoopF_fitP G Pop decFC posC b blkOC bdig0 o0 segs hc x hx n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at ih
    unfold spStepF
    rcases segs[n + 1]? with _ | raw
    · exact ih
    · simp only [OC.run_bind]
      rcases hd : (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact ih
      · dsimp only
        rw [OC.run_bind]
        have hz := hc n raw b _ d hd y.1.1
        generalize (blkOC n d.1 y.1.1).run G = z at hz
        dsimp only [OC.run]
        intro op hop
        rcases List.mem_append.mp hop with h | h
        · exact ih op h
        · exact hz op h

/-- **THE PASS'S RECORD SATISFIES `Pop`**, at every oracle, when the header, the `bind_root` absorbs, every decoded IN-C
segment's operations and every decoded frame's block computation do. -/
theorem vSingOCF_fitP (G : QB L → Dig) (Pop : Op → Prop) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (hhdr : ∀ op ∈ hdr, Pop op) (hbind : ∀ a r, ∀ op ∈ jBindOps a r, Pop op)
    (hin : ∀ raw a p d, (decInC raw a p).run G = some d → ∀ op ∈ inOps d.1, Pop op)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d → ∀ t, ∀ op ∈ ((blkOC j d.1 t).run G).1, Pop op) :
    ∀ op ∈ ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
      G).2.2, Pop op := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0
  rcases segs[0]? with _ | raw0
  · exact fun op hop => absurd hop List.not_mem_nil
  · simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact fun op hop => absurd hop List.not_mem_nil
    · have his := hin raw0 (st0 t0) _ d hd
      dsimp only
      rw [OC.run_bind]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
      rw [OC.run_bind]
      have hx : ∀ op ∈ (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1).2, Pop op := by
        intro op hop
        rcases List.mem_append.mp hop with h | h
        · rcases List.mem_append.mp h with h' | h'
          · exact hhdr op h'
          · exact hbind _ _ op h'
        · exact his op h
      have hl := spLoopF_fitP G Pop decFC posC (st0 t0) blkOC bdig0 o0 segs hc _ hx nb
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at hl
      unfold outOCF
      rw [OC.run_bind]
      exact hl

end Gen

section J

variable {L : ℕ} {PB FPj : Type}

/-- **`vSingOCF_fitP` on J's recording pass** `VSingT.vOCJsTG`. -/
theorem vOCJsTG_fitP (G : QB L → Dig) (Pop : Op → Prop) (au : AuOC L) (domain : List UInt8) (key : Option Dig)
    (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8))
    (hhdr : ∀ op ∈ hdr, Pop op) (hbind : ∀ a r, ∀ op ∈ jBindOps a r, Pop op)
    (hin : ∀ raw a p' d, (decIn raw a p').run G = some d → ∀ op ∈ inOpsJ Vi p cx0 d.1, Pop op)
    (hc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → ∀ t,
      ∀ op ∈ ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1, Pop op) :
    ∀ op ∈ ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.2.2,
      Pop op := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_fitP G Pop domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs hhdr hbind hin hc

end J

/-! ## 3. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandOutR)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_run firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (gOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ (decInJS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HcanS (shapeIn_some_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_dec_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (outcOpsS opsE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDOc (vOCS_outDec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkOC_ops jcSrcOC_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcCnt_sums)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq jcBlkOC_run_src)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (jpS_slots_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatGd (noRk)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- `M`'s vector length at every stage geometry built by `mGeom`: `1,024 ≤ 2^15`. -/
theorem maskVec_le : Block.W16R2.maskVec ≤ 2 ^ 15 := by
  unfold Block.W16R2.maskVec
  norm_num

/-- The stage `Dim`'s vector length: `2^12 + 256 ≤ 2^15`. -/
theorem stgVec_le : shdP_stgDim.vec ≤ 2 ^ 15 := by
  show 2 ^ 12 + 256 ≤ 2 ^ 15
  norm_num

/-- The input endpoint `Dim`'s vector length: `2^8 + 256 ≤ 2^15`. -/
theorem epVec_le : shdP_epDim.vec ≤ 2 ^ 15 := by
  show 2 ^ 8 + 256 ≤ 2 ^ 15
  norm_num

/-- **IN-C'S OPERATIONS FIT, ON EVERY SEGMENT S'S DECODER RETURNS**, at every statement and oracle. -/
theorem inS_fit (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (s : ClsStmt Hdr) :
    ∀ raw a p' (d : JInSeg (viDS cfg) (pDS cfg) × Dig × Dig), (decOS Lq cfg s raw a p').run G = some d →
      ∀ op ∈ inOpsJ (viDS cfg) (pDS cfg) rcCx0 d.1, op.len ≤ Lq := by
  intro raw a p' d h
  have hsh := d.1.2.1
  have hcl : ∀ z ∈ d.1.1.closes, ∃ c ∈ (gIn (cfg.pubAt s)).closes,
      (∀ v ∈ z.groupVecs, v.length = c.1.vec) ∧ z.proxVec.length = c.1.vec := by
    unfold decOS at h
    rw [decInJS_run] at h
    have hok := shapeIn_some_ok _ _ _ d h
    unfold ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun.decodeInstalledJInR at hok
    obtain ⟨plain, hp⟩ := decodeJointIn_stage _ _ _ _ _ _ _ _ _ _ _ _ _ hok
    exact decodeStage_vec hp
  have hcs : ∀ c ∈ (gIn (cfg.pubAt s)).closes, c.1.vec ≤ 2 ^ 15 := by
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact epVec_le
  obtain ⟨hvX, hpX⟩ := headD_vec _ _ hcl hcs
  have hA := hsh.2.2.2.2.2.2.1 _ List.mem_cons_self
  have hH := hsh.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hbv : (viDS cfg).geom.blk.vec ≤ 2 ^ 15 := stgVec_le
  have hmv : (viDS cfg).geom.maskVec ≤ 2 ^ 15 := maskVec_le
  have I := icsDS hL20 cfg s
  refine rtPart_fitD Lq hL20 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hvX hpX
  · exact (rt_stagePre Lq hL20 ((viDS cfg).bp rcCx0) d.1.1.core (incHeadDraws (viDS cfg).pub)
      (jIncFrameOps (viDS cfg)) hsh (I.hgt ()) (fun j hj => (I.hgeomL () rcCx0 j hj).2)
      (jIncFrameOps_fit (viDS cfg) Lq hL20)).2.2
  · show d.1.1.core.maskOpen.q.length ≤ 2 ^ 15
    rw [hsh.2.2.1]
    exact hmv
  · show d.1.1.core.maskOpen.prox.length ≤ 2 ^ 15
    rw [hsh.2.2.2.1]
    exact hmv
  · intro v hv
    rw [hA.2.1 v hv]
    exact hbv
  · show d.1.1.core.aOpen.proxVec.length ≤ 2 ^ 15
    rw [hA.1]
    exact hbv
  · intro v hv
    rw [hH.2.1 v hv]
    exact hbv
  · show d.1.1.core.hOpen.proxVec.length ≤ 2 ^ 15
    rw [hH.1]
    exact hbv

/-- **OUT-C'S OPERATIONS FIT, ON EVERY VALUE S'S OUT-C DECODER RETURNS**, at every statement and oracle (the decoded
core's shape at `gOut`; OUT-C has no close). -/
theorem outS_fit (hL20 : 2 ^ 20 ≤ Lq) (G : QB Lq → Dig) (s : ClsStmt Hdr) (raw : List UInt8) (bnd p : Dig)
    (y : StageSeg × OutWire.DecodedOutAttachment × Dig) (h : (decOutS Lq cfg s raw bnd p).run G = some y) :
    ∀ op ∈ outcOpsS cfg s.verdict (some y), op.len ≤ Lq := by
  rw [decOutS_run] at h
  have hx : OutWire.decodeJointOut (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo
      (expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag (gOut (cfg.pubAt s))) bnd p raw = .ok y := by
    cases hx : OutWire.decodeJointOut (gOut (cfg.pubAt s)) OutWire.shield3bOutJointGeo
        (expandOutR lrV2 (liftH G) (cfg.pubAt s).maskTag (gOut (cfg.pubAt s))) bnd p raw with
    | error e =>
      rw [hx] at h
      simp [Except.toOption] at h
    | ok r =>
      rw [hx] at h
      simp only [Except.toOption, Option.some.injEq] at h
      rw [h]
  obtain ⟨plain, hplain, -, -⟩ := OutWire.decodeJointOut_spec _ _ _ _ _ _ y.1 y.2.1 y.2.2 hx
  have hsh := (jcspo_dec_shape (s := gOut (cfg.pubAt s)) rfl hplain).2
  have hcl := decodeStage_vec hplain
  have hcs : ∀ c ∈ (gOut (cfg.pubAt s)).closes, c.1.vec ≤ 2 ^ 15 := fun c hc =>
    absurd (show c ∈ ([] : List (Block.Dim × ℕ × ℕ)) from hc) List.not_mem_nil
  obtain ⟨hvX, hpX⟩ := headD_vec _ _ hcl hcs
  have hA := hsh.2.2.2.2.2.2.1 _ List.mem_cons_self
  have hH := hsh.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hbv : (gOut (cfg.pubAt s)).g.blk.vec ≤ 2 ^ 15 := stgVec_le
  have hmv : (gOut (cfg.pubAt s)).g.maskVec ≤ 2 ^ 15 := maskVec_le
  have h400 : 400 ≤ Lq := le_trans (by norm_num) hL20
  show ∀ op ∈ stpsOps (rtPartStps (jIncPart (pOS cfg)) (rtOutcData (voS cfg s.verdict) y.1)), op.len ≤ Lq
  refine rtPart_fitD Lq hL20 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hvX hpX
  · exact (rt_stagePre Lq hL20 (voS cfg s.verdict).bp y.1.core 2
      (rtOutcFrame (voS cfg s.verdict).stageIndex (voS cfg s.verdict).pub.wDigest) hsh
      (rc_outcGeom_gt _) (fun k hk => by
        obtain ⟨-, h2, h3⟩ := rc_outcBounds (voS cfg s.verdict) k hk
        exact ⟨by omega, by omega⟩)
      (rtOutcFrame_fit _ _ Lq hL20)).2.2
  · show y.1.core.maskOpen.q.length ≤ 2 ^ 15
    rw [hsh.2.2.1]
    exact hmv
  · show y.1.core.maskOpen.prox.length ≤ 2 ^ 15
    rw [hsh.2.2.2.1]
    exact hmv
  · intro v hv
    rw [hA.2.1 v hv]
    exact hbv
  · show y.1.core.aOpen.proxVec.length ≤ 2 ^ 15
    rw [hA.1]
    exact hbv
  · intro v hv
    rw [hH.2.1 v hv]
    exact hbv
  · show y.1.core.hOpen.proxVec.length ≤ 2 ^ 15
    rw [hH.1]
    exact hbv

/-- The `pb-run-*` absorbs fit. -/
theorem stage_fit (hL20 : 2 ^ 20 ≤ Lq) (j : ℕ) (d : Dig) : ∀ op ∈ jStageOps j d, op.len ≤ Lq := by
  intro op hop
  simp only [jStageOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl
  · simp only [Op.len, length_le64, ZK60.ProtocolClassify.labRunStage, List.length_cons, List.length_nil]
    omega
  · simp only [Op.len, List.Vector.toList_length, ZK60.ProtocolClassify.labRunBlock, List.length_cons,
      List.length_nil]
    omega

/-- The `bind_root` absorbs fit. -/
theorem bind_fit (hL20 : 2 ^ 20 ≤ Lq) (a r : Dig) : ∀ op ∈ jBindOps a r, op.len ≤ Lq := by
  intro op hop
  simp only [jBindOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl
  · simp only [Op.len, List.Vector.toList_length, labJStmt, List.length_cons, List.length_nil]
    omega
  · simp only [Op.len, List.Vector.toList_length, labJRoot, List.length_cons, List.length_nil]
    omega

/-- **EVERY DECODED FRAME'S BLOCK COMPUTATION FITS**: on every frame S's decoder (`decFrameOCA lrV2OC` at ANY statement
`s'`) returns, at every oracle and transcript, every operation of S's projected block computation fits `Lq`. -/
theorem blkS_fit (hL20 : 2 ^ 20 ≤ Lq) (au : AuOC Lq) (bdig0 : ℕ → Dig) (d0 : BlockSrc × List Fp2 × List Fp2)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (tags : Role → MTag) (bc : BlockCfg)
    (F : FirstOCT Lq BlockSrc FirstRungP) (s' : ClsStmt Hdr) (G : QB Lq → Dig) (j : ℕ) (raw : List UInt8) (b p : Dig)
    (d : (Core × Option (List UInt8)) × Dig)
    (h : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s') j raw b p).run G = some d) (t : Tr) :
    ∀ op ∈ ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).1, op.len ≤ Lq := by
  rw [decFrameOCA_run] at h
  have href := SBPar.decodeFrameR_ref lrV2 (liftH G) (cfg.pubAt s') j raw b p d h
  obtain ⟨hsl, -⟩ := jDecFrame_shape (fun k => (jpS cfg sJ k).P) _ _ _ _ (SBPar.jpS_hgt cfg sJ)
    (SBPar.jpS_noLegacy cfg sJ) j raw b p d.1 d.2 href
  have hcs := jDecFrame_core (fun k => (jpS cfg sJ k).P) _ _ _ _ (SBPar.jpS_hgt cfg sJ)
    (SBPar.jpS_noLegacy cfg sJ) j raw b p d.1 d.2 href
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
  rw [hsl, hn, (jcCnt_sums j).1, (jcCnt_sums j).2] at hl
  have h400 : 400 ≤ Lq := le_trans (by norm_num) hL20
  have hmv : (jpS cfg sJ j).P.geom.maskVec ≤ 2 ^ 15 := by
    rw [SBPar.jpS_P]
    exact SBPar.jPkR_maskVec lrV2 _ _ _ _ _ j
  rw [hops]
  intro op hop
  rcases List.mem_append.mp hop with h1 | h1
  · exact stage_fit Lq hL20 j _ op h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · unfold jcPreOps at h2
      rcases List.mem_append.mp h2 with h3 | h3
      · rcases List.mem_append.mp h3 with h4 | h4
        · exact jRootOps_fit _ _ _ Lq hL20 op h4
        · exact ZK60.Exec.Link.slots_fit (jpS cfg sJ j).P ([], d.1.1) Lq (by omega) (by simp) hcs
            (SBPar.jpS_hgt cfg sJ j) (fun i hi => by
              rw [SBPar.jpS_P] at hi ⊢
              exact SBPar.jPkR_geomL lrV2 _ _ _ _ _ Lq hL20 j i hi) op (List.mem_append_right _ h4)
      · exact mStps_fit 23 _ (by rw [hcs.2.2.1]; exact hmv) (by rw [hcs.2.2.2.1]; exact hmv) Lq hL20 op h3
    · exact jTowerOps_fit _ _ _ _ term Lq hL20 (by rw [hl.1]; norm_num) (by rw [hl.2]; norm_num) op h2

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

include hhf in
/-- **S's pass's run record fits `Lq`**, at every input and oracle. -/
theorem vOCS_fit (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ∀ op ∈ ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.2, op.len ≤ Lq :=
  vOCJsTG_fitP G (fun op => op.len ≤ Lq) (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (clsHdrOf cfg.hw b.1)
    (viDS cfg) (pDS cfg) rcCx0 (cfg.pubAt b.1) (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1)) (decOut b.1)
    (jpS cfg sJ) (nBS cfg sJ) d0 (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2
    (clsHdrOps_fit (cfg.hw b.1.hdr) b.1.inRoot b.1.verdict Lq (hhf b.1))
    (bind_fit Lq hL20)
    (inS_fit Lq cfg hL20 G b.1)
    (fun j raw b' p' d hd t => blkS_fit Lq cfg sJ hL20 (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt b.1).blockDigest d0
      hd0 (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1))
      b.1 G j raw b' p' d hd t)

include hhf in
/-- **THE EXTENDED RECORD FITS `Lq`, AT S, EVERY INPUT AND ORACLE**: the run record, then OUT-C's operations. -/
theorem opsE_fitS (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ∀ op ∈ opsE cfg b.1.verdict ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G), op.len ≤ Lq := by
  have hq := vOCS_outDec Lq cfg sJ (decOutS Lq cfg) d0 o0 b G
  have hr := vOCS_fit Lq cfg sJ (decOutS Lq cfg) d0 o0 hhf hL20 hd0 b G
  unfold opsE
  generalize (vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G = out at hq hr
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · exact hr op h
  · generalize out.1.1.2 = od at hq h
    rcases od with _ | y
    · exact absurd h List.not_mem_nil
    · obtain ⟨raw, bnd, p, hy⟩ := hq y rfl
      exact outS_fit Lq cfg hL20 G b.1 raw bnd p y hy op h

include hhf in
/-- **`hfit` AT S, EVERY INPUT AND ORACLE**: every item of the extended record (the run chain's operations at `vOCSE` /
`vOCSE2`) fits `Lq` and is not rekey-shaped at `fun _ => false`, at every key. -/
theorem hfit_SR (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (key : Option Dig) (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ∀ t ∈ opItems 0 (opsE cfg b.1.verdict ((vOCS Lq cfg sJ (decOutS Lq cfg) d0 o0 b).run G)),
      (NIt.std key t).Fits (fun _ => false) Lq := by
  intro t ht
  obtain ⟨h2, h3⟩ := opItems_fit Lq hL64 0 _ (opsE_fitS Lq cfg sJ d0 o0 hhf hL20 hd0 b G) t ht
  exact ⟨h2, h3, noRk t⟩

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Honest: at `Lq = 2^20` the `bind_root` absorbs fit. Failure control: an absorb of `2^20` data bytes does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 2 ^ 20 ≤ Lq
  honestAccepts Lq := (∀ op ∈ jBindOps zeroDig zeroDig, op.len ≤ Lq)
    ∧ ¬ (Op.absorb [] (List.replicate (2 ^ 20) (0 : UInt8))).len ≤ Lq

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_refl (2 ^ 20 : ℕ) : 2 ^ 20 ≤ (2 ^ 20 : ℕ)),
    bind_fit (2 ^ 20) (le_refl _) zeroDig zeroDig, by
    simp only [Op.len, List.length_nil, List.length_replicate]
    omega⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDPb
