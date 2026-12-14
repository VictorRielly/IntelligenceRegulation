/- Whole-step parses of the recorded bind cut, including skipped decoding steps. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosBindS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatXOt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosRunS

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosBindParseJ

open ZK60 ZK60.Exec ZK60.Exec.Link
open ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
open ZK60.Lib.SegmentRun.JTower (stpOK_left)

/-- The block-shape count rule also holds for the complete 26-block prefix. -/
theorem bOk_full (cIn : ℕ) (P0 : List Op) (bs : List BSh)
    (hP0 : sqN P0 = cIn) (h26 : bs.length ≤ 26) (hb : BsJ bs) :
    BOk 156 (gsJ cIn) (pfxBs P0 bs) := by
  refine ⟨by rw [pfxBs_length, gsJ_length]; omega, fun i hi => ?_⟩
  rw [pfxBs_length] at hi
  cases bs with
  | nil => exact absurd hi (by simp)
  | cons b bs =>
    rcases i with _ | i
    · obtain ⟨h1, h2, h3, h4⟩ := hb b List.mem_cons_self
      refine ⟨?_, h2, h3, h4⟩
      show sqN (P0 ++ b.a) = _
      rw [sqN_append, h1, hP0]
      rfl
    · have hm : (b :: bs)[i + 1]'hi ∈ b :: bs := List.getElem_mem hi
      obtain ⟨h1, h2, h3, h4⟩ := hb _ hm
      refine ⟨?_, h2, h3, h4⟩
      show sqN ((b :: bs)[i + 1]'hi).a = _
      rw [h1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [gsJ_length]; simp at hi h26; omega), Option.getD_some,
        gsJ_getS cIn i (by simp at hi h26; omega)]

/-- The prefix before block zero is single-stepped; each subsequent block keeps its grouped steps. -/
def allSteps (P0 : List Op) (bs : List BSh) : List Link.Stp :=
  Link.opsStps P0 ++ bs.flatMap (BSh.stps 23)

theorem allSteps_ops (P0 : List Op) (bs : List BSh) :
    Link.stpsOps (allSteps P0 bs) = P0 ++ bs.flatMap (BSh.ops 23) := by
  rw [allSteps, Link.stpsOps_append, Link.stpsOps_opsStps, flatMap_stps_ops]

theorem pre_steps (P0 : List Op) (b : BSh) (bs : List BSh) :
    (pfxBs P0 (b :: bs)).flatMap (BSh.stps 23) = allSteps P0 (b :: bs) := by
  simp only [pfxBs, List.flatMap_cons, BSh.stps, BSh.pre, Link.opsStps_append, allSteps, List.append_assoc]

/-- Every emitted sequence of at most 26 blocks has a whole-step parse, even when some decoder steps were skipped. -/
theorem whole_ok (cIn : ℕ) (tl : List ℕ) (P0 : List Op) (bs : List BSh)
    (hP0 : sqN P0 = cIn) (h26 : bs.length ≤ 26) (hb : BsJ bs)
    (h64 : cIn + 28366 < 2 ^ 64) :
    Link.StpOK (fun c => wRunJ cIn tl (c + 0)) 0 (allSteps P0 bs) := by
  cases bs with
  | nil =>
    have h := zhJ_ok cIn P0 [] 0 zeroDig tl hP0 rfl (by decide)
      (fun _ hm => absurd hm List.not_mem_nil) h64
    change Link.StpOK _ 0 (Link.opsStps (P0 ++ jStageOps 0 zeroDig)) at h
    rw [Link.opsStps_append] at h
    simpa only [allSteps, List.flatMap_nil, List.append_nil] using stpOK_left _ 0 _ _ h
  | cons b bs =>
    have hB := bOk_full cIn P0 (b :: bs) hP0 h26 hb
    have hlt : pfxJ 23 156 (gsJ cIn) (pfxBs P0 (b :: bs)).length < 2 ^ 64 := by
      rw [pfxBs_length]
      have hp := pfxJ_le_J cIn (b :: bs).length h26
      have hm := Nat.mul_le_mul_left 1091 h26
      omega
    have h := (run_stpOK 23 156 (gsJ cIn) tl (by decide)
      (pfxBs P0 (b :: bs)) hB hlt (pfxBs P0 (b :: bs)).length (le_refl _)).1
    rw [List.take_length, pre_steps] at h
    exact h

def headSteps (b : BSh) : List Link.Stp :=
  Link.opsStps b.a ++ (Link.mStps 23 b.mo ++ (Link.opsStps b.t1 ++ [.sq b.nT]))

theorem block_split (b : BSh) : b.stps 23 = headSteps b ++ Link.opsStps b.t2 := by
  simp only [BSh.stps, headSteps, List.append_assoc, List.singleton_append]

theorem flatMap_ops_length (bs : List BSh) (h : ∀ b ∈ bs, (b.ops 23).length = 1553) :
    (bs.flatMap (BSh.ops 23)).length = 1553 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, h b List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.length_cons]
    omega

/-- The public cut either keeps an already shorter record or removes exactly the final two absorbs. -/
theorem cut_parse (cIn : ℕ) (tl : List ℕ) (P0 : List Op) (bs : List BSh) (k : ℕ)
    (hP0 : sqN P0 = cIn) (hlen0 : P0.length = 612) (hk : k < 26) (hcount : bs.length ≤ k + 1)
    (hb : BsJ bs) (hlen : ∀ b ∈ bs, (b.ops 23).length = 1553)
    (ht2 : ∀ b ∈ bs, b.t2.length = 2) (h64 : cIn + 28366 < 2 ^ 64) :
    ∃ ss : List Link.Stp, Link.stpsOps ss = (P0 ++ bs.flatMap (BSh.ops 23)).take (2163 + 1553 * k)
      ∧ Link.StpOK (fun c => wRunJ cIn tl (c + 0)) 0 ss := by
  have hok := whole_ok cIn tl P0 bs hP0 (by omega) hb h64
  have hlenAll : (P0 ++ bs.flatMap (BSh.ops 23)).length = 612 + 1553 * bs.length := by
    rw [List.length_append, hlen0, flatMap_ops_length bs hlen]
  by_cases hshort : bs.length ≤ k
  · refine ⟨allSteps P0 bs, ?_, hok⟩
    rw [List.take_of_length_le (by omega), allSteps_ops]
  · have hcountEq : bs.length = k + 1 := by omega
    cases bs using List.reverseRecOn with
    | nil => simp at hcountEq
    | append_singleton init b =>
      have hlast : b ∈ init ++ [b] := by simp
      let ss := allSteps P0 init ++ headSteps b
      have hsplit : allSteps P0 (init ++ [b]) = ss ++ Link.opsStps b.t2 := by
        simp only [allSteps, List.flatMap_append, List.flatMap_singleton, block_split, ss, List.append_assoc]
      have hss := stpOK_left _ 0 ss (Link.opsStps b.t2) (hsplit ▸ hok)
      have hOps : P0 ++ (init ++ [b]).flatMap (BSh.ops 23) = Link.stpsOps ss ++ b.t2 := by
        rw [← allSteps_ops, hsplit, Link.stpsOps_append, Link.stpsOps_opsStps]
      have hlenSS : (Link.stpsOps ss).length = 2163 + 1553 * k := by
        rw [hOps, List.length_append, ht2 b hlast] at hlenAll
        omega
      refine ⟨ss, ?_, hss⟩
      rw [hOps, ← hlenSS]
      exact (List.take_left' rfl).symm

/-! The record keeps the number of blocks actually emitted, not the loop index. -/

def BlockGood (b : BSh) : Prop := BShJ b ∧ (b.ops 23).length = 1553 ∧ b.t2.length = 2

def TraceShape (P0 : List Op) (n : ℕ) (ops : List Op) : Prop :=
  ∃ bs : List BSh, bs.length ≤ n ∧ (∀ b ∈ bs, BlockGood b) ∧ ops = P0 ++ bs.flatMap (BSh.ops 23)

def RecordShapes (P0 : List Op) (ls : List (List Op)) : Prop :=
  ∀ i l, ls[i]? = some l → TraceShape P0 (i + 1) l

theorem traceShape_mono {P0 ops : List Op} {n m : ℕ} (h : TraceShape P0 n ops) (hm : n ≤ m) :
    TraceShape P0 m ops := by
  obtain ⟨bs, hb, hg, he⟩ := h
  exact ⟨bs, hb.trans hm, hg, he⟩

theorem traceShape_snoc {P0 ops : List Op} {n : ℕ} (h : TraceShape P0 n ops) (b : BSh) (hb : BlockGood b) :
    TraceShape P0 (n + 1) (ops ++ b.ops 23) := by
  obtain ⟨bs, hn, hg, he⟩ := h
  refine ⟨bs ++ [b], by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · intro b' hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hg b' hm
    · rw [List.mem_singleton.mp hm]
      exact hb
  · rw [he, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

theorem recordShapes_snoc (P0 : List Op) (ls : List (List Op)) (ops : List Op) (n : ℕ)
    (hn : ls.length = n) (h : RecordShapes P0 ls) (hp : TraceShape P0 (n + 1) ops) :
    RecordShapes P0 (ls ++ [ops]) := by
  intro i l hi
  rcases Nat.lt_or_ge i ls.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    exact h i l hi
  · rw [List.getElem?_append_right hge] at hi
    rcases hk : i - ls.length with _ | m
    · rw [hk] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have he : i = n := by omega
      rw [he]
      exact hp
    · rw [hk] at hi
      simp at hi

open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type}

theorem spLoopF_shapes (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (bdig0 : ℕ → Dig) (o0 : JOut) (segs : List Bytes)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, ∃ bb : BSh, ((blkOC j d.1 t).run G).1 = bb.ops 23 ∧ BlockGood bb) (x : Tr × List Op) :
    ∀ n, TraceShape x.2 n ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).1.2
      ∧ ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.2.length = n
      ∧ RecordShapes x.2 ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.2
  | 0 => ⟨⟨[], le_refl 0, fun _ hm => absurd hm List.not_mem_nil, by simp [spLoopF, OC.run]⟩,
      rfl, fun _ _ hi => by simp [spLoopF, OC.run] at hi⟩
  | n + 1 => by
    obtain ⟨hs, hn, hr⟩ := spLoopF_shapes G decFC posC b blkOC bdig0 o0 segs hc x n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at hs hn hr
    unfold spStepF
    have hs' := traceShape_mono hs (Nat.le_succ n)
    have hdflt : TraceShape x.2 (n + 1) y.1.2 ∧ (y.2.2 ++ [y.1.2]).length = n + 1
        ∧ RecordShapes x.2 (y.2.2 ++ [y.1.2]) :=
      ⟨hs', by rw [List.length_append, hn]; rfl, recordShapes_snoc x.2 y.2.2 y.1.2 n hn hr hs'⟩
    rcases segs[n + 1]? with _ | raw
    · exact hdflt
    · simp only [OC.run_bind]
      rcases hd : (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact hdflt
      · dsimp only
        rw [OC.run_bind]
        obtain ⟨bb, hz, hb⟩ := hc n raw b _ d hd y.1.1
        generalize (blkOC n d.1 y.1.1).run G = z at hz
        dsimp only [OC.run]
        have hsNew : TraceShape x.2 (n + 1) (y.1.2 ++ z.1) := by
          rw [hz]
          exact traceShape_snoc hs bb hb
        exact ⟨hsNew, by rw [List.length_append, hn]; rfl,
          recordShapes_snoc x.2 y.2.2 _ n hn hr hsNew⟩

def BindRecords (cIn : ℕ) (ls : List (List Op)) : Prop :=
  ∀ i l, ls[i]? = some l → l = [] ∨ ∃ P0 : List Op,
    sqN P0 = cIn ∧ P0.length = 612 ∧ TraceShape P0 (i + 1) l

theorem vSingOCF_shapes (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (cIn : ℕ)
    (hhl : hdr.length = 8) (hhs : sqN hdr = 0)
    (hin : ∀ raw a p d, (decInC raw a p).run G = some d → (inOps d.1).length = 602 ∧ sqN (inOps d.1) = cIn)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, ∃ bb : BSh, ((blkOC j d.1 t).run G).1 = bb.ops 23 ∧ BlockGood bb) :
    BindRecords cIn
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run G).2.1 := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0
  have hdflt : BindRecords cIn (List.replicate nb []) := by
    intro i l hi
    exact Or.inl (List.eq_of_mem_replicate (List.mem_of_getElem? hi))
  rcases segs[0]? with _ | raw0
  · exact hdflt
  · simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact hdflt
    · dsimp only
      have hi := hin raw0 (st0 t0) _ d hd
      rw [OC.run_bind]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
      rw [OC.run_bind]
      have h := (spLoopF_shapes G decFC posC (st0 t0) blkOC bdig0 o0 segs hc
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).2.2
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at h
      have hrec : BindRecords cIn y.2.2 := by
        intro i l hl
        refine Or.inr ⟨_, ?_, ?_, h i l hl⟩
        · have hb : sqN (jBindOps (stmtD0 (st0 t0)) d.2.1) = 0 := rfl
          rw [sqN_append, sqN_append, hhs, hb, hi.2]
          omega
        · have hb : (jBindOps (stmtD0 (st0 t0)) d.2.1).length = 2 := rfl
          rw [List.length_append, List.length_append, hhl, hb, hi.1]
      unfold outOCF outOC
      rw [OC.run_bind]
      rcases segs[nb + 1]? with _ | raw
      · exact hrec
      · simp only [OC.run_bind]
        exact hrec

end Loop

open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT jcTermOCHT prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.B6b.TowerExec (BlockSrc BlockCfg Role FirstRungP)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)

section J

variable {L : ℕ} {PB FPj : Type}

theorem vOCJsTG_shapes (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig)
    (hdr : List Op) (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj) (o0 : JOut) (segs : List (List UInt8))
    (cIn : ℕ) (hhl : hdr.length = 8) (hhs : sqN hdr = 0)
    (hin : ∀ raw a p' d, (decIn raw a p').run G = some d →
      (inOpsJ Vi p cx0 d.1).length = 602 ∧ sqN (inOpsJ Vi p cx0 d.1) = cIn)
    (hc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → ∀ t,
      ∃ bb : BSh, ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1 = bb.ops 23 ∧ BlockGood bb) :
    BindRecords cIn ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.2.1 := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_shapes G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs cIn hhl hhs hin hc

end J

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_run firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkOC_ops jcSrcOC_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq jcBlkOC_run_src)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (jpS_slots_len jpS_shape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcCnt_sums)

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- The emitted block also exposes its two terminal closing absorbs. -/
theorem blkS_good (au : AuOC Lq) (bdig0 : ℕ → Dig) (d0 : BlockSrc × List Fp2 × List Fp2)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (tags : Role → MTag) (bc : BlockCfg)
    (F : FirstOCT Lq BlockSrc FirstRungP) (s' : ClsStmt Hdr) (G : QB Lq → Dig) (j : ℕ) (raw : List UInt8) (b p : Dig)
    (d : (Core × Option (List UInt8)) × Dig)
    (h : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s') j raw b p).run G = some d) (t : Tr) :
    ∃ bb : BSh, ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).1 = bb.ops 23
      ∧ BlockGood bb := by
  have hcount := (SBHs2.blkS_count Lq cfg sJ au bdig0 d0 hd0 tags bc F s' G j raw b p d h t).2
  rw [decFrameOCA_run] at h
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (fun k => (jpS cfg sJ k).P) _ _ _ _ (SBPar.jpS_hgt cfg sJ)
    (SBPar.jpS_noLegacy cfg sJ) j raw b p d.1 d.2 (SBPar.decodeFrameR_ref lrV2 (liftH G) (cfg.pubAt s') j raw b p d h)
  have e : prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)
      = jcBlkOC (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ) (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0)
          (fun j' fr sc t' => prj (jcTermOCHT au tags bc F (nBS cfg sJ) j' fr sc t')) j d.1 t :=
    prj_jcBlkOCT _ _ _ _ _ _ _ (fun _ _ _ _ => rfl) j d.1 t
  rw [e, jcBlkOC_run_src G _ _ _ _ _ (jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0) _
    (fun j' fr' t' => jcSrcOCs_run_eq G _ _ d0 j' fr' t')] at hcount ⊢
  obtain ⟨t0, term, hops⟩ := jcBlkOC_ops (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ)
    (jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0) (fun j' fr sc t' => prj (jcTermOCHT au tags bc F (nBS cfg sJ) j' fr sc t'))
    j d.1 t G
  have hn := jpS_slots_len cfg sJ j
  have hl := jcSrcOC_len (jpS cfg sJ) (nBS cfg sJ) d0 j d.1 t0 G (jCntA j) (jCntH j)
    (SBPar.jpS_hdefA cfg sJ j) (SBPar.jpS_hdefH cfg sJ j)
    (by rw [hsl, hn, (jcCnt_sums j).1, (jcCnt_sums j).2]; exact hd0)
  rw [hsl, hn] at hl
  have hsh := full_shape (jpS cfg sJ j).P 0 d.1.1.slots (jpS cfg sJ j).P.geom.slots hsl (fun i sp s hsp hs => by
    rw [hrd i sp hsp]
    unfold slotShape
    rw [List.getD_eq_getElem?_getD, hs]
    rfl)
  let bb := bShJ (jpS cfg sJ) j (bdig0 j) d.1 ((jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0 j d.1 t0).run G).2.1
    ((jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0 j d.1 t0).run G).2.2 term
  have hbb : ((jcBlkOC (jpS cfg sJ) (fun _ => 23) bdig0 (nBS cfg sJ)
    (jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0)
    (fun j' fr sc t' => prj (jcTermOCHT au tags bc F (nBS cfg sJ) j' fr sc t')) j d.1 t).run G).1 = bb.ops 23 := by
    dsimp only [bb]
    rw [hops, bShJ_ops]
  refine ⟨bb, hbb, ⟨⟨?_, towAb1_sq _ _ _ _, ?_, towAb2_sq _⟩, ?_, rfl⟩⟩
  · change sqN (bShJ _ _ _ _ _ _ _).a = 822
    rw [bShJ_sq, hsh.2, (jpS_shape cfg sJ j).2]
  · change List.length _ + List.length _ = 156
    rw [hl.1, hl.2, (jcCnt_sums j).1, (jcCnt_sums j).2]
  · rw [← hbb]
    exact hcount

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig
    (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

theorem vOCS_bindRecords (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    BindRecords (SWSdP.cInS cfg) ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1 :=
  vOCJsTG_shapes G (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (viDS cfg)
    (pDS cfg) rcCx0 (cfg.pubAt b.1) (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1)) (decOut b.1)
    (jpS cfg sJ) (nBS cfg sJ) d0 (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2
    (SWSdP.cInS cfg) (clsHdrOps_length _ _ _) (clsHdrOps_sqN _ _ _)
    (fun raw a p' d hd => by
      have h := SBHs2.hinS Lq cfg hL20 G b.1 raw a p' d hd
      rw [SBHs2.pDS_len] at h
      exact h)
    (fun j raw b' p' d hd t => blkS_good Lq cfg sJ _ _ d0 hd0 _ _ _ b.1 G j raw b' p' d hd t)

/-- The fixed bind cut has a well-stepped parse on every S execution. -/
theorem vOCS_cut_ok (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : Fin blocks) :
    Link.StpOK
      (fun c => WinSWf.WfS (SWSdP.cInS cfg) (SWSdP.gOS cfg) 7 69 551 (SWTwB.rsLat laterV2)
        (c + WinSWf.offS cfg.P₀.blockKey (SWSdP.cInS cfg) (SWSdP.gOS cfg) cfg.key)) 0
      (CBHdr.parseR
        (fun c => WinSWf.WfS (SWSdP.cInS cfg) (SWSdP.gOS cfg) 7 69 551 (SWTwB.rsLat laterV2)
          (c + WinSWf.offS cfg.P₀.blockKey (SWSdP.cInS cfg) (SWSdP.gOS cfg) cfg.key))
        ((((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1.getD k.1 []).take (BatTk.nBtS cfg sJ k.1))) := by
  rw [BatWR.WfS_run (SWSdP.cInS cfg) (SWSdP.gOS cfg) 7 69 551 (SWTwB.rsLat laterV2)
    cfg.P₀.blockKey cfg.key (SWDry.hkeyF R cfg sJ), SolPosBindS.bind_cut_eq cfg sJ k.1]
  have hr := vOCS_bindRecords Lq cfg sJ decOut d0 o0 hL20 hd0 b G
  rw [List.getD_eq_getElem?_getD]
  rcases hi : ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.2.1[k.1]? with _ | ops
  · exact CBHdr.parseR_ok _ _ [] (by simp [Link.stpsOps]) trivial
  · dsimp only [Option.getD_some]
    rcases hr k.1 ops hi with he | ⟨P0, hP0, hlen0, bs, hcount, hg, hops⟩
    · rw [he]
      exact CBHdr.parseR_ok _ _ [] (by simp [Link.stpsOps]) trivial
    · obtain ⟨ss, hss, hok⟩ := cut_parse (SWSdP.cInS cfg) (WinSWf.tlWS (SWSdP.gOS cfg) 7 69 551 (SWTwB.rsLat laterV2))
        P0 bs k.1 hP0 hlen0 k.2 hcount (fun b hb => (hg b hb).1)
        (fun b hb => (hg b hb).2.1) (fun b hb => (hg b hb).2.2) (BatHb.h64_S cfg)
      rw [hops]
      exact CBHdr.parseR_ok _ _ ss hss hok

/-- Replaying the final chains leaves the recorded bind cut and its parse unchanged. -/
theorem final_cut_ok (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : Fin blocks) :
    Link.StpOK
      (fun c => WinSWf.WfS (SWSdP.cInS cfg) (SWSdP.gOS cfg) 7 69 551 (SWTwB.rsLat laterV2)
        (c + WinSWf.offS cfg.P₀.blockKey (SWSdP.cInS cfg) (SWSdP.gOS cfg) cfg.key)) 0
      (CBHdr.parseR
        (fun c => WinSWf.WfS (SWSdP.cInS cfg) (SWSdP.gOS cfg) 7 69 551 (SWTwB.rsLat laterV2)
          (c + WinSWf.offS cfg.P₀.blockKey (SWSdP.cInS cfg) (SWSdP.gOS cfg) cfg.key))
        (BatTk.opBt (BatTk.nBtS cfg sJ k.1) (BatHdS.opBk k)
          ((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G))) := by
  unfold BatTk.opBt
  rw [BatXOt.opBk_vOCSE2]
  exact vOCS_cut_ok Lq cfg sJ decOut d0 o0 hL20 hd0 b G k

/-- The posted bind heads are a prefix of the actual final run listing on every execution. -/
theorem bindHeads_prefix (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : Fin blocks) :
    SolPosBindS.bindHeads Lq cfg sJ k
      ((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((RDSe2.vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G) := by
  classical
  unfold SolPosBindS.bindHeads BatTk.hdBFt BatSZ.hdBS
  split_ifs
  · unfold BatSZ.hdBHS SolPosWinJ.runHeads
    refine CBChs.heads_lp_pfx (fun _ => false) (ForestJT.KsT cfg.key cfg.P₀.blockKey) Lq cfg.key
      (Or.inl rfl) _ _ _ ?_ ?_
    · exact final_cut_ok Lq cfg sJ decOut d0 o0 hL20 hd0 nE kO nT dT dA dP b G k
    · rw [CBHdr.parseR_ops]
      exact SolPosBindS.bind_ops_prefix Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP b G k
  · exact List.nil_prefix

end AtS

section Family

open ZK60.Circuit (GF gP)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT towerDom anchorDom planDom)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (hdom : cfg.domain = JPrivacy.JDeployedConstsJ.jRunDomainBytes)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (h64 : 64 ≤ Lq) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hK : Fintype.card K = gP ^ 2) (sJ : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (hR : ShieldU1Run R)
  (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)
    (QB Lq) Dig SBHBr.OutS)
  (hhd : ∀ k, (gT k .bind).heads () = SolPosBindS.bindHeads Lq cfg sJ k)

include hhd in
/-- The bind-family head-code pin is the only producer identity needed to assemble all run-prefix fields. -/
theorem hB_final (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (RDSe2.vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom)).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((RDSe2.vOCSE2 cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS cfg.P₀.blockKey NRS
          towerDom anchorDom planDom ((AdaptDeployedJ.aProj s0 A).run G)).run G) := by
  by_cases hb : j = .bind
  · subst j
    change (gT k .bind).heads () _ <+: _
    rw [hhd, OC.run_bind]
    exact bindHeads_prefix Lq cfg sJ (DecOutS.decOutS Lq cfg) d0 o0 hL20 hd0 NRS cfg.P₀.blockKey NRS
      towerDom anchorDom planDom _ G k
  · exact SolPosRunS.hB_nonbind_final Lq cfg sJ o0 hL20 hdom h64 U hbij hK d0 s0 A hR gT hd0 h0 G k j hj hb

include hhd in
/-- The same mechanical bind-reader identity assembles every non-tower item cap on every output. -/
theorem hBi (out : SBHBr.OutS) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false) :
    (((RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k j).heads () out).flatMap
        (SolPosListS.stepsS Lq cfg).items).length ≤ NRS := by
  by_cases hb : j = .bind
  · subst j
    change (((gT k .bind).heads () out).flatMap (SolPosListS.stepsS Lq cfg).items).length ≤ NRS
    rw [hhd]
    exact SolPosBindS.bindHeads_count Lq cfg sJ k out
  · exact SolPosRunS.hBi_nonbind Lq cfg sJ o0 hL20 hdom h64 U hbij hK d0 s0 A hR gT out k j hj hb

include hhd in
/-- The run-prefix field at `vOCSE`, the current reduction consumer's exact pass. -/
theorem hB_E (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false) :
    (RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS)).run G)
      <+: SolPosWinJ.runHeads Lq cfg
        ((SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS
          ((AdaptDeployedJ.aProj s0 A).run G)).run G) := by
  have h := hB_final Lq hL20 cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR gT hhd hd0 h0 G k j hj
  simpa only [OC.run_bind, RDSe2.vOCSE2_run] using h

include hhd in
/-- The run-window item cap at the same exact extended pass. -/
theorem hBi_E (G : QB Lq → Dig) (k : Fin blocks) (j : JBW8) (hj : CBForest.onT j = false) :
    (((RedGs.gBF Lq hL20 R cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR
      (RedHk.ZhS cfg) (RedHk.sHS cfg sJ) (RedHk.eIS cfg sJ) gT k j).heads ()
      (((AdaptDeployedJ.aProj s0 A).bind
        (SWPassE.vOCSE cfg Lq sJ (DecOutS.decOutS Lq cfg) d0 o0 NRS)).run G)).flatMap
          (SolPosListS.stepsS Lq cfg).items).length ≤ NRS :=
  hBi Lq hL20 cfg hdom h64 U hbij hK sJ d0 o0 s0 A hR gT hhd _ k j hj

end Family

/-! A concrete 1-block shape exercises the cut, including its two removed closing absorbs. -/

def fixtureP0 : List Op := List.replicate 612 (Op.absorb [] [])

def fixtureBlock : BSh :=
  ⟨List.replicate 822 Op.squeeze ++ List.replicate 454 (Op.absorb [] []), Replay.ncCore.maskOpen,
    List.replicate 4 (Op.absorb [] []), 156, List.replicate 2 (Op.absorb [] [])⟩

theorem fixture_good : BlockGood fixtureBlock := by
  refine ⟨⟨?_, rfl, rfl, rfl⟩, ?_, rfl⟩
  · change sqN (List.replicate 822 Op.squeeze ++ List.replicate 454 (Op.absorb [] [])) = 822
    rw [sqN_append, sqN_replicate]
    rfl
  · simp only [BSh.ops, fixtureBlock, List.length_append, List.length_replicate, Link.stpsOps_mStps_length]

def fixtureOps : List Op := fixtureP0 ++ [fixtureBlock].flatMap (BSh.ops 23)

theorem fixture_cut : ∃ ss : List Link.Stp, Link.stpsOps ss = fixtureOps.take 2163
    ∧ Link.StpOK (fun c => wRunJ 0 [] (c + 0)) 0 ss := by
  exact cut_parse 0 [] fixtureP0 [fixtureBlock] 0 (by rfl) (by rfl) (by decide) (by decide)
    (by intro b hb; rw [List.mem_singleton.mp hb]; exact fixture_good.1)
    (by intro b hb; rw [List.mem_singleton.mp hb]; exact fixture_good.2.1)
    (by intro b hb; rw [List.mem_singleton.mp hb]; exact fixture_good.2.2) (by decide)

theorem fixture_full_length : fixtureOps.length = 2165 := by
  change (fixtureP0 ++ [fixtureBlock].flatMap (BSh.ops 23)).length = _
  simp only [List.length_append, List.flatMap_singleton, fixture_good.2.1, fixtureP0, List.length_replicate]

theorem fixture_closing_over_cap : ¬ (fixtureOps.take 2165).length ≤ 2163 := by
  rw [List.length_take, fixture_full_length]
  decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := BlockGood fixtureBlock
  honestAccepts _ := (∃ ss : List Link.Stp, Link.stpsOps ss = fixtureOps.take 2163
      ∧ Link.StpOK (fun c => wRunJ 0 [] (c + 0)) 0 ss)
    ∧ ¬ (fixtureOps.take 2165).length ≤ 2163

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fixture_good, fixture_cut, fixture_closing_over_cap⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosBindParseJ
