/-
D108, the S bundle's window system (the J7 instance lane), the bind window at S, piece 3: **THE HEADER FORM AT S'S
RECORDING PASS** (`hbh`'s and `FstBatS`'s header premises): block `k`'s recorded header is `CBHdrJ.hdrJ P0 bs k d`
with `k` earlier blocks `bs` of J's fixed shape `CBHdrJ.BsJ`.

* generic (any recording pass `VSingF.vSingOCF`, hence `VSingT.vOCJsTG`): `HdF` (a header `hdrJ P0 bs i d` with
  `sqN P0 = s0`, at most `i` blocks of J's shape), **`spLoopF_hdF`** (through the loop the operations are `P0` followed
  by whole blocks of J's shape, and every recorded header satisfies `HdF`), **`vSingOCF_hdF`**, **`vOCJsTG_hdF`**;
  **`vOCJsTG_eq`** (J's pass is `vSingOCT` at `TwTerm.jcBlkOCT`, so `RunPassJ.pass_blk` applies);
  **`hdF_exact`**: a header satisfying `HdF` at block `k` with `s0 + 1091·k` squeezes has EXACTLY `k` earlier blocks;
* at S (`jpS` = `jPkR lrV2` parameters, `nBS`, the rule-`lrV2` frame decoder `decFrameOCA lrV2OC` at ANY statement):
  **`blkS_bSh`** (S's twin of `CBHdrJ.jcInstS_bSh`: on every decoded frame the projected block computation returns
  the operations of a block of J's shape: `822` single squeezes, `M` on the frame's mask opening, the bind's `156`
  draws, absorbs), **`vOCS_hdF`** (S's pass `SBHBr.vOCS` records `HdF` at `s0 = inSq`), **`vOCS_hdr`**: block `k`'s
  recorded header at S, when it has S's header length `hdrLenS k`, IS `hdrJ P0 bs k (blockDigest k)` with
  `sqN P0 = inSq`, `|bs| = k`, `BsJ bs`.

Named premises (none carries a conclusion): `hL20 : 2^20 ≤ Lq`; `hd0` (the default source value's lengths `111` /
`45`, a free choice met by `SBHs2.d0F`); `h0 : o0.1.1 = []` (a free choice, as in `SBDc`, `SBHs2`); the header length
`hdrLenS k` (the first conjunct of block `k`'s acceptance `JBlockAccG`). No probability bound; the constant does not
move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the header of block `0` with no earlier block and an empty run prefix
satisfies `HdF` at `s0 = 0` (`fxHdF_ok`); failure control `fxHdF_bad`: at block `1` with `1091` squeezes required, the
same header (no earlier block) does not have the squeeze count `hdF_exact` reads, so the count is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatHd

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (sqN sqN_append fullSq full_shape)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcBlkOC_ops jcSrcOC_len jcSq_stage)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo (jcCnt_sums)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_run_eq jcBlkOC_run_src)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vOCJsTG vSingOCT vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT jcBlkOCT jcTermOCHT prj_jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_run firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs (RecJ recJ_nil recJ_snoc recJ_rep recJ_getD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (BSh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (BShJ BsJ hdrJ bShJ bShJ_ops bShJ_sq towAb1_sq towAb2_sq
  flatMap_sq_J)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)

/-! ## 1. The header form through the recording pass (generic) -/

section Gen

/-- **A header of J's form**: `hdrJ P0 bs i d` with `sqN P0 = s0` and at most `i` earlier blocks of J's shape. -/
def HdF (s0 : ℕ) (bdig0 : ℕ → Dig) (i : ℕ) (jo : JOut) : Prop :=
  ∃ (P0 : List Op) (bs : List BSh), sqN P0 = s0 ∧ bs.length ≤ i ∧ BsJ bs ∧ jo.1.1 = hdrJ P0 bs i (bdig0 i)

theorem bsJ_snoc (bs : List BSh) (b : BSh) (h : BsJ bs) (hb : BShJ b) : BsJ (bs ++ [b]) := by
  intro b' hb'
  rcases List.mem_append.1 hb' with h1 | h1
  · exact h b' h1
  · rw [List.mem_singleton] at h1
    rw [h1]
    exact hb

/-- **EXACTLY `k` EARLIER BLOCKS**: a header satisfying `HdF` at block `k` with `s0 + 1091·k` squeezes has `k` earlier
blocks. -/
theorem hdF_exact (s0 : ℕ) (bdig0 : ℕ → Dig) (k : ℕ) (jo : JOut) (h : HdF s0 bdig0 k jo)
    (hsq : sqN jo.1.1 = s0 + k * 1091) :
    ∃ (P0 : List Op) (bs : List BSh), sqN P0 = s0 ∧ bs.length = k ∧ BsJ bs ∧ jo.1.1 = hdrJ P0 bs k (bdig0 k) := by
  obtain ⟨P0, bs, hP0, -, hb, he⟩ := h
  refine ⟨P0, bs, hP0, ?_, hb, he⟩
  rw [he, hdrJ, sqN_append, sqN_append, flatMap_sq_J bs hb, jcSq_stage, hP0] at hsq
  omega

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **THE LOOP'S HEADER FORM**: when every decoded frame's block computation returns the operations of a block of
J's shape, the operations after `n` blocks are the start `x.2` followed by at most `n` such blocks, one output per
block, and every recorded header satisfies `HdF` at `s0 = sqN x.2`. -/
theorem spLoopF_hdF (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, ∃ bb : BSh, ((blkOC j d.1 t).run G).1 = bb.ops 23 ∧ BShJ bb)
    (x : Tr × List Op) :
    ∀ n, (∃ bs : List BSh, bs.length ≤ n ∧ BsJ bs
        ∧ ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).1.2 = x.2 ++ bs.flatMap (BSh.ops 23))
      ∧ ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1.length = n
      ∧ RecJ (HdF (sqN x.2) bdig0) o0 ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1
  | 0 => ⟨⟨[], le_refl 0, fun _ h => absurd h List.not_mem_nil, by simp [spLoopF, OC.run]⟩, rfl, recJ_nil⟩
  | n + 1 => by
    obtain ⟨⟨bs, hm, hb, he⟩, h2, h3⟩ := spLoopF_hdF G decFC posC b blkOC bdig0 o0 segs hc x n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at he h2 h3
    unfold spStepF
    have hdflt : (∃ bs' : List BSh, bs'.length ≤ n + 1 ∧ BsJ bs' ∧ y.1.2 = x.2 ++ bs'.flatMap (BSh.ops 23))
        ∧ (y.2.1 ++ [o0]).length = n + 1 ∧ RecJ (HdF (sqN x.2) bdig0) o0 (y.2.1 ++ [o0]) :=
      ⟨⟨bs, by omega, hb, he⟩, by rw [List.length_append, h2]; rfl, recJ_snoc o0 h3 (Or.inl rfl)⟩
    rcases segs[n + 1]? with _ | raw
    · exact hdflt
    · simp only [OC.run_bind]
      rcases hd : (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact hdflt
      · dsimp only
        rw [OC.run_bind]
        obtain ⟨bb, hz, hbb⟩ := hc n raw b _ d hd y.1.1
        generalize (blkOC n d.1 y.1.1).run G = z at hz
        dsimp only [OC.run]
        refine ⟨⟨bs ++ [bb], by rw [List.length_append]; simp; omega, bsJ_snoc bs bb hb hbb, ?_⟩,
          by rw [List.length_append, h2]; rfl, recJ_snoc _ h3 (Or.inr ?_)⟩
        · rw [he, hz, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        · refine ⟨x.2, bs, rfl, by omega, hb, ?_⟩
          show y.1.2 ++ jStageOps n (bdig0 n) = _
          rw [he, h2]
          rfl

/-- **The pass's record satisfies `HdF`** at `s0 = sqN hdr + inSq` (the run header, `bind_root` and IN-C). -/
theorem vSingOCF_hdF (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (inSq : ℕ)
    (hin : ∀ raw a p d, (decInC raw a p).run G = some d → sqN (inOps d.1) = inSq)
    (hc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d →
      ∀ t, ∃ bb : BSh, ((blkOC j d.1 t).run G).1 = bb.ops 23 ∧ BShJ bb) :
    RecJ (HdF (sqN hdr + inSq) bdig0) o0
      ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
        G).1.1 := by
  unfold vSingOCF inPre
  simp only [OC.run_bind]
  generalize (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G = t0
  rcases segs[0]? with _ | raw0
  · exact recJ_rep nb
  · simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G with _ | d
    · exact recJ_rep nb
    · have his := hin raw0 (st0 t0) _ d hd
      dsimp only
      rw [OC.run_bind]
      generalize (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = t1
      rw [OC.run_bind]
      have hbs : sqN (jBindOps (stmtD0 (st0 t0)) d.2.1) = 0 := rfl
      have hs0 : sqN (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) = sqN hdr + inSq := by
        rw [sqN_append, sqN_append, hbs, his, Nat.add_zero]
      have h3 := (spLoopF_hdF G decFC posC (st0 t0) blkOC bdig0 o0 segs hc
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).2.2
      dsimp only at h3
      rw [hs0] at h3
      generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs
        (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y at h3
      unfold outOCF outOC
      rw [OC.run_bind]
      rcases segs[nb + 1]? with _ | raw
      · exact h3
      · simp only [OC.run_bind]
        exact h3

end Gen

/-! ## 2. On J's recording pass (generic in the authenticator and the decoders) -/

section J

variable {L : ℕ} {PB FPj : Type}

/-- **J's recording pass IS `vSingOCT` at `TwTerm.jcBlkOCT`** (with `mS := fun _ => 23`, the source part
`jcSrcOCs J nB d0`, the terminal part `jcTermOCHT au tags cfg F nB`), so `RunPassJ.pass_blk` (generic in `J`, the
source and terminal parts) applies to it unchanged. -/
theorem vOCJsTG_eq (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) :
    vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs
      = vSingOCT domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (jcBlkOCT J (fun _ => 23) V.blockDigest nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB)) o0 blocks
          decOut segs :=
  rfl

/-- **`vSingOCF_hdF` on J's recording pass** `VSingT.vOCJsTG` (through `VSingT.vSingOCT_proj`). -/
theorem vOCJsTG_hdF (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (inSq : ℕ)
    (hin : ∀ raw a p' d, (decIn raw a p').run G = some d → sqN (inOpsJ Vi p cx0 d.1) = inSq)
    (hc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → ∀ t,
      ∃ bb : BSh, ((prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j d.1 t)).run G).1 = bb.ops 23 ∧ BShJ bb) :
    RecJ (HdF (sqN hdr + inSq) V.blockDigest) o0
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.1.1 := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_hdF G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs inSq hin hc

end J

/-! ## 3. At S -/

section AtS

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (jpS_slots_len jpS_shape hdrLenS_eq vOCS_hsq hinS)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- **S'S TWIN OF `CBHdrJ.jcInstS_bSh`**: on every frame S's decoder (`decFrameOCA lrV2OC` at ANY statement `s'`)
returns, at every oracle and transcript, S's projected block computation (parameters `jpS` = `jPkR lrV2`, cap `nBS`)
returns the operations of a block of J's shape (`822` single squeezes, `156` draws, absorbs), with `M` on the frame's
mask opening. -/
theorem blkS_bSh (au : AuOC Lq) (bdig0 : ℕ → Dig) (d0 : BlockSrc × List Fp2 × List Fp2)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (tags : Role → MTag) (bc : BlockCfg)
    (F : FirstOCT Lq BlockSrc FirstRungP) (s' : ClsStmt Hdr) (G : QB Lq → Dig) (j : ℕ) (raw : List UInt8) (b p : Dig)
    (d : (Core × Option (List UInt8)) × Dig)
    (h : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s') j raw b p).run G = some d) (t : Tr) :
    ∃ bb : BSh, ((prj (blkOCJT au (jpS cfg sJ) bdig0 (nBS cfg sJ) d0 tags bc F j d.1 t)).run G).1 = bb.ops 23
      ∧ BShJ bb ∧ bb.mo = d.1.1.maskOpen := by
  rw [decFrameOCA_run] at h
  obtain ⟨hsl, hrd⟩ := jDecFrame_shape (fun k => (jpS cfg sJ k).P) _ _ _ _ (SBPar.jpS_hgt cfg sJ)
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
  have hsh := full_shape (jpS cfg sJ j).P 0 d.1.1.slots (jpS cfg sJ j).P.geom.slots hsl (fun i sp s hsp hs => by
    rw [hrd i sp hsp]
    unfold slotShape
    rw [List.getD_eq_getElem?_getD, hs]
    rfl)
  refine ⟨bShJ (jpS cfg sJ) j (bdig0 j) d.1 ((jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0 j d.1 t0).run G).2.1
    ((jcSrcOC (jpS cfg sJ) (nBS cfg sJ) d0 j d.1 t0).run G).2.2 term, ?_,
    ⟨?_, towAb1_sq _ _ _ _, ?_, towAb2_sq _⟩, rfl⟩
  · rw [hops, bShJ_ops]
  · rw [bShJ_sq, hsh.2, (jpS_shape cfg sJ j).2]
  · show List.length _ + List.length _ = 156
    rw [hl.1, hl.2, (jcCnt_sums j).1, (jcCnt_sums j).2]

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **S's pass records `HdF`** at `s0 = inSq` (IN-C's squeezes; the run header has none), at every input and oracle. -/
theorem vOCS_hdF (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    RecJ (HdF (jIncPart (pDS cfg)).sq (cfg.pubAt b.1).blockDigest) o0 ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.1.1 := by
  have h := vOCJsTG_hdF G (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (viDS cfg)
    (pDS cfg) rcCx0 (cfg.pubAt b.1) (decOS Lq cfg b.1) (decFrameOCA lrV2OC (cfg.pubAt b.1)) (decOut b.1)
    (jpS cfg sJ) (nBS cfg sJ) d0 (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
    (firstOCTA lrV2OC (cfg.pubAt b.1)) o0 b.2 (jIncPart (pDS cfg)).sq
    (fun raw a p' d hd => (hinS Lq cfg hL20 G b.1 raw a p' d hd).2)
    (fun j raw b' p' d hd t => by
      obtain ⟨bb, h1, h2, -⟩ := blkS_bSh Lq cfg sJ (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt b.1).blockDigest d0 hd0
        (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1))
        b.1 G j raw b' p' d hd t
      exact ⟨bb, h1, h2⟩)
  have hh0 : sqN (clsHdrOf cfg.hw b.1) = 0 := clsHdrOps_sqN _ _ _
  rw [hh0, Nat.zero_add] at h
  exact h

/-- **THE HEADER FORM AT S**: block `k`'s recorded header at S's pass, when it has S's header length `hdrLenS k`
(block `k`'s acceptance's first conjunct), is `hdrJ P0 bs k (blockDigest k)` with `sqN P0 = inSq` and exactly `k`
earlier blocks of J's shape. -/
theorem vOCS_hdr (hL20 : 2 ^ 20 ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = []) (k : ℕ)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig)
    (hlen : (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1.length = hdrLenS cfg sJ k) :
    ∃ (P0 : List Op) (bs : List BSh), sqN P0 = (jIncPart (pDS cfg)).sq ∧ bs.length = k ∧ BsJ bs
      ∧ (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).1.1
        = hdrJ P0 bs k ((cfg.pubAt b.1).blockDigest k) := by
  have hsq := vOCS_hsq Lq cfg sJ decOut d0 o0 hL20 hd0 h0 k b G hlen
  rcases recJ_getD (vOCS_hdF Lq cfg sJ decOut d0 o0 hL20 hd0 b G) k with e | hF
  · unfold fOutT at hlen
    rw [e, h0, hdrLenS_eq] at hlen
    simp at hlen
  · exact hdF_exact _ _ k _ hF hsq

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's output: block `0`'s header with an empty run prefix and no earlier block. -/
def fxJoH : JOut := ((hdrJ [] [] 0 zeroDig, none), Replay.ncCore)

theorem fxHdF_ok : HdF 0 (fun _ => zeroDig) 0 fxJoH :=
  ⟨[], [], rfl, le_refl 0, fun _ h => absurd h List.not_mem_nil, rfl⟩

/-- **Failure control**: at block `1` the same header does not have `hdF_exact`'s squeeze count `0 + 1·1091`. -/
theorem fxHdF_bad : sqN fxJoH.1.1 ≠ 0 + 1 * 1091 := by
  show sqN (hdrJ [] [] 0 zeroDig) ≠ _
  rw [hdrJ, sqN_append, sqN_append, jcSq_stage]
  simp [sqN]

/-- The component's non-vacuity: the fixture header satisfies `HdF` at `s0 = 0`, block `0`; failure control: it does
not have one earlier block's squeezes. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JOut
  premises jo := jo = fxJoH
  honestAccepts jo := HdF 0 (fun _ => zeroDig) 0 jo ∧ sqN jo.1.1 ≠ 0 + 1 * 1091

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxJoH, rfl, fxHdF_ok, fxHdF_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatHd
