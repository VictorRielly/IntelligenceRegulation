/-
Profile J v2 (D109), D105's own-query route (3), step (c), OUT-C's opening (C) piece (e) (`OpnOXS`): **OUT-C's padded
twin with its decoded OUT-C segment in the output** (the OUT-C counterpart of `OpnXS.sInRepXS`: the salted extraction
events of OUT-C's `A`, `H`, `M` read the segment's roots and columns from the prover's output).

* generic: **`sOutRepTX`** (`OutTwS.sOutRepT`'s computation with the decoded OUT-C datum added to the output),
  **`sOutRepTX_log`** (the same log as `sOutRepT`, always), **`sOutRepTX_bounded`** (`sOutRepT_bounded`'s budget),
  **`sOutRepTX_run`** (under `OutAgTS.sOutRepT_agree`'s hypotheses the output's datum is the decoded one);
* at S: **`sOutRepTXS`**, `sOutRepTXS_log`, **`sOutRepTXS_bounded`** (`qROS` queries), **`sOutRepTXS_trace`** (on
  every trace of S with OUT-C's datum of the part's shape, the output's segment is the trace's `T.outSeg`), and
  **`bindXO_log`** (read at the prover's own statement on an accepted run: the same log as `P.bind (atStmt
  (sOutRepS …))`, `BndOutS.bndOutS`'s and `OpnOLg.logO_eqS`'s replay).

No premise carries a conclusion. No probability bound; the constant is untouched (`qROS` is `BndOutS`'s).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a segment list with no segment the twin's output datum is `none` (a
concrete run); failure control: it is not `some` of anything.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutAgTS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BndOutS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOXS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.Exec.Block ZK60.ProtocolClassify ZK60.B6b.TowerExec
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.StageV (StageSeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcOpsN jcOpsN_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (padD twRun_ret twRunLog_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (Pad pad_pfx fin_exact okIn selD outT sOutRep sOutRepT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgS (gbF CapAt jcLoopOC_step_mono gLoop_agree)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgTS (jcLoopOC_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS (gStep gLoop)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (gLoop_bounded gStep_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (inPreD_bounded)

/-! ## 1. Generic -/

section Gen

variable {L : ℕ} {Bytes InSeg O SrcC FP : Type}
  (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
  (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (decOC : Bytes → Dig → Dig → OC (QB L) Dig (Option O)) (outD : O → RtData) (pO : RtPart) (nb : ℕ)
  (hl hq : ℕ) (okI : InSeg → Prop)
  (gb : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB L) Dig ((List Op × Tr) × Bool))

/-- **The padded twin with its decoded OUT-C datum**: `sOutRepT`'s computation, its output paired with OUT-C's decode
(`none` where a segment or the decode is missing). -/
noncomputable def sOutRepTX (segs : List Bytes) : OC (QB L) Dig (List Op × Option O) :=
  inPreD domain key hdr inOps inLen stmtD0 st0 posC
    (fun r b p => (decInC r b p).bind fun od => .ret (okIn hl hq L hdr inOps stmtD0 okI b od)) segs
    (outT hl hq (jIncPart pO) hdr (padD (jIncPart pO)), none) fun t0 _ x =>
    (gLoop decFC posC (st0 t0) gb segs (x, true) nb).bind fun y =>
      match segs[nb + 1]? with
      | none => .ret (outT hl hq (jIncPart pO) y.1.2 (padD (jIncPart pO)), none)
      | some raw => (posC y.1.1).bind fun p => (decOC raw (st0 t0) p).bind fun od =>
        .ret (outT hl hq (jIncPart pO) y.1.2 (selD L (jIncPart pO) outD od), od)

/-- **The same log as the padded twin**, at every segment list and oracle. -/
theorem sOutRepTX_log (segs : List Bytes) (G : QB L → Dig) :
    ((sOutRepTX domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI gb segs).runLog
      G).2
      = ((sOutRepT domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI gb segs).runLog
        G).2 := by
  unfold sOutRepTX sOutRepT inPreD
  simp only [OC.runLog_bind]
  congr 2
  rcases segs[0]? with _ | raw0
  · rfl
  · dsimp only
    simp only [OC.runLog_bind]
    congr 2
    split
    · rfl
    · simp only [OC.runLog_bind]
      congr 2
      cases _h : segs[nb + 1]? with
      | none => simp only; rfl
      | some raw =>
        simp only [OC.runLog_bind]
        rfl

/-- **The twin with its datum asks at most `sOutRepT_bounded`'s budget.** -/
theorem sOutRepTX_bounded (segs : List Bytes) (bP bI bF bG bO : ℕ) (hP : ∀ t, (posC t).Bounded bP)
    (hI : ∀ r b p, (decInC r b p).Bounded bI) (hF : ∀ j r b p, (decFC j r b p).Bounded bF)
    (hG : ∀ j fr t a, (gb j fr t a).Bounded bG) (hO : ∀ r b p, (decOC r b p).Bounded bO) :
    (sOutRepTX domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI gb segs).Bounded
      (1 + (hdr.length + (bP + ((bI + 0) + ((2 + inLen) + (nb * (bP + (bF + (bG + 0))) + (bP + (bO + 0)))))))) := by
  unfold sOutRepTX
  refine inPreD_bounded domain key hdr inOps inLen stmtD0 st0 posC _ segs _ _ bP (bI + 0)
    (nb * (bP + (bF + (bG + 0))) + (bP + (bO + 0))) hP
    (fun r b p => OC.Bounded.bind (hI r b p) fun _ => (trivial : OC.Bounded (.ret _) 0)) (fun t0 _ x => ?_)
  refine OC.Bounded.bind (gLoop_bounded decFC posC (st0 t0) gb segs _
    (fun j y => gStep_bounded decFC posC (st0 t0) gb segs bP bF bG hP hF hG j y) (x, true) nb) fun y => ?_
  rcases segs[nb + 1]? with _ | raw
  · trivial
  · exact OC.Bounded.bind (hP _) fun p => OC.Bounded.bind (hO raw _ p) fun _ => (trivial : OC.Bounded (.ret _) 0)

variable (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
  (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)

/-- **THE TWIN'S DATUM IS THE DECODED ONE** under `OutAgTS.sOutRepT_agree`'s hypotheses. -/
theorem sOutRepTX_run (G : QB L → Dig) (segs : List Bytes) (raw0 : Bytes) (h0 : segs[0]? = some raw0)
    (t0 : Tr) (ht0 : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr = t0)
    (d : InSeg × Dig × Dig) (hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G = some d) (hok : okI d.1)
    (x0 : Tr) (hx0 : (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = x0)
    (hcap : ∀ j, j < nb → CapAt G J mS bdig0 nB srcOC decFC posC (st0 t0) segs j
      ((jcLoopOC decFC posC (st0 t0) (jcBlkOC J mS bdig0 nB srcOC termOC) segs
        (x0, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) j).run G))
    (y : Tr × List Op)
    (hy : (jcLoopOC decFC posC (st0 t0) (jcBlkOC J mS bdig0 nB srcOC termOC) segs
      (x0, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G = y)
    (hlen : y.2.length = hl) (hsq : sqN y.2 = hq) (hfit : ∀ op ∈ y.2, op.len ≤ L)
    (raw : Bytes) (h1 : segs[nb + 1]? = some raw) (o : O)
    (hdo : (decOC raw (st0 t0) ((posC y.1).run G)).run G = some o) :
    ((sOutRepTX domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI
        (gbF hl hq J mS bdig0 nB srcOC termOC) segs).run G).2 = some o := by
  have hnew : (jcNewOC (L := L) domain key).run G = Tr.newKeyed (liftH G) domain key := jcNewOC_run domain key G
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).run G = t0 :=
    (jOpsOC_run G _ hdr).trans ht0
  have hW0 : Pad hl hq L y.2 := ⟨by rw [hlen, hsq, Nat.sub_self, Nat.add_zero], le_of_eq hsq, hfit⟩
  obtain ⟨-, hagr⟩ := gLoop_agree hl hq G J mS bdig0 nB srcOC termOC decFC posC (st0 t0) segs y.2 hW0 nb
    (x0, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) hcap (by rw [hy])
  rw [hy] at hagr
  have hP : Pad hl hq L (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) := by
    have hm := jcLoopOC_mono posC decFC G (st0 t0) segs (jcBlkOC J mS bdig0 nB srcOC termOC)
      (x0, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb
    rw [hy] at hm
    exact pad_pfx hm hW0
  have hw : okIn hl hq L hdr inOps stmtD0 okI (st0 t0) (some d) = some d := by
    simp only [okIn]
    rw [if_pos ⟨hok, hP⟩]
  unfold sOutRepTX inPreD
  simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, hd, hw, hx0, hagr, h1, hdo]

/-- **OUT-C's stage prover's operations on a decoded run**: the loop's operations then OUT-C's part steps. -/
theorem sOutRep_run (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (G : QB L → Dig)
    (segs : List Bytes) (raw0 : Bytes) (h0 : segs[0]? = some raw0)
    (t0 : Tr) (ht0 : runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr = t0)
    (d : InSeg × Dig × Dig) (hd : (decInC raw0 (st0 t0) ((posC t0).run G)).run G = some d)
    (x0 : Tr) (hx0 : (jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run G = x0)
    (y : Tr × List Op)
    (hy : (jcLoopOC decFC posC (st0 t0) blkOC segs (x0, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) nb).run G
      = y)
    (raw : Bytes) (h1 : segs[nb + 1]? = some raw) (o : O)
    (hdo : (decOC raw (st0 t0) ((posC y.1).run G)).run G = some o) :
    (sOutRep domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb blkOC segs).run G
      = y.2 ++ stpsOps (rtPartStps (jIncPart pO) (outD o)) := by
  have hnew : (jcNewOC (L := L) domain key).run G = Tr.newKeyed (liftH G) domain key := jcNewOC_run domain key G
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).run G = t0 :=
    (jOpsOC_run G _ hdr).trans ht0
  unfold sOutRep inPreD
  simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, hd, hx0, hy, h1, hdo]

end Gen

/-! ## 2. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS decOS_bounded icsDS iRL_pos iRL_state
  iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run decOutS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS (termS gBlkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (okS okS_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (stagePub_inC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRepS sOutRepTS f1S f2S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS TrS W0S w0S_len w0S_sq w0S_fit loopS_trace blkS_eq capAtS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (qROS qROS_eq gBlkS_bounded hlS_const hqS_const)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (frameS_eq preLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS sOutRepTS_agree_traceS hOutS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's OUT-C padded twin with its decoded OUT-C datum** (`OutTwS.sOutRepTS`'s arguments). -/
noncomputable def sOutRepTXS (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart) (hl hq : ℕ) :
    List (List UInt8) →
      OC (QB Lq) Dig (List Op × Option (StageSeg × ZK60.Lib.SegmentRun.JHonest.OutWire.DecodedOutAttachment × Dig)) :=
  sOutRepTX cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s))
    (decOutS Lq cfg s) (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 hl hq (okS Lq cfg)
    (fun j fr t asked => gBlkS Lq cfg sJ s d0 (f1S Lq cfg hl hq sJ s asked j fr) (f2S Lq cfg hl hq sJ s asked j fr) j fr t)

/-- **The same log as `OutTwS.sOutRepTS`.** -/
theorem sOutRepTXS_log (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart) (hl hq : ℕ)
    (segs : List (List UInt8)) (G : QB Lq → Dig) :
    ((sOutRepTXS Lq cfg sJ s d0 pO hl hq segs).runLog G).2 = ((sOutRepTS Lq cfg sJ s d0 pO hl hq segs).runLog G).2 :=
  sOutRepTX_log cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s))
    (decOutS Lq cfg s) (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 hl hq (okS Lq cfg) _ segs G

/-- **It asks at most `qROS` queries** (`BndOutS.sOutRepTS_bounded`'s count). -/
theorem sOutRepTXS_bounded (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart) (hl hq : ℕ)
    (segs : List (List UInt8)) : (sOutRepTXS Lq cfg sJ s d0 pO hl hq segs).Bounded qROS := by
  unfold sOutRepTXS
  refine (sOutRepTX_bounded cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s)
    (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) (decOutS Lq cfg s)
    (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 hl hq (okS Lq cfg)
    (fun j fr t asked => gBlkS Lq cfg sJ s d0 (f1S Lq cfg hl hq sJ s asked j fr)
      (f2S Lq cfg hl hq sJ s asked j fr) j fr t) segs 2 14080 3328 47742 11008
    (fun t => posOC_bounded t) (fun r b p => decOS_bounded Lq cfg s r b p)
    (fun j r b p => (decFrameOCA_bounded lrV2OC (cfg.pubAt s) j r b p).mono (le_of_eq (frameS_eq cfg s j)))
    (fun j fr t a => gBlkS_bounded Lq cfg sJ s d0 _ _ j fr t) (fun r b p => decOutS_bounded Lq cfg s r b p)).mono
    (le_of_eq ?_)
  rw [(preLenS cfg s).1, (preLenS cfg s).2]
  exact qROS_eq

variable (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

include hhf in
/-- **ON EVERY TRACE OF S, THE TWIN'S SEGMENT IS THE TRACE'S, AND OUT-C'S STAGE PROVER OUTPUTS THE RUN'S PREFIX
THEN OUT-C'S PART STEPS** (the twin at the profile header counts `(hlS, hqS)`). -/
theorem sOutRepTXS_trace {sJ s : ClsStmt Hdr} {l : ℕ} {segs : (QB Lq → Dig) → List (List UInt8)}
    {G : QB Lq → Dig} (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart) (T : TrS Lq hL20 cfg sJ s l segs G) :
    (((sOutRepTXS Lq cfg sJ s d0 pO (hlS cfg sJ) (hqS cfg sJ) (segs G)).run G).2.map Prod.fst)
      = some T.outSeg
    ∧ (sOutRepS Lq cfg sJ s d0 pO (segs G)).run G
      = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart pO) (rtOutcData (cfg.pubAt s).output T.outSeg))
    ∧ clsHdrOf cfg.hw s <+: W0S Lq hL20 cfg hhf T := by
  have ht0 : runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s) = T.tr0 :=
    (jHdr_start cfg.domain cfg.key cfg.hw s (liftH G) T.tr0 T.htr0).symm
  have hdec : (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G).decodeIn T.raw0
      ((iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G).state T.tr0)
      ((iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G).pos T.tr0) = some (T.inSeg, T.root, T.end0) := T.hdecIn
  rw [iRL_decodeIn (lrV2OC (L := Lq)), iRL_state, iRL_pos] at hdec
  have hd : (decOS Lq cfg s T.raw0 (Tr.state T.tr0) ((posOC T.tr0).run G)).run G = some (T.inSeg, T.root, T.end0) :=
    hdec
  have hok : okS Lq cfg T.inSeg := okS_of_acc Lq cfg s hL20 (liftH G) T.inSeg _ _ _ _
    (stagePub_inC (V := cfg.pubAt s) T.hinC)
  have hx0 : (jcOpsN (L := Lq) (2 + (jIncPart (pDS cfg)).len) T.tr0
      (jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) (T.inSeg, T.root, T.end0).2.1
        ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 (T.inSeg, T.root, T.end0).1)).run G = (T.st 0).1 := by
    obtain ⟨e1, hl1, -⟩ := (rtSJ Lq hL20 cfg hhf s).hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
    have hl1' : (inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg).length = (jIncPart (pDS cfg)).len := hl1
    rw [jcOpsN_run G _ _ _ (by simp only [List.length_append, jBindOps, List.length_cons, List.length_nil, hl1']; omega)]
    rw [runOps_append, T.hst0]
    show _ = T.tr1
    rw [e1, (rtSJ Lq hL20 cfg hhf s).hbind]
    rfl
  have hloop : ∀ n, n ≤ ZK60.J.blocks →
      (jcLoopOC (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC (Tr.state T.tr0)
        (jcBlkOC (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
          (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s)) (segs G)
        ((T.st 0).1, clsHdrOf cfg.hw s ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root
          ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg) n).run G
      = ((T.st n).1, clsHdrOf cfg.hw s ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root
          ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg
          ++ ZK60.Lib.SegmentRun.JRunSoundClosure.SBRep.jcBlksOpsG (rtSJ Lq hL20 cfg hhf s) (fun _ => 23) T n) := by
    intro n hn
    rw [← blkS_eq Lq cfg sJ s d0]
    exact loopS_trace Lq hL20 cfg hhf d0 T _ n hn
  have hy : (jcLoopOC (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC (Tr.state T.tr0)
        (jcBlkOC (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
          (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s)) (segs G)
        ((T.st 0).1, clsHdrOf cfg.hw s ++ jBindOps ((cfg.pubAt s).stmtDigest (Tr.state T.tr0)) T.root
          ++ inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg) 26).run G
      = ((T.st ZK60.J.blocks).1, W0S Lq hL20 cfg hhf T) :=
    hloop 26 le_rfl
  have hdo0 : ((ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun.runStepsR lrV2 (liftH G) (cfg.pubAt s)).decodeOut T.rawO
      (Tr.state T.tr0) ((posOC (T.st ZK60.J.blocks).1).run G)).map (fun r => (r.1, r.2.1.bytes, r.2.2))
      = some (T.outSeg, T.proof, T.endO) := by
    rw [← iRL_pos (cfg.pubAt s) (icsDS hL20 cfg s) G]
    exact T.hdecOut
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp hdo0
  have hdo : (decOutS Lq cfg s T.rawO (Tr.state T.tr0) ((posOC (T.st ZK60.J.blocks).1).run G)).run G = some o := by
    rw [decOutS_run]
    exact ho
  have ho1 : o.1 = T.outSeg := congrArg Prod.fst hoe
  have hraw : (segs G)[26 + 1]? = some T.rawO := T.hrawO
  have hX : ((sOutRepTX cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
      (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s)
      (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) (decOutS Lq cfg s)
      (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 (hlS cfg sJ) (hqS cfg sJ) (okS Lq cfg)
      (gbF (hlS cfg sJ) (hqS cfg sJ) (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
        (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s)) (segs G)).run G).2 = some o :=
    sOutRepTX_run cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
      (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s)
      (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) (decOutS Lq cfg s)
      (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 (hlS cfg sJ) (hqS cfg sJ) (okS Lq cfg)
      (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
      (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s) G (segs G) T.raw0 T.hraw0 T.tr0 ht0
      (T.inSeg, T.root, T.end0) hd hok (T.st 0).1 hx0
      (fun j hj => by
        rw [hloop j (le_of_lt hj)]
        exact capAtS Lq hL20 cfg d0 T _ j hj)
      _ hy (w0S_len Lq hL20 cfg hhf T) (w0S_sq Lq hL20 cfg hhf T) (w0S_fit Lq hL20 cfg hhf T) T.rawO hraw o hdo
  refine ⟨?_, ?_, ?_⟩
  · show (((sOutRepTX cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
        (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s)
        (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) (decOutS Lq cfg s)
        (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 (hlS cfg sJ) (hqS cfg sJ) (okS Lq cfg)
        (gbF (hlS cfg sJ) (hqS cfg sJ) (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
          (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s)) (segs G)).run G).2.map Prod.fst) = _
    rw [hX, Option.map_some, ho1]
  rotate_left
  · have h := congrArg Prod.snd ((hloop 26 le_rfl).symm.trans hy)
    simp only [List.append_assoc] at h
    exact ⟨_, h⟩
  rw [show sOutRepS Lq cfg sJ s d0 pO (segs G) = sOutRep cfg.domain cfg.key (clsHdrOf cfg.hw s)
      (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC
      (decOS Lq cfg s) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) (decOutS Lq cfg s)
      (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26
      (jcBlkOC (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
        (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s)) (segs G) by
    unfold sOutRepS
    rw [blkS_eq Lq cfg sJ s d0]]
  rw [sOutRep_run cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s)
    (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) (decOutS Lq cfg s)
    (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 _ G (segs G) T.raw0 T.hraw0 T.tr0 ht0
    (T.inSeg, T.root, T.end0) hd (T.st 0).1 hx0 _ hy T.rawO hraw o hdo, ho1]

include hhf in
/-- **READ AT THE PROVER'S STATEMENT, ON A TRACE: THE SAME LOG AS `P.bind (atStmt (sOutRepS …))`** (the twin with its
datum at the profile header counts of `s0`, which do not depend on the statement). -/
theorem bindXO_log (s0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2)
    (P : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) {l : ℕ} (G : QB Lq → Dig)
    (T : TrS Lq hL20 cfg (P.run G).1 (P.run G).1 l (fun G' => (P.run G').2) G) :
    ((P.bind (atStmt fun s => sOutRepTXS Lq cfg s s d0 (pOS cfg) (hlS cfg s0) (hqS cfg s0))).runLog G).2
      = ((P.bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))).runLog G).2 := by
  rw [OC.runLog_bind, OC.runLog_bind]
  congr 1
  show ((sOutRepTXS Lq cfg (P.run G).1 (P.run G).1 d0 (pOS cfg) (hlS cfg s0) (hqS cfg s0) (P.run G).2).runLog G).2
    = ((sOutRepS Lq cfg (P.run G).1 (P.run G).1 d0 (pOS cfg) (P.run G).2).runLog G).2
  rw [sOutRepTXS_log, hlS_const cfg s0 (P.run G).1, hqS_const cfg s0 (P.run G).1]
  have h := sOutRepTS_agree_traceS Lq hL20 cfg hhf (sJ := (P.run G).1) (s := (P.run G).1) (l := l)
    (segs := fun G' => (P.run G').2) (G := G) d0 T
  rw [h]

end AtS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS (lfxDec lfxPos lfxBlk)

/-- The fixture's twin result: no segment, a trivial decoder. -/
noncomputable def fxRes (H : QB 256 → Dig) : Option Unit :=
  ((sOutRepTX (L := 256) (Bytes := Unit) (InSeg := Unit) (O := Unit) [] none [] (fun _ => []) 0 (fun d => d)
    (fun _ => zeroDig) lfxPos (fun _ _ _ => OC.ret none) lfxDec (fun _ _ _ => OC.ret none) (fun _ => RtData.nil)
    ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI.jsoP0 0 0 0 (fun _ => True) lfxBlk []).run H).2

/-- **At a segment list with no segment the twin returns its default without decoding: datum `none`.** -/
theorem fx_none (H : QB 256 → Dig) : fxRes H = none := by
  unfold fxRes sOutRepTX inPreD
  simp only [OC.run_bind, List.getElem?_nil]
  rfl

/-- Non-vacuity: the fixture's datum is `none` (a concrete run); failure control: it is not `some ()`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 256 → Dig
  premises H := fxRes H = none
  honestAccepts H := fxRes H ≠ some ()

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, fx_none _, by
    show fxRes (fun _ => zeroDig) ≠ some ()
    rw [fx_none]
    simp⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOXS
