/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C, condition 1 of the coordinator's ruling on
FINDING 28 at S: **on every accepted run of S, OUT-C's padded twin has the same log and value as S's OUT-C stage
prover**, at the profile header counts `(OutCntS.hlS, OutCntS.hqS)`.

* `jcLoopOC_mono` (the stage prover's block loop only appends operations);
* **`sOutRepT_agree`** (generic): when segment 0 decodes to a shaped datum, every block of the stage prover's loop is
  within its caps (`OutAgS.CapAt`), the loop's final operations number exactly `hl` with exactly `hq` squeezes and fit,
  and OUT-C's segment decodes to a datum of the part's shape, the twin (`OutTwS.sOutRepT` with the guarded blocks
  `OutAgS.gbF`) and the stage prover (`OutTwS.sOutRep` with `BlkRep.jcBlkOC`) have the same log and value: IN-C is
  kept (`okIn`, paddable by `OutTwS.pad_pfx`), the loops agree (`OutAgS.gLoop_agree`), OUT-C's datum is kept
  (`selD`) and the padding is empty (`OutTwS.fin_exact`);
* **`sOutRepTS_agree_trace`** (at S): on every trace `T` of S (`OutCntS.TrS`), `sOutRepTS … (hlS) (hqS)` and
  `sOutRepS` have the same log and value. Discharged on the trace: IN-C's decode and shape (`RepTwI.okS_of_acc`),
  IN-C's transcript (`JRt.hin`, `hbind`), the loop (`OutCntS.loopS_trace`, `blkS_eq`), the caps (`OutCntS.capAtS`), the
  counts and the fit (`OutCntS.w0S_len`, `w0S_sq`, `w0S_fit`), OUT-C's segment and decode (`hrawO`, `hdecOut` through
  `SigAd.adaptR`'s `decodeOut` and `DecOutS.decOutS_run`).

Named premises at S: `hhf` (the header words fit: a public fact, `FarDepSJ.hhf_of_pinS`), `hL20`, and `hOut`: OUT-C's
datum on the trace's OUT-C segment `T.outSeg` has the part's shape (`RtPartOk Lq (jIncPart pO) (rtOutcData … T.outSeg)`;
item (d) of the plan: a fact of the accepted OUT-C step `T.houtC` under S's OUT-C contracts, a twin of
`StageOpen.ProfO.jso_outc_partOk` at S's rule-`lrV2` mask field). None carries a conclusion. No probability bound; the
constant is untouched (`FixNXS.fixNX_le`, `nX_OUT = 56`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `OutAgS`'s fixture: the loop agreement at one step and the failure control
(a loop that is not alive stays not alive).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutCntS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgTS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.Exec.Block ZK60.ProtocolClassify ZK60.B6b.TowerExec
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcOpsN jcOpsN_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (twRun_ret twRunLog_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (Pad pad_pfx fin_exact okIn selD outT sOutRep sOutRepT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgS (gbF CapAt jcLoopOC_step_mono gLoop_agree)

/-! ## 1. Generic agreement -/

section Gen

variable {L : ℕ} {Bytes InSeg O SrcC FP : Type}
  (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
  (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (decOC : Bytes → Dig → Dig → OC (QB L) Dig (Option O)) (outD : O → RtData) (pO : RtPart) (nb : ℕ)
  (hl hq : ℕ) (okI : InSeg → Prop)
  (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
  (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)

/-- The stage prover's block loop only appends operations. -/
theorem jcLoopOC_mono (H : QB L → Dig) (b : Dig) (segs : List Bytes)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (x : Tr × List Op) :
    ∀ n, x.2 <+: ((jcLoopOC decFC posC b blkOC segs x n).run H).2
  | 0 => List.prefix_refl _
  | n + 1 => (jcLoopOC_mono H b segs blkOC x n).trans (jcLoopOC_step_mono H decFC posC b segs blkOC x n)

/-- **THE TWIN AGREES WITH OUT-C'S STAGE PROVER** (generic): IN-C decoded and shaped, the caps along the stage prover's
loop, its final operations of exactly `(hl, hq)` and fitting, OUT-C's datum of the part's shape. -/
theorem sOutRepT_agree (G : QB L → Dig) (segs : List Bytes) (raw0 : Bytes) (h0 : segs[0]? = some raw0)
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
    (hdo : (decOC raw (st0 t0) ((posC y.1).run G)).run G = some o) (hdd : RtPartOk L (jIncPart pO) (outD o)) :
    (sOutRepT domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI
        (gbF hl hq J mS bdig0 nB srcOC termOC) segs).runLog G
      = (sOutRep domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb
        (jcBlkOC J mS bdig0 nB srcOC termOC) segs).runLog G := by
  have hnew : (jcNewOC (L := L) domain key).run G = Tr.newKeyed (liftH G) domain key := jcNewOC_run domain key G
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).run G = t0 :=
    (jOpsOC_run G _ hdr).trans ht0
  have hW0 : Pad hl hq L y.2 := ⟨by rw [hlen, hsq, Nat.sub_self, Nat.add_zero], le_of_eq hsq, hfit⟩
  obtain ⟨hagl, hagr⟩ := gLoop_agree hl hq G J mS bdig0 nB srcOC termOC decFC posC (st0 t0) segs y.2 hW0 nb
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
  have hsel : selD L (jIncPart pO) outD (some o) = outD o := by
    simp only [selD]
    rw [if_pos hdd]
  have hfin : outT hl hq (jIncPart pO) y.2 (outD o) = y.2 ++ stpsOps (rtPartStps (jIncPart pO) (outD o)) := by
    simp only [outT]
    rw [fin_exact hlen hsq]
  refine Prod.ext ?_ ?_
  · rw [OC.runLog_fst, OC.runLog_fst]
    unfold sOutRepT sOutRep inPreD
    simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, hd, hw, hx0, hagr, hy, h1, hdo, hsel, hfin]
  · unfold sOutRepT sOutRep inPreD
    simp only [OC.runLog_bind, OC.run_bind, hnew, hops0, h0, twRun_ret, twRunLog_ret, hd, hw, hx0, hagl, hagr, hy,
      h1, hdo, List.append_nil]

end Gen

/-! ## 2. At S: on every trace -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS icsDS iRL_pos iRL_state iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS (termS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (okS okS_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (stagePub_inC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRepS sOutRepTS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS TrS W0S w0S_len w0S_sq w0S_fit loopS_trace blkS_eq capAtS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)

include hhf in
/-- **CONDITION 1 AT S, OUT-C**: on every trace of S (an accepted run's), OUT-C's padded twin at the profile header
counts `(hlS, hqS)` and S's OUT-C stage prover have the same log and value, given OUT-C's datum's shape (`hOut`). -/
theorem sOutRepTS_agree_trace {sJ s : ClsStmt Hdr} {l : ℕ} {segs : (QB Lq → Dig) → List (List UInt8)}
    {G : QB Lq → Dig} (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart) (T : TrS Lq hL20 cfg sJ s l segs G)
    (hOut : RtPartOk Lq (jIncPart pO) (rtOutcData (cfg.pubAt s).output T.outSeg)) :
    (sOutRepTS Lq cfg sJ s d0 pO (hlS cfg sJ) (hqS cfg sJ) (segs G)).runLog G
      = (sOutRepS Lq cfg sJ s d0 pO (segs G)).runLog G := by
  -- IN-C: the transcript after the header, the decode by queries, the shape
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
  -- IN-C's operations reach the trace's transcript entering block 0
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
  -- the loop through the trace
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
  -- OUT-C's segment and decode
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
  -- the twin and the stage prover in the generic form
  show (sOutRepT cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
      (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s))
      (decOutS Lq cfg s) (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 (hlS cfg sJ) (hqS cfg sJ) (okS Lq cfg)
      (gbF (hlS cfg sJ) (hqS cfg sJ) (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
        (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s)) (segs G)).runLog G = _
  rw [show sOutRepS Lq cfg sJ s d0 pO (segs G) = sOutRep cfg.domain cfg.key (clsHdrOf cfg.hw s)
      (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC
      (decOS Lq cfg s) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) (decOutS Lq cfg s)
      (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26
      (jcBlkOC (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
        (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s)) (segs G) by
    unfold sOutRepS
    rw [blkS_eq Lq cfg sJ s d0]]
  exact sOutRepT_agree cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0)
    (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s)
    (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) (decOutS Lq cfg s) (fun o => rtOutcData (cfg.pubAt s).output o.1)
    pO 26 (hlS cfg sJ) (hqS cfg sJ) (okS Lq cfg) (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
    (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s) G (segs G) T.raw0 T.hraw0 T.tr0 ht0
    (T.inSeg, T.root, T.end0) hd hok (T.st 0).1 hx0
    (fun j hj => by
      rw [hloop j (le_of_lt hj)]
      exact capAtS Lq hL20 cfg d0 T _ j hj)
    _ hy (w0S_len Lq hL20 cfg hhf T) (w0S_sq Lq hL20 cfg hhf T) (w0S_fit Lq hL20 cfg hhf T) T.rawO hraw o hdo
    (by rw [ho1]; exact hOut)

end AtS

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): `OutAgS`'s fixture (one step's agreement of the guarded loop with
the stage prover's loop; failure control: a loop that is not alive stays not alive). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgTS
