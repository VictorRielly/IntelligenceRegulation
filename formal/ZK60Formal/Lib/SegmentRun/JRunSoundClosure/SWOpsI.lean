/-
Profile J v2 (D109), the S bundle's window system, the IN-C covers' operation facts: **`hopsA` and `hsqA` at the
confirmed IN-C reader** `opsIS M cIn out := ChsJ.gSq cIn ((SWPassE.ropsS out).take M)`, `M = 10 + (jIncPart (pDS
cfg)).len` (header `8`, `bind_root` `2`, IN-C), at the guarded operations `CBGrd.gOps … N` of the IN-C windows
(`WinSIn.wInSdS` / `wInLkS`), at the extended run prover `SWPassE.ApSE`.

* generic: **`spLoopT_ops`** (the recording loop only appends to its operation state), **`vSingOCT_ops`** (on an
  input whose IN-C segment decodes, the recording pass's operation state starts with the header, `bind_root`'s two
  absorbs and IN-C's operations);
* at S: **`ropsS_pre0T`** (on every trace at `G`, `SWInCS.ApSS`'s operation state extends `pre0T (RtSS …) T`),
  **`ropsSE_pre0T`** (the same at `ApSE`, by `SWPassE.apSE_run`), **`pre0T_len`** (`|pre0T| = M`),
  **`pre0T_sq`** (`sqN pre0T = (jIncPart (pDS cfg)).sq`), **`pre0T_fit`**;
* **`hsqA_SE`**: `sqN (gOps … N (opsIS M cIn) out) ≤ cIn + 822` for every output (the guard);
* **`hopsA_SE`**: on every trace, `gOps … N (opsIS M cIn) (ApSE … run) = pre0T (RtSS …) T ++ []`, given
  `(jIncPart (pDS cfg)).sq ≤ cIn + 822` (at `cIn := (jIncPart (pDS cfg)).sq`, J's IN-C squeeze count), `M ≤ N`, the
  key `cfg.key ≠ some kO` and `cIn + 1091 < 2^64` (public counts).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the guard keeps a squeeze-free list (`gSq` at `cIn = 0`); failure
control: it drops a list of `823` squeezes at `cIn = 0` (the guard is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPassE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnInBS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSIn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepSInv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (stpsOps sqN sqN_append)
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.B6b.TowerExec (BlockSrc rekeyShaped)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS outE outcOpsS ApSE apSE_run ropsS_outE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS ApSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (pre0T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (TrIS decS_trace pre0T_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (gSq gSq_sq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps gOps_sq gOps_of hdCnt_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS offS_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepSInv (jcInC_countL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN)

/-! ## 1. The recording pass's operation state -/

section Gen

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **The recording loop only appends to its operation state.** -/
theorem spLoopT_ops (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
    (o0 : JOut) (segs : List Bytes) (x : Tr × List Op) :
    ∀ n, ∃ r : List Op, ((VSingT.spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1.1.2 = x.2 ++ r
  | 0 => ⟨[], (List.append_nil _).symm⟩
  | n + 1 => by
    obtain ⟨r, hr⟩ := spLoopT_ops G decFC posC b blkOCT bdig0 o0 segs x n
    rw [VSingT.spLoopT, OC.run_bind]
    generalize (VSingT.spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G = y at hr
    unfold VSingT.spStepT
    split
    · exact ⟨r, hr⟩
    · rw [OC.run_bind, OC.run_bind]
      split
      · exact ⟨r, hr⟩
      · rename_i d _
        rw [OC.run_bind]
        refine ⟨r ++ (OC.run G (blkOCT n d.1 y.1.1.1)).1.1, ?_⟩
        show y.1.1.2 ++ _ = _
        rw [hr, List.append_assoc]

/-- **On an input whose IN-C segment decodes, the recording pass's operation state starts with the header,
`bind_root`'s two absorbs and IN-C's operations.** -/
theorem vSingOCT_ops (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes)
    (raw0 : Bytes) (h0 : segs[0]? = some raw0) (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d) :
    ∃ r : List Op, ((VSingT.vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb
        decOutC segs).run G).1.2.2
      = hdr ++ jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1 ++ inOps d.1
        ++ r := by
  unfold VSingT.vSingOCT
  rw [SBX.inPre_eqD, OpnICg.inPreD_runE domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ G raw0 h0 d hd,
    OC.run_bind]
  obtain ⟨r, hr⟩ := spLoopT_ops G decFC posC (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) blkOCT
    bdig0 o0 segs
    ((jcOpsN (L := L) (2 + inLen) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
      (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1 ++ inOps d.1)).run G,
      hdr ++ jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1 ++ inOps d.1) nb
  refine ⟨r, ?_⟩
  unfold VSingT.outOCT VSingF.outOCF
  rw [OC.run_bind, OC.run_bind]
  exact hr

end Gen

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
variable (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

include hhf in
/-- **On every trace, the run prover's operation state extends the run's prefix before block `0`.** -/
theorem ropsS_pre0T (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    ∃ r : List Op, ropsS ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).run G)
      = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ r := by
  obtain ⟨-, hdec⟩ := decS_trace Lq hL20 R cfg hhf s0 A G T
  have hraw : ((aProj s0 A).run G).2[0]? = some T.raw0 := T.hraw0
  rw [pre0T_S Lq hL20 R cfg hhf s0 A G T]
  have e : (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).run G = (vOCS Lq cfg sJ0 decOut d0 o0 ((aProj s0 A).run G)).run G :=
    OC.run_bind _ _ _
  unfold ropsS
  rw [e]
  obtain ⟨r, hr⟩ := vSingOCT_ops G cfg.domain cfg.key (clsHdrOf cfg.hw (sOfA Lq s0 A G))
    (VInJ.inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt (sOfA Lq s0 A G)).stmtDigest
    (cfg.pubAt (sOfA Lq s0 A G)).blockDigest Tr.state PosOC.posOC (decOS Lq cfg (sOfA Lq s0 A G))
    (SBAuS.decFrameOCA JPrivacy.QLTree.lrV2OC (cfg.pubAt (sOfA Lq s0 A G)))
    (TwTerm.blkOCJT (TwRung.auLeaf JPrivacy.QLTree.lrV2OC.oc) (SBInst.jpS cfg sJ0)
      (cfg.pubAt (sOfA Lq s0 A G)).blockDigest (SBHBr.nBS cfg sJ0) d0 (cfg.pubAt sJ0).tags
      (jCfgV2 (cfg.pubAt sJ0).blockKey (cfg.pubAt sJ0).nttLog)
      (SBAuS.firstOCTA JPrivacy.QLTree.lrV2OC (cfg.pubAt (sOfA Lq s0 A G))))
    o0 blocks (decOut (sOfA Lq s0 A G)) ((aProj s0 A).run G).2 T.raw0 hraw _ hdec
  refine ⟨r, ?_⟩
  unfold vOCS VSingT.vOCJsTG
  exact hr.trans (by simp only [List.append_assoc])

include hhf in
/-- **The same at the extended run prover** `ApSE` (its operation state is `ApSS`'s followed by OUT-C's). -/
theorem ropsSE_pre0T (nE : ℕ) (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    ∃ r : List Op, ropsS ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).run G)
      = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ r := by
  obtain ⟨r, hr⟩ := ropsS_pre0T Lq hL20 R cfg hhf sJ0 decOut d0 o0 s0 A G T
  rw [apSE_run, ropsS_outE]
  exact ⟨r ++ _, by rw [show ((runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)).run G).1.2.2
    = ropsS ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).run G) from rfl, hr, List.append_assoc]⟩

include hhf in
/-- **The run's prefix before block `0` has `10 + (jIncPart (pDS cfg)).len` operations.** -/
theorem pre0T_len (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    (pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T).length = 10 + (jIncPart (pDS cfg)).len := by
  rw [pre0T_S Lq hL20 R cfg hhf s0 A G T]
  have hI : (VInJ.inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg).length = (jIncPart (pDS cfg)).len :=
    (jcInC_countL lrV2 (viDS cfg) Lq hL20 (pDS cfg) _ (icsDS hL20 cfg (sOfA Lq s0 A G)) rcCx0 T.inSeg).1
  rw [List.length_append, List.length_append, hI, clsHdrOf, clsHdrOps_length]
  simp only [jBindOps, List.length_cons, List.length_nil]
  omega

include hhf in
/-- **The run's prefix before block `0` has IN-C's squeeze count** (the header and `bind_root` only absorb). -/
theorem pre0T_sq (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    sqN (pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T) = (jIncPart (pDS cfg)).sq := by
  rw [pre0T_S Lq hL20 R cfg hhf s0 A G T]
  have hI : sqN (VInJ.inOpsJ (viDS cfg) (pDS cfg) rcCx0 T.inSeg) = (jIncPart (pDS cfg)).sq :=
    (jcInC_countL lrV2 (viDS cfg) Lq hL20 (pDS cfg) _ (icsDS hL20 cfg (sOfA Lq s0 A G)) rcCx0 T.inSeg).2
  rw [sqN_append, sqN_append, hI]
  simp [clsHdrOf, clsHdrOps, jBindOps, sqN]

include hhf in
/-- **The run's prefix before block `0` fits in `Lq`.** -/
theorem pre0T_fit (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    ∀ op ∈ pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T, op.len ≤ Lq := by
  have hfI := (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · rcases List.mem_append.mp h with h1 | h1
    · exact (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hhdrFit op h1
    · exact ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd.jcsr_bind_fit _ _ hL20 op h1
  · exact hfI.2.2 op h

/-- **THE IN-C READER** (confirmed by the window lane): the run chain's operations cut at `M`, kept within
`cIn + 822` squeezes. -/
noncomputable def opsIS (M cIn : ℕ) (out : OutS) : List Op := gSq cIn ((ropsS out).take M)

variable (kO : Dig) (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64) (hk : KsT cfg.key kO cfg.key) (N M : ℕ)

/-- **`hsqA` AT THE IN-C READER**: every output's guarded operations have at most `cIn + 822` squeezes. -/
theorem hsqA_SE (out : OutS) :
    sqN (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N
      (opsIS M cIn) out) ≤ cIn + 822 :=
  gOps_sq _ _ _ _ _ _ _ _ _ N (opsIS M cIn) out _ (gSq_sq cIn _)

include hhf in
/-- **`hopsA` AT THE IN-C READER AND THE EXTENDED RUN PROVER**: on every trace the guarded operations are the run's
prefix before block `0`. -/
theorem hopsA_SE (nE : ℕ) (hL64 : Lq < 2 ^ 64) (hkey : cfg.key ≠ some kO) (h64c : cIn + 1091 < 2 ^ 64)
    (hc : (jIncPart (pDS cfg)).sq ≤ cIn + 822) (hM : M = 10 + (jIncPart (pDS cfg)).len) (hN : M ≤ N)
    (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
      gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N
        (opsIS M cIn) (((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).bind (fun a => OC.ret (id a))).run G)
        = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest := by
  refine ⟨[], fun _ h => absurd h List.not_mem_nil, ?_⟩
  rw [List.append_nil, OC.run_bind]
  show gOps _ _ _ _ _ _ _ _ _ N (opsIS M cIn) ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).run G) = _
  set P := pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T with hP
  obtain ⟨r, hr⟩ := ropsSE_pre0T Lq hL20 R cfg hhf sJ0 decOut d0 o0 s0 A nE G T
  have hlen : P.length = M := by rw [hM]; exact pre0T_len Lq hL20 R cfg hhf s0 A G T
  have hsq : sqN P ≤ cIn + 822 := by rw [pre0T_sq Lq hL20 R cfg hhf s0 A G T]; exact hc
  have hrd : opsIS M cIn ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).run G) = P := by
    unfold opsIS gSq
    rw [hr, List.take_left' hlen, ite_eq_left hsq]
  have hok : Link.StpOK (fun c => WfS cIn gO kr m2 wB lat (c + offS kO cIn gO cfg.key)) 0 (Link.opsStps P) := by
    rw [offS_key cIn gO kO cfg.key hkey]
    exact CBStg.cbIn_hok cIn _ P hsq h64c
  have hcnt := hdCnt_eq (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64
    cfg.key hk hL64 P hok (pre0T_fit Lq hL20 R cfg hhf s0 A G T) (fun t _ h => by cases t <;> simp [rekeyShaped] at h)
  rw [gOps_of _ _ _ _ _ _ _ _ _ N (opsIS M cIn) _ (by rw [hrd, hcnt, hlen]; exact hN), hrd]

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Premises (failure control): at `cIn = 0` the guard drops `823` squeezes. Honest: it keeps a squeeze-free list. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises _ := gSq 0 (List.replicate 823 Op.squeeze) = []
  honestAccepts l := gSq 0 (Op.absorb [] [] :: l) = Op.absorb [] [] :: l ∨ l ≠ []

theorem sqN_rep : ∀ n, sqN (List.replicate n Op.squeeze) = n
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ]; show sqN (List.replicate n Op.squeeze) + 1 = n + 1; rw [sqN_rep n]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([] : List Op), by
    show gSq 0 (List.replicate 823 Op.squeeze) = []
    unfold gSq
    rw [ite_eq_right (by rw [sqN_rep]; omega)],
    Or.inl (by show gSq 0 [Op.absorb [] []] = [Op.absorb [] []]; unfold gSq; rw [ite_eq_left (by decide)])⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI
