/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, piece S4b step 3 for OUT-C (profile J, `w16b6j-dev-v1`): **OUT-C's stage
prover on J's four-cut chain** (the twin of `RunPv`'s IN-C pieces). J's endpoint premise `hOut` reads J's matrix at the
COMMON log `jcLg4` (`FourCut/Pfx.lean`); the stage Fiat–Shamir bounds (`RunFSO`, `RunDoom`) are about a prover's OWN
log. Here they are joined for OUT-C, whose prover is constructed: the adversary, then the replay of the run through
the 26 blocks (`Replay.jcLoop`), OUT-C's segment decoded at the transcript after the blocks, and OUT-C's frame, head
and slots as operations (`jcsRepO`).

* `jcsRepO`, `jcsRepO_bounded`: OUT-C's replay and its query budget `1 + |hdr| + (2 + inLen) + Σ_{j<26} qb j` (OUT-C's
  own operations are output, not asked: the stage bounds' collision terms count them through `ℓ`);
* **`jcsRepO_run`**: on every trace, the replay outputs the run's operations through the blocks, OUT-C's frame
  (`rtOutcFrame`), head (`stageRootOps … 2`) and slots (`fullOps`) of the decoded OUT-C core;
* `jcsRepO_log_pre`, **`jcspo_log`**: OUT-C's prover log is `jcLg4 G ++ Rx`;
* `jcspo_dec_shape`, **`jcspo_canon_out`**: J's OUT-C decoder (`OutWire.decodeJointOutBytes`, Sol's, unmodified) gives a
  canonical core of the stage geometry's slot shape (`hcanO`, `hshO` of `RunRd.jcsr_outc_rd` at J's decoder);
* `jcspo_slots_len`, `jcspo_slots_fit`, `jcspo_fitlen`: OUT-C's prover's operations number `hdrLen + 9 + shapeLen`
  and fit `L` (`hdrLen` the fixed count `|hdr| + 2 + inLen + jBlksLen … 26 + 2`, `jpre_length`);
* **`jcspo_outc_doom_pv`**: on every trace, a refused `jcsOutRel` at the four-cut matrix `jcX4` (premise (d) `b ≤ 1`
  named) gives OUT-C's reading on its prover's transcript AND OUT-C's doom over that prover's log;
* **`jcspo_outc_bound`**: Pr[J's run accepts ∧ `jcsOutRel` refused at the four-cut chain ∧ OUT-C's prover meets OUT-C's
  per-outcome facts `StgDefAtV` (at `sshΦO … (jCsIOO …)`) and `StgLkAtV` (at `shd_ΛO`) over its own log] ≤ OUT-C's
  define-draw bound + OUT-C's LogUp bound (`RunFSO`) at the prover's budget and operation count.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a DOOMED OUT-C LOGUP STATE (owed since step 2c): over `GF`, at OUT-C's
LogUp predicate `stgLkOut` (the form `shd_ΛO` instantiates, with W16R2's extraction readers replaced by explicit ones:
limb plane constantly `256`, which is not a byte, pair planes and multiplicities `0`), `stgLkSqV`'s state at OUT-C's
`m = 2` and round bound `shdP_eO` fails before its first challenge at every log and header (`jcspo_lk_doom_fix`); the
OUT-C LogUp bound's leading term at `q = 2^64` evaluates below `1` (`RunFSO.jcsf_termO_lt_one`). The fixture is at the
LogUp algebra, not at `shd_ΛO`'s Merkle-extracted readers (a concrete extracted view is not built here).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO
import ZK60Formal.Lib.SegmentRun.JHonest.OutWire
import ZK60Formal.Lib.NonVacuity
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsPvLog jcsp_jcXr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outc_doom_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO (jcsf_outc_defs_bound jcsf_outc_lk_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH jcLoop_traceH)
open scoped ENNReal

/-! ## 1. OUT-C's replay -/

section Rep

variable {L : ℕ} {Bytes InSeg JP : Type}

/-- **OUT-C's replay** (`classify_joint_run.rs` through the blocks, then `stage_out_c.rs`'s frame, head and slots): the
fresh keyed transcript, the run header, segment 0 decoded, `bind_root` and IN-C (capped at `2 + inLen`), the block
loop through `nb` blocks (`26` on J), OUT-C's segment `nb + 1` (`outIndex` at `nb = 26`) decoded at the transcript's position tag; the output is the
operations through the blocks, OUT-C's frame (`rtOutcFrame`), head (`stageRootOps … 2`) and slots (`fullOps`) of the
decoded core (`[]` where a segment or a decode is missing). OUT-C's own operations are output, not asked. -/
def jcsRepO (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JP × Dig)) (Vo : OutcV) (nb : ℕ) (segs : List Bytes) :
    OC (QB L) Dig (List Op) :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    match segs[0]? with
    | none => .ret []
    | some raw0 =>
      match decIn0 raw0 (st0 t0) (pos0 t0) with
      | none => .ret []
      | some d =>
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).bind fun t1 =>
          (jcLoop decF pos0 (st0 t0) blkOC segs (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)
            nb).bind fun y =>
              match segs[nb + 1]? with
              | none => .ret []
              | some raw =>
                match decO0 raw (st0 t0) (pos0 y.1) with
                | none => .ret []
                | some o => .ret (y.2 ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
                    ++ StageFS.stageRootOps Vo.bp o.1.core 2 ++ Block.fullOps Vo.bp 0 o.1.core.slots)

/-- **OUT-C's replay's query budget**: one for the fresh transcript, the header's, `bind_root`'s and IN-C's
`2 + inLen`, each block's `qb j`. -/
theorem jcsRepO_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JP × Dig)) (Vo : OutcV)
    (qb : ℕ → ℕ) (hB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (nb : ℕ) (segs : List Bytes) :
    (jcsRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo nb segs).Bounded
      (1 + (hdr.length + ((2 + inLen) + ∑ j ∈ Finset.range nb, qb j))) := by
  refine OC.Bounded.bind (jcNewOC_bounded domain key) fun tn => ?_
  refine OC.Bounded.bind (jOpsOC_bounded tn hdr _ le_rfl) fun t0 => ?_
  split
  · trivial
  · split
    · trivial
    · refine OC.Bounded.bind (jcOpsN_bounded _ _ _) fun t1 => ?_
      rw [← Nat.add_zero (∑ j ∈ Finset.range nb, qb j)]
      refine OC.Bounded.bind (jcLoop_bounded decF pos0 (st0 t0) blkOC qb hB segs _ nb) fun y => ?_
      split
      · trivial
      · split <;> trivial

/-- **OUT-C's replay log starts with the common replay's log** (`jcRep_log_pre`'s twin). -/
theorem jcsRepO_log_pre (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JP × Dig)) (Vo : OutcV) (nb : ℕ) (segs : List Bytes)
    (G : QB L → Dig) :
    ∃ R, ((jcsRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo nb segs).runLog G).2
      = ((jcPreR domain key hdr stmtD0 st0 pos0 decIn0 segs).runLog G).2 ++ R := by
  unfold jcsRepO jcPreR
  simp only [OC.runLog_bind, List.append_assoc]
  rcases h0 : segs[0]? with _ | raw0
  · exact ⟨[], by simp [OC.runLog]⟩
  · simp only []
    rcases h1 : decIn0 raw0 (st0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G))
      (pos0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G)) with _ | d
    · exact ⟨[], by simp [OC.runLog]⟩
    · have htk : ∀ (sd r : Dig) (X : List Op),
          List.take (2 + inLen) (jBindOps sd r ++ X) = jBindOps sd r ++ List.take inLen X := by
        intro sd r X
        rw [show 2 + inLen = inLen + 1 + 1 by omega]
        rfl
      simp only [OC.runLog_bind, jcOpsN, htk, jOpsOC_append4, OC.runLog, List.append_nil, List.append_assoc]
      exact ⟨_, rfl⟩

end Rep

/-! ## 2. OUT-C's replay on a trace -/

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **OUT-C'S REPLAY ON EVERY TRACE**: with the run's binding digest, position tag, IN-C, frame and OUT-C decoders
oracle-independent, the statement digest fixed, and the per-block premise `hblk`, the replay outputs the run's
operations through the 26 blocks, OUT-C's frame, OUT-C's head and slots of the trace's OUT-C core. -/
theorem jcsRepO_run (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig)
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig)
    (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (decO0 : Bytes → Dig → Dig → Option (StageSeg × JointProof × Dig)) (hdo : ∀ G, (R G).decodeOut = decO0)
    (Vo : OutcV) (G : QB L → Dig) (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) (nb : ℕ)
    (hnb : nb = ZK60.J.blocks) :
    (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo nb (segs G)).run G
      = Rt.preOps mS T nb ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots := by
  -- the header
  have h0 : (jOpsOC (Tr.newKeyed (liftH G) domain key) Rt.hdr).run G = T.tr0 := by
    rw [jOpsOC_run]
    exact (Rt.hstart G T.tr0 T.htr0).symm
  -- segment 0 and IN-C
  have hdin := T.hdecIn
  rw [hdi G, hst G, hpos G] at hdin
  obtain ⟨e1, hlen, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  have hbind := Rt.hbind G ((R G).state T.tr0) T.root T.tr0
  rw [hsd G, hst G] at hbind
  have h1 : (jcOpsN (2 + Rt.inLen) T.tr0 (jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg)).run G
      = (T.st 0).1 := by
    rw [jcOpsN_run]
    · rw [T.hst0, runOps_append, ← hbind, ← hst G, ← e1]
    · rw [List.length_append, hlen]
      simp [jBindOps]
  -- the blocks
  have hl := jcLoop_traceH Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T
    (Rt.hdr ++ jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg) nb (le_of_eq hnb)
  -- OUT-C's segment
  have hraw : (segs G)[nb + 1]? = some T.rawO := by
    rw [hnb, show ZK60.J.blocks + 1 = ZK60.J.outIndex from rfl]
    exact T.hrawO
  have hdec : decO0 T.rawO (st0 T.tr0) (pos0 (T.st nb).1) = some (T.outSeg, T.proof, T.endO) := by
    rw [← hst G, ← hpos G, ← hdo G, hnb]
    exact T.hdecOut
  rw [jcsRepO, OC.run_bind, jcNewOC_run, OC.run_bind, h0]
  try dsimp only
  rw [T.hraw0]
  try dsimp only
  rw [hdin]
  try dsimp only
  rw [OC.run_bind, h1, OC.run_bind, hl]
  try dsimp only
  rw [hraw]
  try dsimp only
  rw [hdec]
  simp only [OC.run, JRt.preOps, jcBlksOps, hsd G, hst G, List.append_assoc]

end Trace

/-! ## 3. J's OUT-C decoder: a canonical core of the stage geometry's slot shape -/

section Dec

/-- A decoded stage segment's core is canonical and of the stage geometry's shape (`rs_decodeStage_canon`'s proof, the
shape conjunct of `rdCore_ok` kept). -/
theorem jcspo_dec_shape {s : StageGeom} (hgt : s.g.slots.length = s.g.terms.length) {bnd st : Dig}
    {bytes : List UInt8} {seg : StageSeg} {e : Dig} (h : decodeStage s bnd st bytes = .ok (seg, e)) :
    Block.CoreCanon seg.core ∧ Block.CoreShape s.g seg.core := by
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
        exact ⟨(Block.rdCore_ok hgt e5).2.1, (Block.rdCore_ok hgt e5).2.2⟩

open ZK60.Lib.SegmentRun.JHonest.OutWire (decodeJointOutBytes decodeJointOutBytes_some)
open ZK60.B6b.TowerExec (JointGeo)

variable {L : ℕ} {SrcC FP InSeg Blk WideClaims : Type}

/-- **`hcanO` and `hshO` FROM J'S OUT-C DECODER** (Sol's `decodeJointOutBytes`, unmodified): on every trace of a run
whose OUT-C decoder is `decodeJointOutBytes gO Jg expand`, OUT-C's decoded core is canonical and has the slot shape of
the stage geometry. -/
theorem jcspo_canon_out (gO : StageGeom) (Jg : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (hgt : gO.g.slots.length = gO.g.terms.length)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg StageSeg Blk WideClaims (List UInt8))}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg StageSeg Blk WideClaims (List UInt8))}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg StageSeg Blk WideClaims (List UInt8))}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims (List UInt8)}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)} {G : QB L → Dig}
    (hRo : (R G).decodeOut = decodeJointOutBytes gO Jg expand) (T : JTrace E R I JT J tags cfg first l segs G) :
    Block.CoreCanon T.outSeg.core ∧ StageFS.SlotsShape gO.g T.outSeg.core := by
  have h := T.hdecOut
  rw [hRo] at h
  obtain ⟨plain, -, -, hp, -, -⟩ := decodeJointOutBytes_some gO Jg expand _ _ _ _ _ _ h
  obtain ⟨hc, hsh⟩ := jcspo_dec_shape hgt hp
  exact ⟨hc, hsh.1, hsh.2.1⟩

end Dec

/-! ## 4. OUT-C's prover's operations: count and fit -/

section Fit

/-- The slot phase's operation count is the shape's (`full_shape` from the slot shape). -/
theorem jcspo_slots_len (P : Block.BlockParams) (core : Block.Core) (hsh : StageFS.SlotsShape P.geom core)
    (hgt : P.geom.slots.length = P.geom.terms.length) :
    (Block.fullOps P 0 core.slots).length = shapeLen P 0 P.geom.slots := by
  rw [ZK60.Exec.Link.fullOps_length]
  refine (full_shape P 0 core.slots P.geom.slots hsh.1 (fun i sp s hsp hs => ?_)).1
  have hi : i < P.geom.slots.length := (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨tt, htt⟩ : ∃ tt, P.geom.terms[i]? = some tt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact (hsh.2 i sp s tt hsp hs htt).1

/-- The slot phase fits `L` (`slots_fit`'s argument from the slot shape). -/
theorem jcspo_slots_fit (P : Block.BlockParams) (core : Block.Core) (L : ℕ) (hL81 : 81 ≤ L)
    (hsh : StageFS.SlotsShape P.geom core) (hgt : P.geom.slots.length = P.geom.terms.length)
    (hgeomL : ∀ k, k < P.geom.slots.length → 56 + 16 * ((Block.slotShape P k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms P k ≤ L) :
    ∀ op ∈ Block.fullOps P 0 core.slots, op.len ≤ L := by
  refine Block.fullOps_fit P L 0 core.slots (fun i q hq => ?_)
  have hi : i < P.geom.slots.length := by rw [← hsh.1]; exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨s, hs'⟩ : ∃ s, P.geom.slots[i]? = some s := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨tt, htt⟩ : ∃ tt, P.geom.terms[i]? = some tt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨-, h2, h3⟩ := hsh.2 i q s tt hq hs' htt
  have e1 : Block.slotShape P i = s := by rw [Block.slotShape, List.getD_eq_getElem?_getD, hs', Option.getD_some]
  have e2 : Block.slotTerms P i = tt := by rw [Block.slotTerms, List.getD_eq_getElem?_getD, htt, Option.getD_some]
  obtain ⟨hLr, hLt⟩ := hgeomL i hi
  rw [e1] at hLr
  rw [e2] at hLt
  exact ⟨Block.slotPreOps_len P (0 + i) q L hL81, scOps_len L _ hLr q.rounds h2, Block.termOp_len q _ L h3 hLt⟩

variable {L : ℕ} {SrcC FP Bytes InSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg StageSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **OUT-C's prover's operations fit `L` and number `hdrLen + 9 + shapeLen`**, `hdrLen` the fixed count
`|hdr| + 2 + inLen + jBlksLen … 26 + 2` (`jpre_length`). -/
theorem jcspo_fitlen (hL20 : 2 ^ 20 ≤ L) (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj), op.len ≤ L)
    (Vo : OutcV) (core : Block.Core) (hshO : StageFS.SlotsShape Vo.bp.geom core)
    (hgtO : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomLO : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L) :
    (∀ op ∈ Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 core.slots, op.len ≤ L)
      ∧ (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 core.slots).length
        = Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
          + shapeLen Vo.bp 0 Vo.bp.geom.slots := by
  refine ⟨fun op hop => ?_, ?_⟩
  · simp only [List.mem_append] at hop
    rcases hop with ((h | h) | h) | h
    · exact jpre_fit Rt mS (by omega) T hfitB ZK60.J.blocks op (List.mem_append_left _ h)
    · exact rtOutcFrame_fit Vo.stageIndex Vo.pub.wDigest L hL20 op h
    · exact StageFS.stageRootOps_len Vo.bp core 2 L (by omega) op h
    · exact jcspo_slots_fit Vo.bp core L (by omega) hshO hgtO hgeomLO op h
  · rw [List.length_append, List.length_append, List.length_append,
      jpre_length Rt mS cntA cntH hdefA hdefH hdecS T ZK60.J.blocks le_rfl, StageFS.stageRootOps_length,
      jcspo_slots_len Vo.bp core hshO hgtO]
    simp only [rtOutcFrame, List.length_cons, List.length_nil]

end Fit

/-! ## 5. OUT-C's doom on its prover, and OUT-C's knowledge term -/

section Pv

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **OUT-C's prover's log extends the common log.** -/
theorem jcspo_log {InSeg : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (decO0 : List UInt8 → Dig → Dig → Option (StageSeg × JointProof × Dig)) (Vo : OutcV) (nb : ℕ)
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    ∃ Rx, jcsPvLog (jcProver Adv (jcsRepO domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo nb))
        G = jcLg4 domain key hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx := by
  show ∃ Rx, ((jcProver Adv _).runLog G).2 = _
  rw [jcProver_log]
  obtain ⟨Rr, hR⟩ := jcsRepO_log_pre domain key hdr inOps inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo nb
    (Adv.run G) G
  refine ⟨Rr, ?_⟩
  rw [hR, ← List.append_assoc]
  show _ = ((Adv.bind (jcPreR domain key hdr stmtD0 st0 pos0 decIn0)).runLog G).2 ++ Rr
  rw [OC.runLog_bind]

/-- **OUT-C'S DOOM ON ITS PROVER, FROM THE FOUR-CUT RELATION** (S4b step 3, OUT-C). On every trace of J's run (segments
`jcSegs Adv`), if OUT-C's relation fails at the four-cut matrix `jcX4` (premise (d) `b ≤ 1` named), then OUT-C's prover
`jcProver Adv (jcsRepO …)` shows OUT-C's reading on its own transcript and OUT-C is doomed over its own log
(`RunRd.jcsr_outc_doom_run` at `Lg :=` the prover's log, `rest := []`; the relation transfers by `jcsp_jcXr`). -/
theorem jcspo_outc_doom_pv (U : K) (tag : MTag) (h64 : 64 ≤ L)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (b n0 rA rH e : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw L → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlc : 0 < Vo.bp.logCols)
    (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    -- the replay of the run (`jcsRepO_run`)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (decO0 : List UInt8 → Dig → Dig → Option (StageSeg × JointProof × Dig)) (hdo : ∀ G, (R G).decodeOut = decO0)
    (Adv : OC (QB L) Dig (List (List UInt8))) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G)
    (hfitB : ∀ j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hcanO : Block.CoreCanon T.outSeg.core) (hshO : StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G) :
    (∃ ch rs, StgRd key domain L (fun _ => Vo.bp) 2 ((Rt.preOps mS T ZK60.J.blocks).length + 2) OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          ZK60.J.blocks)).run G))
      (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) T.outSeg.core ch rs)
    ∧ StgDoomAtV U key domain P0 (fun _ => Vo.bp) 2 ((Rt.preOps mS T ZK60.J.blocks).length + 2) OutcV.bga hostOf
      (Exec.Block.absOfC (chainEncB key domain hs L hL)) Fst
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 ((Rt.preOps mS T ZK60.J.blocks).length + 2) ogStage.lc ogStage.h
        ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ Rt.rootPos))
      sshDgO e (shd_ΛO U tag h64 O ((Rt.preOps mS T ZK60.J.blocks).length + 2)) G
      (jcsPvLog (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0
        Vo ZK60.J.blocks)) G)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          ZK60.J.blocks)).run G)) := by
  have h99 : 99 ≤ L := le_trans (by norm_num) hL20
  obtain ⟨Rx, hRx⟩ := jcspo_log domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
    ZK60.J.blocks Adv G
  have hops : (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      ZK60.J.blocks)).run G
      = Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots := by
    rw [jcProver_run]
    exact jcsRepO_run Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Vo G T
      ZK60.J.blocks rfl
  have e2 := jcsp_jcXr xJ hs hL h99 Rt stmtD0 st0 pos0 hst hpos decIn0 hdi Adv G T
    (jcsPvLog (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      ZK60.J.blocks))) Rx hRx
  have hnot' : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
      (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL))
        (jcsPvLog (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC
          decO0 Vo ZK60.J.blocks))) E R (jcSegs Adv)) G := by
    unfold jcsOutRel at hnot ⊢
    rw [e2]
    exact hnot
  have h := jcsr_outc_doom_run U tag h64 hbij hU key domain hL20 (Exec.Block.absOfC (chainEncB key domain hs L hL)) O
    P0 Vi p epRoot Vo b n0 rA rH e xJ hostOf Fst hrA hP hgt hgeomO hsl hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt
    hlc hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn hceps Rt mtag mS hPm hgeom hdecS
    (jcsPvLog (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0
      Vo ZK60.J.blocks))) T hfitB hcanO hshO [] (by simp) hnot'
  rw [hops]
  simpa only [List.append_nil] using h

/-- **OUT-C'S KNOWLEDGE TERM AT THE FOUR-CUT CHAIN, UP TO THE PER-OUTCOME FACTS** (S4b step 3, OUT-C). On J's run with
segments `jcSegs Adv`, the probability that the run accepts, OUT-C's relation fails at the four-cut chain (J's matrix
`jcX4`; premise (d) `b ≤ 1` named), and OUT-C's prover `AO := jcProver Adv (jcsRepO … 26)` meets OUT-C's per-outcome facts
over its own log (`StgDefAtV` at `sshΦO … (jCsIOO U jcsEv xJ rootPos)`, `StgLkAtV` at `shd_ΛO`), at OUT-C's fixed header
length `H := |hdr| + 2 + inLen + jBlksLen (jBlkLen …) 26 + 2`, is at most OUT-C's define-draw bound plus OUT-C's LogUp
bound (`RunFSO`) at `AO`'s query budget `q = qa + (1 + (|hdr| + ((2 + inLen) + Σ_{j<26} qb j)))` and operation count
`ℓ = H + 9 + shapeLen Vo.bp 0 Vo.bp.geom.slots`. The doom is `jcspo_outc_doom_pv` at the slot polynomial `jcsfF0`
(no slot term, `RunDoom`). Named premises beyond the instance facts: `hcanT`, `hshT` (OUT-C's decoded core canonical
and of the stage's slot shape; `jcspo_canon_out` at J's decoder), `hfitT` (the blocks' fit; `JRunInst.jinst_hfitB` at
J's instance), `hn0`. -/
theorem jcspo_outc_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (b n0 rA rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hgeomLO : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlc : 0 < Vo.bp.logCols)
    (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hn0 : n0 ≤ Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + 8)
    (emax : ℕ) (he : ∀ k ∈ stgDrawing P0, sshDgO k ≤ emax)
    -- the replay of the run (`jcsRepO_run`, `jcsRepO_bounded`)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (decO0 : List UInt8 → Dig → Dig → Option (StageSeg × JointProof × Dig)) (hdo : ∀ G, (R G).decodeOut = decO0)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (hfitT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G) j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS (T.blk j hj),
        op.len ≤ L)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), Block.CoreCanon T.outSeg.core)
    (hshT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), StageFS.SlotsShape Vo.bp.geom T.outSeg.core) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J)
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        (jcSegs Adv) G
      ∧ ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G
      ∧ StgDefAtV U key domain P0 (fun _ => Vo.bp) 2
          (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) OutcV.bga
          (Block.absOfC (chainEncB key domain hs L hL))
          (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0
            (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc
            ogStage.h ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ Rt.rootPos)) G
          ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
            ZK60.J.blocks)).runLog G).2
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
              ZK60.J.blocks)).run G))
      ∧ StgLkAtV U key domain (fun _ => Vo.bp) 2
          (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) OutcV.bga
          (Block.absOfC (chainEncB key domain hs L hL))
          (shd_ΛO U tag h64 O (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2)) G
          ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
            ZK60.J.blocks)).runLog G).2
          (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
            ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
              ZK60.J.blocks)).run G)))
      ≤ ((((qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks, qb j)))) * emax
            + sqND (stgDefsV P0 2 (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2)
              (Block.absOfC (chainEncB key domain hs L hL))
              (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0
                (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc
                ogStage.h ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ Rt.rootPos)) sshDgO) : ℕ) : ℝ≥0∞)
          / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks, qb j)))
            + (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
              + shapeLen Vo.bp 0 Vo.bp.geom.slots) + 1) Dig
        + collBound (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks, qb j)))
            + (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
              + shapeLen Vo.bp 0 Vo.bp.geom.slots) + 1 + 1) Dig)
      + ((((qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks, qb j)))) * shdP_eO
            + 2 * shdP_eO : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks, qb j)))
            + (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
              + shapeLen Vo.bp 0 Vo.bp.geom.slots) + 1) Dig
        + collBound (qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks, qb j)))
            + (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
              + shapeLen Vo.bp 0 Vo.bp.geom.slots) + 1 + 1) Dig) := by
  have hA := jcProver_bounded hAdv (fun s => jcsRepO_bounded domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0
    decIn0 decF blkOC decO0 Vo qb hblkB ZK60.J.blocks s)
  have hpos8 : Rt.rootPos < Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + 8 := by
    unfold JRt.rootPos
    omega
  have h1 := jcsf_outc_defs_bound U hU hK2 hbij key domain hs hL hL64 tag h64 P0 (fun _ => Vo) b n0
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
    ogStage.Q ogStage.e rA rH xJ Rt.rootPos hpos8 hn0 (fun _ => hP) (fun _ => hlt) emax he hgt hgeomO
    (fun o : List Op => o)
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
      + shapeLen Vo.bp 0 Vo.bp.geom.slots) _
    (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      ZK60.J.blocks)) hA
  have h2 := jcsf_outc_lk_bound U hU hK2 key domain hs hL hL64 tag h64 O
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) (fun _ => Vo.bp) OutcV.bga
    (fun o : List Op => o)
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
      + shapeLen Vo.bp 0 Vo.bp.geom.slots) _
    (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      ZK60.J.blocks)) hA
  refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans (add_le_add h1 h2))
  intro G hG
  rw [Set.mem_ofPred_eq] at hG
  obtain ⟨hacc, hnot, hDV, hLV⟩ := hG
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  have hops : (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      ZK60.J.blocks)).run G
      = Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots := by
    rw [jcProver_run]
    exact jcsRepO_run Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Vo G T
      ZK60.J.blocks rfl
  obtain ⟨hfit, hlen⟩ := jcspo_fitlen hL20 Rt mS cntA cntH hdefA hdefH hdecS T (hfitT G T) Vo T.outSeg.core
    (hshT G T) hgt hgeomLO
  have hlenP : (Rt.preOps mS T ZK60.J.blocks).length + 2
      = Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 := by
    rw [jpre_length Rt mS cntA cntH hdefA hdefH hdecS T ZK60.J.blocks le_rfl]
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcspo_outc_doom_pv U tag h64 hbij hU key domain hs hL hL20 O P0 Vi p epRoot Vo b
    n0 rA rH shdP_eO xJ (fun _ => []) (jcsfF0 U P0 (fun _ => [])) hrA hP hgt hgeomO hsl hGb hOL hllo hldo hdB hlift
    htB hbo hdPad hlt hlc hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn hceps Rt mtag mS hPm hgeom
    hdecS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Adv T (hfitT G T)
    (hcanT G T) (hshT G T) hnot
  rw [hlenP] at hrd hdoom
  have hfit' : ∀ op ∈ (fun o : List Op => o) ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0
      pos0 decIn0 decF blkOC decO0 Vo ZK60.J.blocks)).run G), op.len ≤ L := by
    intro op hop
    have hop' : op ∈ Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots := by
      rw [← hops]; exact hop
    exact hfit op hop'
  have hlen' : ((fun o : List Op => o) ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0
      decIn0 decF blkOC decO0 Vo ZK60.J.blocks)).run G)).length
      ≤ Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
        + shapeLen Vo.bp 0 Vo.bp.geom.slots := by
    exact le_of_eq ((congrArg List.length hops).trans hlen)
  rcases jcsf_doom2 U key domain P0 (fun _ => Vo.bp) 2
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) OutcV.bga (fun _ => []) _
    _ sshDgO shdP_eO _ G _ _ hdoom _ _ ch rs hrd with hd | hd
  · left
    exact ⟨hfit', hlen', _, _, ch, rs, hrd, hd, hDV⟩
  · right
    exact ⟨hfit', hlen', _, _, ch, rs, hrd, hd, hLV⟩

end Pv

/-! ## 6. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO (jcsf_termO_lt_one)

/-- `256` is not a byte of the base field. -/
theorem jcspo_256_not_byte : ¬ IsByte ((256 : ℕ) : GF) := by
  rintro ⟨j, hj⟩
  rw [ZMod.natCast_eq_natCast_iff'] at hj
  have h1 : 256 % gP = 256 := Nat.mod_eq_of_lt (by unfold gP; norm_num)
  have h2 : (j : ℕ) % gP = j := Nat.mod_eq_of_lt (lt_trans j.isLt (by unfold gP; norm_num))
  rw [h1, h2] at hj
  have := j.isLt
  omega

/-- **A DOOMED OUT-C LOGUP STATE** (owed since step 2c): over `GF`, at OUT-C's LogUp predicate `stgLkOut` (the form
`shd_ΛO` instantiates: byte lookups of the `A_out` limb plane and the six `D_o` pair helpers) with the limb plane
constantly `256` (not a byte), the empty LogUp state is doomed at every log and header: `stgLkSqV`'s state at OUT-C's
`m = 2`, window `hdrLen + 4` and round bound `shdP_eO` fails before its first challenge. -/
theorem jcspo_lk_doom_fix (hdrLen : ℕ) (Lg : List (QB 64 × Dig)) (hdr : List (TItem × Dig)) :
    ¬ (stgLkSqV 2 hdrLen shdP_eO (fun _ => none)
      (stgLkOut (K := GF) (Lq := 64) (fun _ _ => ((256 : ℕ) : GF)) (fun _ _ _ => 0) (fun _ _ => 0))).St Lg hdr [] := by
  intro h
  obtain ⟨hA, -⟩ := h
  exact jcspo_256_not_byte (hA fun _ => false)

/-- The component's non-vacuity (gate convention): a doomed OUT-C LogUp state at a concrete instance (the doom
conjunct of `jcspo_outc_bound`'s LogUp half has a member, `jcspo_lk_doom_fix`), and the OUT-C LogUp bound's leading
term at `q = 2^64` evaluates below `1` (`jcsf_termO_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (QB 64 × Dig) × List (TItem × Dig)
  premises x := ¬ (stgLkSqV 2 0 shdP_eO (fun _ => none)
      (stgLkOut (K := GF) (Lq := 64) (fun _ _ => ((256 : ℕ) : GF)) (fun _ _ _ => 0) (fun _ _ => 0))).St
      x.1 x.2 []
  honestAccepts _ := ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
    (((2 ^ 64 * shdP_eO + 2 * shdP_eO : ℕ) : ℕ) : ℝ≥0∞) / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], []), jcspo_lk_doom_fix 0 [] [], fun K _ _ _ hK2 => jcsf_termO_lt_one (K := K) hK2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO
