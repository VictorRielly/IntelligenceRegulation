/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the replay R1: **the run's operations before block `k`
as an oracle computation, and the replay premise `hrep` of `jrun_knowledge_oc` reduced to ONE BLOCK's local premise.**

`jrun_knowledge_oc` (`Adv.lean`) asks for a replay `rep k` whose output, on the adversary's segments, is the run's
operations before block `k` and block `k`'s decoded frame, on every trace (`hrep`). Here `rep k := jcRep … k` is
CONSTRUCTED: the fresh keyed transcript (one query, `jcNewOC`), the run header (`jOpsOC`), segment 0 decoded against
the header's binding digest and position tag, `bind_root` and IN-C's operations (`jOpsOC`, capped at their fixed
count `2 + inLen`), then block by block (`jcLoop`): the frame decoded at the transcript's position tag and a per-block
oracle computation `blkOC j fr t` returning the block's operations and the transcript after it; finally block `k`'s
frame. The verifier's components it reads are oracle-independent (`st0`, `pos0`, `decIn0`, `decF`, `stmtD0`,
`bdig0`, each pinned by a component equation).

`jcRep_run` proves `hrep` for every trace from ONE local premise `hblk`: on every accepted block stage (`BlockRun`)
the per-block computation returns that block's `pb-run-*` absorbs with `jBlkOps` and the transcript after the block.
`hblk` is about a single block verifier at a single incoming transcript; it is what the concrete per-block mirror
(the frame-determined operations by `jOpsOC`, the slot loop's claim values and the block tower's terminal) discharges
(record, step R2). `jcRep_bounded`: the replay asks at most `1 + |hdr| + (2 + inLen) + Σ_{j<k} qb j` queries.

`jrun_knowledge_rep`: `jrun_knowledge_oc` with `rep := jcRep …`, `hrep` DISCHARGED (`jcRep_run`), `hrepB`
DISCHARGED (`jcRep_bounded`); added: `hblk`, `hblkB` (the per-block budget `qb j`) and three component equations of
the same kind as `hRd` (`(R G).state = st0`, `(R G).pos = pos0`, `(R G).decodeIn = decIn0`: the run's binding digest,
position tag and IN-C decoder do not read the oracle). `jrun_knowledge_m5`, `_c1`, `_c2`, `_oc` are untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a concrete replay (`L = 64`, empty header and IN-C, a decoder that
always accepts) outputs `bind_root`'s two absorbs, block 0's `pb-run-*` absorbs and the decoded frame (`ncJcRep_run`);
its budget `1 + 0 + 2 + 0` is an UPPER bound (`ncJcRep_bounded`): at `L = 64` only the initial 12-byte start message
is actually queried (both `bind_root` absorbs, 104 and 99 bytes, exceed `L` and take the zero digest without a query),
and the replay is NOT bounded by `0` (`ncJcRep_not_bounded0`). The fixture is at block 0: it does not exercise the
earlier-block loop (a loop fixture is owed once the per-block computation is constructed, step R2).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Adv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Replay

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc)
open scoped ENNReal

/-! ## 1. The replay -/

section Rep

variable {L : ℕ}

/-- **The fresh keyed transcript by one query** (`Tr.newKeyed` under `liftH`). -/
def jcNewOC (domain : List UInt8) (key : Option Dig) : OC (QB L) Dig Tr :=
  if h : (startMsg domain).length ≤ L then .ask (key, ⟨startMsg domain, h⟩) fun d => .ret ⟨d, 0, key⟩
  else .ret ⟨zeroDig, 0, key⟩

theorem jcNewOC_run (domain : List UInt8) (key : Option Dig) (G : QB L → Dig) :
    (jcNewOC domain key).run G = Tr.newKeyed (liftH G) domain key := by
  unfold jcNewOC Tr.newKeyed
  by_cases h : (startMsg domain).length ≤ L
  · simp only [h, ↓reduceDIte, OC.run, liftH]
  · simp only [h, ↓reduceDIte, OC.run, liftH]

theorem jcNewOC_bounded (domain : List UInt8) (key : Option Dig) : (jcNewOC (L := L) domain key).Bounded 1 := by
  unfold jcNewOC
  split_ifs
  · exact fun _ => trivial
  · trivial

/-- `jOpsOC` capped at `n` operations: at most `n` queries on every input. -/
def jcOpsN (n : ℕ) (t : Tr) (ops : List Op) : OC (QB L) Dig Tr := jOpsOC t (ops.take n)

theorem jcOpsN_bounded (n : ℕ) (t : Tr) (ops : List Op) : (jcOpsN (L := L) n t ops).Bounded n :=
  jOpsOC_bounded _ _ n (List.length_take_le n ops)

theorem jcOpsN_run (G : QB L → Dig) (n : ℕ) (t : Tr) (ops : List Op) (h : ops.length ≤ n) :
    (jcOpsN n t ops).run G = runOps (liftH G) t ops := by
  rw [jcOpsN, List.take_of_length_le h, jOpsOC_run]

variable {Bytes : Type}

/-- **The replay's block loop**: from the transcript and operations entering block `0`, for each block `j < n`, the
frame decoded at the transcript's position tag (segment `j + 1`, binding `b`) and the block's computation `blkOC`;
unchanged where a segment or a frame is missing. -/
def jcLoop (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig)) (pos0 : Tr → Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes)
    (x : Tr × List Op) : ℕ → OC (QB L) Dig (Tr × List Op)
  | 0 => .ret x
  | j + 1 => (jcLoop decF pos0 b blkOC segs x j).bind fun y =>
      match segs[j + 1]? with
      | none => .ret y
      | some raw =>
        match decF j raw b (pos0 y.1) with
        | none => .ret y
        | some d => (blkOC j d.1 y.1).bind fun z => .ret (z.2, y.2 ++ z.1)

theorem jcLoop_bounded (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (pos0 : Tr → Dig) (b : Dig) (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (qb : ℕ → ℕ) (hB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (segs : List Bytes) (x : Tr × List Op) :
    ∀ n, (jcLoop decF pos0 b blkOC segs x n).Bounded (∑ j ∈ Finset.range n, qb j)
  | 0 => trivial
  | n + 1 => by
    rw [Finset.sum_range_succ]
    refine OC.Bounded.bind (jcLoop_bounded decF pos0 b blkOC qb hB segs x n) fun y => ?_
    split
    · trivial
    · split
      · trivial
      · rename_i d _
        have := OC.Bounded.bind (k := fun z : List Op × Tr => (OC.ret (z.2, y.2 ++ z.1) : OC (QB L) Dig _)) (q := 0)
          (hB n d.1 y.1) (fun _ => (trivial : OC.Bounded (.ret _) 0))
        simpa using this

variable {InSeg : Type}

/-- **The replay of the run before block `k`** (`classify_joint_run.rs:16-82` up to block `k`'s frame): the fresh
keyed transcript, the run header, segment 0 decoded (`decIn0`) against the header's binding digest and position tag,
`bind_root` and IN-C's operations (capped at `2 + inLen`), the block loop, block `k`'s frame decoded; the output is
the operations with block `k`'s `pb-run-*` absorbs and the frame (the default `o0` where a segment or a decode is
missing). -/
def jcRep (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (k : ℕ)
    (segs : List Bytes) : OC (QB L) Dig JOut :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    match segs[0]? with
    | none => .ret o0
    | some raw0 =>
      match decIn0 raw0 (st0 t0) (pos0 t0) with
      | none => .ret o0
      | some d =>
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).bind fun t1 =>
          (jcLoop decF pos0 (st0 t0) blkOC segs (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) k).bind
            fun y =>
              match segs[k + 1]? with
              | none => .ret o0
              | some raw =>
                match decF k raw (st0 t0) (pos0 y.1) with
                | none => .ret o0
                | some e => .ret ((y.2 ++ jStageOps k (bdig0 k), e.1.2), e.1.1)

/-- **The replay's query budget**: one for the fresh transcript, the header's, `bind_root`'s and IN-C's `2 + inLen`,
each earlier block's `qb j`. -/
theorem jcRep_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (qb : ℕ → ℕ) (hB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (k : ℕ) (segs : List Bytes) :
    (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k segs).Bounded
      (1 + (hdr.length + ((2 + inLen) + ∑ j ∈ Finset.range k, qb j))) := by
  refine OC.Bounded.bind (jcNewOC_bounded domain key) fun tn => ?_
  refine OC.Bounded.bind (jOpsOC_bounded tn hdr _ le_rfl) fun t0 => ?_
  split
  · trivial
  · split
    · trivial
    · refine OC.Bounded.bind (jcOpsN_bounded _ _ _) fun t1 => ?_
      rw [← Nat.add_zero (∑ j ∈ Finset.range k, qb j)]
      refine OC.Bounded.bind (jcLoop_bounded decF pos0 (st0 t0) blkOC qb hB segs _ k) fun y => ?_
      split
      · trivial
      · split <;> trivial

end Rep

/-! ## 2. The replay on a trace -/

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **One block's local replay premise**: on every accepted block stage, the block's computation at the stage's
frame and incoming transcript returns the stage's `pb-run-*` absorbs with its operations (`jBlkOps`) and the
transcript after the stage. -/
def JcBlkRep (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (mS : ℕ → ℕ)
    (bdig0 : ℕ → Dig) (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) : Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg first) s b j tr c tr' c'),
    (blkOC j Bk.fr tr).run G = (jStageOps j (bdig0 j) ++ jBlkOps (liftH G) J tags cfg first mS Bk, tr')

/-- The run's operations of blocks `0, …, n − 1` on a trace. -/
def jcBlksOps (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G)
    (n : ℕ) : List Op :=
  (List.range n).flatMap fun j =>
    if hj : j < ZK60.J.blocks then jStageOps j (Rt.bdig G j) ++ jBlkOps (liftH G) J tags cfg first mS (T.blk j hj)
    else []

/-- **The block loop replays the blocks of a trace**: entering block `n ≤ 26` it holds the trace's transcript and
the operations before it. -/
theorem jcLoop_trace (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0)
    (pos0 : Tr → Dig) (st0 : Tr → Dig) (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRep R J tags cfg first mS bdig0 blkOC)
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) (ops0 : List Op) :
    ∀ n, n ≤ ZK60.J.blocks →
      (jcLoop decF pos0 (st0 T.tr0) blkOC (segs G) ((T.st 0).1, ops0) n).run G
        = ((T.st n).1, ops0 ++ jcBlksOps Rt mS T n)
  | 0, _ => by simp [jcLoop, OC.run, jcBlksOps]
  | n + 1, hn => by
    have hn' : n < ZK60.J.blocks := hn
    have ih := jcLoop_trace Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T ops0 n (Nat.le_of_lt hn')
    have hraw := (T.blk n hn').hraw
    have hdec : decF n (T.blk n hn').raw (st0 T.tr0) (pos0 (T.st n).1)
        = some ((T.blk n hn').fr, (T.blk n hn').fin) := by
      rw [← hst G, ← hpos G, ← hdf G]
      exact (T.blk n hn').hdec
    rw [jcLoop, OC.run_bind, ih]
    dsimp only
    rw [hraw]
    dsimp only
    rw [hdec]
    dsimp only
    rw [OC.run_bind, hblk G (segs G) _ n hn' _ _ _ _ (T.blk n hn')]
    simp only [OC.run, jcBlksOps, List.range_succ, List.flatMap_append, List.flatMap_singleton, hn', ↓reduceDIte,
      List.append_assoc, hbd G]

/-- **THE REPLAY MEETS `hrep` ON EVERY TRACE**: with the run's binding digest, position tag, IN-C decoder and frame
decoder oracle-independent, the statement and block digests fixed, and the per-block premise `hblk`, the replay's
output is the run's operations before block `k`, block `k`'s `pb-run-*` absorbs and the decoded frame. -/
theorem jcRep_run (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0) (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRep R J tags cfg first mS bdig0 blkOC) (o0 : JOut)
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k (segs G)).run G
      = ((Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1) := by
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
  have hl := jcLoop_trace Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T
    (Rt.hdr ++ jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg) k (Nat.le_of_lt hk)
  have hraw := (T.blk k hk).hraw
  have hdec : decF k (T.blk k hk).raw (st0 T.tr0) (pos0 (T.st k).1) = some ((T.blk k hk).fr, (T.blk k hk).fin) := by
    rw [← hst G, ← hpos G, ← hdf G]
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
  simp only [OC.run, JRt.preOps, jcBlksOps, hsd G, hst G, hbd G, List.append_assoc]

end Trace

/-! ## 3. Run soundness with the constructed replay -/

section RunRep

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE WITH THE REPLAY CONSTRUCTED** (D102 step 7, J7 closure, R1):
`jrun_knowledge_oc` with block `k`'s replay `jcRep … k` (the fresh transcript, the header, segment 0, `bind_root`,
IN-C, the block loop over the per-block computations `blkOC`, block `k`'s frame), its correctness `hrep` DISCHARGED
(`jcRep_run`) from the per-block premise `hblk` (`JcBlkRep`), and its budget `hrepB` DISCHARGED (`jcRep_bounded`):
block `k`'s prover asks at most `qa + (1 + (|hdr| + ((2 + inLen) + Σ_{j<k} qb j)))` queries. Added beside
`jrun_knowledge_oc`'s hypotheses: `hblk`, `hblkB` (each block computation within `qb j`), and the component
equations `hRst`, `hRpos`, `hRdi` (the binding digest, position tag and IN-C decoder are oracle-independent). -/
theorem jrun_knowledge_rep (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64)
    {Hdr : Type} (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW) (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (I : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) stmtD0)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (hEv : ∀ G, (R G).evalClaims = jEvalClaims)
    -- the run's binding digest, position tag and IN-C decoder do not read the oracle
    (st0 pos0 : Tr → Dig) (hRst : ∀ G, (R G).state = st0) (hRpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) (hRdi : ∀ G, (R G).decodeIn = decIn0)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (l : ℕ)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : ∀ k, (bi k).hdrLen = (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs).hdrLen
      (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH) k)
    -- block `k`'s prover: the adversary, then the replay `jcRep … k` over the per-block computations `blkOC`
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j))
    (hblk : JcBlkRep R (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags
      (jCfgV2 kOpen nttLog) first (fun _ => 23) bdig0 blkOC)
    (o0 : JOut)
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key (ZK60.ProtocolClassify.clsHdrOf hw s)
      (fun seg => ZK60.Exec.Link.stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
      (jIncPart p).len stmtD0 bdig0 st0 pos0 decIn0
      (jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand maxTower) blkOC o0 k))
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJf εJl εIn εOut : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    (W2GoodJ : (QB L → Dig) → Prop)
    (hFirstJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ W2GoodJ G ∧ ¬ WideOK E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G) ≤ εJf)
    (hLaterJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G ∧ ¬ W2GoodJ G) ≤ εJl)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs) G
      ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs) G
      ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < ZK60.J.blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (π : K → GF) (ix : Ct × Cw → ℕ)
    {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (hdec : ∀ k < ZK60.J.blocks, JcDec key domain k (bi k))
    (f : ∀ k, k < ZK60.J.blocks → JcBlk U key domain hs hL (by omega) fams π ix ιL πL κL k (bi k)
      (qa + (1 + ((ZK60.ProtocolClassify.clsHdrOf hw s).length + ((2 + (jIncPart p).len)
        + ∑ j ∈ Finset.range k, qb j)))))
    (hXs : ∀ k (hk : k < ZK60.J.blocks), ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G →
      (f k hk).Xc (bcu key domain hs hL (bi k) G) (brt (bi k) G) = jcXr xJ absOf Lg E R (jcSegs Adv) G)
    (csAH : ℕ → Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k (hk : k < ZK60.J.blocks), (bi k).csX = withIO U ev k (csAH k) (f k hk).Xc) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G ∧ InSat G ∧ OutSat G ∧ (∀ k < ZK60.J.blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi (jcXr xJ absOf Lg E R (jcSegs Adv)) G))
      ≤ (εJf + εJl) + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k
          + (if h : k < ZK60.J.blocks then (f k h).eM else 0) + (if h : k < ZK60.J.blocks then (f k h).eSc else 0)
          + (if h : k < ZK60.J.blocks then (f k h).eRel else 0) + (if h : k < ZK60.J.blocks then (f k h).eLk else 0))
        + ∑ k ∈ Finset.range ZK60.J.blocks, (if h : k < ZK60.J.blocks then (f k h).eIO else 0) :=
  jrun_knowledge_oc U hU hK2 key domain hs hL hL20 hL64 hw s hhf tag ioIn ioOut checkOpening Rp srcEval tags kOpen
    nttLog first lim mLim expand maxTower Vi p Gs I cx0 epRoot Vo stmtD0 bdig0 E R hE hRb hRs hRd hEv JT l Adv qa hAdv
    ev xJ absOf Lg epX fams hF hW h24 bi hjp hhl _
    (fun k => 1 + ((ZK60.ProtocolClassify.clsHdrOf hw s).length + ((2 + (jIncPart p).len)
      + ∑ j ∈ Finset.range k, qb j)))
    (fun k sg => jcRep_bounded domain key _ _ _ stmtD0 bdig0 st0 pos0 decIn0 _ blkOC o0 qb hblkB k sg) hbiA
    (fun G T k hk => jcRep_run (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0)
      (fun _ => bdig0) E R hE hRb hRs) (fun _ => 23) stmtD0 (fun _ => rfl) bdig0 (fun _ => rfl) st0 pos0 hRst hRpos
      decIn0 hRdi _ hRd blkOC hblk o0 G T k hk)
    InSat OutSat εJf εJl εIn εOut εfirst εlater W2GoodJ hFirstJ hLaterJ hIn hOut hFirst hLater π ix hdec f hXs csAH hcs

end RunRep

/-! ## 4. Non-vacuity -/

section NonVac

/-- The fixture's frame core: zero roots, no slots, empty openings. -/
def ncCore : Core := ⟨zeroDig, zeroDig, zeroDig, [], ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩⟩

/-- The fixture's replay (`L = 64`): empty header and IN-C, a segment-0 decoder that always returns root `zeroDig`,
a frame decoder that always returns the frame `fr`, no block computation needed (`k = 0`). -/
def ncJcRep (fr : Core × Option (List UInt8)) (o0 : JOut) : List (List UInt8) → OC (QB 64) Dig JOut :=
  jcRep (Bytes := List UInt8) (InSeg := Unit) [] none [] (fun _ => []) 0 (fun _ => zeroDig) (fun _ => zeroDig)
    (fun _ => zeroDig) (fun _ => zeroDig) (fun _ _ _ => some ((), zeroDig, zeroDig))
    (fun _ _ _ _ => some (fr, zeroDig)) (fun _ _ t => .ret ([], t)) o0 0

/-- **The replay outputs `bind_root`'s two absorbs, block 0's `pb-run-*` absorbs and the decoded frame.** -/
theorem ncJcRep_run (fr : Core × Option (List UInt8)) (o0 : JOut) (G : QB 64 → Dig) :
    (ncJcRep fr o0 [[], []]).run G
      = ((jBindOps zeroDig zeroDig ++ jStageOps 0 zeroDig, fr.2), fr.1) := by
  simp [ncJcRep, jcRep, OC.run_bind, jcLoop, OC.run]

theorem ncJcRep_bounded (fr : Core × Option (List UInt8)) (o0 : JOut) (sg : List (List UInt8)) :
    (ncJcRep fr o0 sg).Bounded 3 :=
  OC.Bounded.mono (jcRep_bounded (L := 64) (Bytes := List UInt8) (InSeg := Unit) [] none [] (fun _ => []) 0
    (fun _ => zeroDig) (fun _ => zeroDig) (fun _ => zeroDig) (fun _ => zeroDig) (fun _ _ _ => some ((), zeroDig, zeroDig))
    (fun _ _ _ _ => some (fr, zeroDig)) (fun _ _ t => .ret ([], t)) o0 (fun _ => 0) (fun _ _ _ => trivial) 0 sg)
    (by simp)

/-- **Failure fixture**: the replay is NOT bounded by `0` queries (it asks for the fresh transcript). -/
theorem ncJcRep_not_bounded0 (fr : Core × Option (List UInt8)) (o0 : JOut) (sg : List (List UInt8)) :
    ¬ (ncJcRep fr o0 sg).Bounded 0 := by
  have h : (startMsg []).length ≤ 64 := by decide
  simp [ncJcRep, jcRep, jcNewOC, h, OC.bind, OC.Bounded]

/-- The component's non-vacuity (gate convention): the concrete replay outputs the header operations, block 0's
`pb-run-*` absorbs and the decoded frame, is bounded by the upper budget `1 + 0 + 2 + 0` (one real query: the start
message), and is not bounded by `0`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (Core × Option (List UInt8)) × JOut
  premises _ := True
  honestAccepts x := (∀ G : QB 64 → Dig, (ncJcRep x.1 x.2 [[], []]).run G
      = ((jBindOps zeroDig zeroDig ++ jStageOps 0 zeroDig, x.1.2), x.1.1))
    ∧ (ncJcRep x.1 x.2 [[], []]).Bounded 3 ∧ ¬ (ncJcRep x.1 x.2 [[], []]).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((ncCore, none), (([], none), ncCore)), trivial, ncJcRep_run _ _, ncJcRep_bounded _ _ _,
    ncJcRep_not_bounded0 _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
