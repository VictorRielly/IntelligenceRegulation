/-
D102 step 7, lane J7 closure, session 18, option (A) piece 5 (Neon 2026-12-05T06:45:00Z): **the replay with the
verifier's oracle-reading components as oracle computations** (`jcRepOC`), its verifier queries counted.

`Replay.jcRep` reads the run's position tag and decoders as ORACLE-FREE functions (`pos0`, `decIn0`, `decF`); at J's
installed record they read the oracle (finding 06:42:26Z). `jcRepOC` is the same replay with these three components
oracle computations (`posC`, `decInC`, `decFC`; at the installed record `PosOC.posOC`, `DecIO.jDecInOC`/`decInOC`,
`DecOC.decFrameOC`):

* `jcLoopOC`, `jcRepOC` (the position tag asked before each decode, as the verifier does);
* **`jcRepOC_run`**: at an oracle `G`, the computation's value IS `jcRep`'s at the components' values at `G`
  (`pos0 := fun t => (posC t).run G`, …) — so every VALUE fact about `jcRep` at one oracle transfers;
* **`jcRepOC_bounded`**: `1 + |hdr| + (bP + bI) + (2 + inLen) + Σ_{j<k} (bP + bF j + qb j) + (bP + bF k)` queries (the
  verifier's position-tag and decoder queries counted);
* the replay on a trace with POINTWISE component equations (`jcLoop_traceP`, `jcRep_runP`: `BridgeH.Rep4`'s
  `jcLoop_traceH` / `jcRep_runH` with each `∀ G` component equation asked only at the trace's own oracle, which is all
  their proofs read), and **`jcRepOC_runH`**: on every trace at `G` of the H-tower, `jcRepOC`'s output is the run's
  operations before block `k` and block `k`'s frame (`hrep` for the oracle replay), from the run equations at `G`
  (`(R G).pos = fun t => (posC t).run G`, `(R G).decodeIn = …`, `(R G).decodeFrame = …`), which the installed record
  meets (`PosOC.posOC_run`, `DecIO.decInOC_run` / `jDecInOC_run`, `DecOC.decFrameOC_run`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64`, with the installed position tag `posOC` and an IN-C
decoder refusing every segment, the replay on one segment returns its default output, is bounded by its budget, and
is NOT bounded by `2` (`fxRep_not_bounded2`): the start query AND the two position-tag squeezes are asked (the
oracle-free replay `Replay.ncJcRep` asks only the start query).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosOC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open scoped ENNReal

/-! ## 1. The replay with oracle components -/

section Rep

variable {L : ℕ} {Bytes InSeg : Type}

/-- **The block loop with the position tag and the frame decoder asked**: as `Replay.jcLoop`, the position tag of the
transcript (`posC`), then the frame decoded at it (`decFC`), then the block's computation. -/
def jcLoopOC (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes)
    (x : Tr × List Op) : ℕ → OC (QB L) Dig (Tr × List Op)
  | 0 => .ret x
  | j + 1 => (jcLoopOC decFC posC b blkOC segs x j).bind fun y =>
      match segs[j + 1]? with
      | none => .ret y
      | some raw => (posC y.1).bind fun p => (decFC j raw b p).bind fun od =>
        match od with
        | none => .ret y
        | some d => (blkOC j d.1 y.1).bind fun z => .ret (z.2, y.2 ++ z.1)

/-- **The replay of the run before block `k` with the verifier's oracle-reading components asked** (`Replay.jcRep`
with `posC`, `decInC`, `decFC`). -/
def jcRepOC (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (k : ℕ)
    (segs : List Bytes) : OC (QB L) Dig JOut :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    match segs[0]? with
    | none => .ret o0
    | some raw0 => (posC t0).bind fun p0 => (decInC raw0 (st0 t0) p0).bind fun od =>
      match od with
      | none => .ret o0
      | some d =>
        (jcOpsN (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).bind fun t1 =>
          (jcLoopOC decFC posC (st0 t0) blkOC segs (t1, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) k).bind
            fun y =>
              match segs[k + 1]? with
              | none => .ret o0
              | some raw => (posC y.1).bind fun p => (decFC k raw (st0 t0) p).bind fun oe =>
                match oe with
                | none => .ret o0
                | some e => .ret ((y.2 ++ jStageOps k (bdig0 k), e.1.2), e.1.1)

theorem jcLoopOC_run (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes)
    (x : Tr × List Op) :
    ∀ n, (jcLoopOC decFC posC b blkOC segs x n).run G
      = (jcLoop (fun j r b p => (decFC j r b p).run G) (fun t => (posC t).run G) b blkOC segs x n).run G
  | 0 => rfl
  | n + 1 => by
    rw [jcLoopOC, jcLoop, OC.run_bind, OC.run_bind, jcLoopOC_run G decFC posC b blkOC segs x n]
    rcases segs[n + 1]? with _ | raw
    · rfl
    · simp only [OC.run_bind]
      rcases (decFC n raw b ((posC ((jcLoop (fun j r b p => (decFC j r b p).run G) (fun t => (posC t).run G) b
        blkOC segs x n).run G).1).run G)).run G with _ | d
      · rfl
      · rfl

/-- **The value at an oracle**: `jcRepOC`'s value at `G` is `jcRep`'s at the components' values at `G`. -/
theorem jcRepOC_run (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (k : ℕ)
    (segs : List Bytes) :
    (jcRepOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 k segs).run G
      = (jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 (fun t => (posC t).run G)
          (fun r b s => (decInC r b s).run G) (fun j r b p => (decFC j r b p).run G) blkOC o0 k segs).run G := by
  unfold jcRepOC jcRep
  simp only [OC.run_bind]
  rcases segs[0]? with _ | raw0
  · rfl
  · simp only [OC.run_bind]
    rcases (decInC raw0 (st0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G))
      ((posC ((jOpsOC ((jcNewOC domain key).run G) hdr).run G)).run G)).run G with _ | d
    · rfl
    · simp only [OC.run_bind, jcLoopOC_run]
      rcases segs[k + 1]? with _ | raw
      · rfl
      · simp only [OC.run_bind]
        rcases (decFC k raw (st0 ((jOpsOC ((jcNewOC domain key).run G) hdr).run G)) _).run G with _ | e
        · rfl
        · rfl

theorem jcLoopOC_bounded
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bP : ℕ) (bF qb : ℕ → ℕ)
    (hP : ∀ t, (posC t).Bounded bP) (hF : ∀ j r b p, (decFC j r b p).Bounded (bF j))
    (hB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (segs : List Bytes) (x : Tr × List Op) :
    ∀ n, (jcLoopOC decFC posC b blkOC segs x n).Bounded (∑ j ∈ Finset.range n, (bP + (bF j + qb j)))
  | 0 => trivial
  | n + 1 => by
    rw [Finset.sum_range_succ]
    refine OC.Bounded.bind (jcLoopOC_bounded decFC posC b blkOC bP bF qb hP hF hB segs x n) fun y => ?_
    rcases segs[n + 1]? with _ | raw
    · trivial
    · refine OC.Bounded.bind (hP _) fun p => OC.Bounded.bind (hF n raw b p) fun od => ?_
      rcases od with _ | d
      · trivial
      · have := OC.Bounded.bind (k := fun z : List Op × Tr => (OC.ret (z.2, y.2 ++ z.1) : OC (QB L) Dig _)) (q := 0)
          (hB n d.1 y.1) (fun _ => trivial)
        simpa using this

/-- **The oracle replay's budget**: the fresh transcript, the header, segment 0's position tag and decoder, `bind_root`
and IN-C, each earlier block's position tag, frame decoder and computation, block `k`'s position tag and decoder. -/
theorem jcRepOC_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut)
    (bP bI : ℕ) (bF qb : ℕ → ℕ) (hP : ∀ t, (posC t).Bounded bP) (hI : ∀ r b s, (decInC r b s).Bounded bI)
    (hF : ∀ j r b p, (decFC j r b p).Bounded (bF j)) (hB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (k : ℕ)
    (segs : List Bytes) :
    (jcRepOC domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 k segs).Bounded
      (1 + (hdr.length + (bP + (bI + ((2 + inLen) + (∑ j ∈ Finset.range k, (bP + (bF j + qb j))
        + (bP + (bF k + 0)))))))) := by
  refine OC.Bounded.bind (jcNewOC_bounded domain key) fun tn => ?_
  refine OC.Bounded.bind (jOpsOC_bounded tn hdr _ le_rfl) fun t0 => ?_
  rcases segs[0]? with _ | raw0
  · trivial
  · refine OC.Bounded.bind (hP t0) fun p0 => OC.Bounded.bind (hI raw0 (st0 t0) p0) fun od => ?_
    rcases od with _ | d
    · trivial
    · refine OC.Bounded.bind (jcOpsN_bounded _ _ _) fun t1 => ?_
      refine OC.Bounded.bind (jcLoopOC_bounded decFC posC (st0 t0) blkOC bP bF qb hP hF hB segs _ k) fun y => ?_
      rcases segs[k + 1]? with _ | raw
      · trivial
      · refine OC.Bounded.bind (hP y.1) fun p => OC.Bounded.bind (hF k raw (st0 t0) p) fun oe => ?_
        rcases oe with _ | e
        · trivial
        · trivial

end Rep

/-! ## 2. The replay on a trace, with POINTWISE component equations -/

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP}
  {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- **The block loop on a trace at `G`** (`Rep4.jcLoop_traceH` with its component equations at `G` only). -/
theorem jcLoop_traceP (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) {G : QB L → Dig}
    (hbd : Rt.bdig G = bdig0) (pos0 st0 : Tr → Dig) (hst : (R G).state = st0) (hpos : (R G).pos = pos0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) (ops0 : List Op) :
    ∀ n, n ≤ ZK60.J.blocks →
      (jcLoop decF pos0 (st0 T.tr0) blkOC (segs G) ((T.st 0).1, ops0) n).run G
        = ((T.st n).1, ops0 ++ jcBlksOps Rt mS T n)
  | 0, _ => by simp [jcLoop, OC.run, jcBlksOps]
  | n + 1, hn => by
    have hn' : n < ZK60.J.blocks := hn
    have ih := jcLoop_traceP Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T ops0 n (Nat.le_of_lt hn')
    have hraw := (T.blk n hn').hraw
    have hdec : decF n (T.blk n hn').raw (st0 T.tr0) (pos0 (T.st n).1)
        = some ((T.blk n hn').fr, (T.blk n hn').fin) := by
      rw [← hst, ← hpos, ← hdf]
      exact (T.blk n hn').hdec
    rw [jcLoop, OC.run_bind, ih]
    dsimp only
    rw [hraw]
    dsimp only
    rw [hdec]
    dsimp only
    rw [OC.run_bind, hblk G (segs G) _ n hn' _ _ _ _ (T.blk n hn')]
    simp only [OC.run, jcBlksOps, List.range_succ, List.flatMap_append, List.flatMap_singleton, hn', ↓reduceDIte,
      List.append_assoc, hbd]

/-- **The replay meets `hrep` on a trace at `G`** (`Rep4.jcRep_runH` with its component equations at `G` only). -/
theorem jcRep_runP (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (G : QB L → Dig) (stmtD0 : Dig → Dig)
    (hsd : Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig) (hbd : Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig)
    (hst : (R G).state = st0) (hpos : (R G).pos = pos0) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : (R G).decodeIn = decIn0) (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k (segs G)).run G
      = ((Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1) := by
  have h0 : (jOpsOC (Tr.newKeyed (liftH G) domain key) Rt.hdr).run G = T.tr0 := by
    rw [jOpsOC_run]
    exact (Rt.hstart G T.tr0 T.htr0).symm
  have hdin := T.hdecIn
  rw [hdi, hst, hpos] at hdin
  obtain ⟨e1, hlen, -⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  have hbind := Rt.hbind G ((R G).state T.tr0) T.root T.tr0
  rw [hsd, hst] at hbind
  have h1 : (jcOpsN (2 + Rt.inLen) T.tr0 (jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg)).run G
      = (T.st 0).1 := by
    rw [jcOpsN_run]
    · rw [T.hst0, runOps_append, ← hbind, ← hst, ← e1]
    · rw [List.length_append, hlen]
      simp [jBindOps]
  have hl := jcLoop_traceP Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T
    (Rt.hdr ++ jBindOps (stmtD0 (st0 T.tr0)) T.root ++ Rt.inOps T.inSeg) k (Nat.le_of_lt hk)
  have hraw := (T.blk k hk).hraw
  have hdec : decF k (T.blk k hk).raw (st0 T.tr0) (pos0 (T.st k).1) = some ((T.blk k hk).fr, (T.blk k hk).fin) := by
    rw [← hst, ← hpos, ← hdf]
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
  simp only [OC.run, JRt.preOps, jcBlksOps, hsd, hst, hbd, List.append_assoc]

/-- **THE ORACLE REPLAY MEETS `hrep` ON EVERY TRACE OF THE H-TOWER**: at the trace's oracle `G`, from the run
equations of the record's position tag and decoders at `G`. -/
theorem jcRepOC_runH (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (G : QB L → Dig) (stmtD0 : Dig → Dig)
    (hsd : Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig) (hbd : Rt.bdig G = bdig0) (st0 : Tr → Dig)
    (hst : (R G).state = st0) (posC : Tr → OC (QB L) Dig Dig) (hpos : (R G).pos = fun t => (posC t).run G)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (hdi : (R G).decodeIn = fun r b s => (decInC r b s).run G)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (hdf : (R G).decodeFrame = fun j r b p => (decFC j r b p).run G)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    (jcRepOC domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 k (segs G)).run G
      = ((Rt.preOps mS T k ++ jStageOps k (Rt.bdig G k), (T.blk k hk).fr.2), (T.blk k hk).fr.1) := by
  rw [jcRepOC_run]
  exact jcRep_runP Rt mS G stmtD0 hsd bdig0 hbd st0 _ hst hpos _ hdi _ hdf blkOC hblk o0 T k hk

end Trace

/-! ## Non-vacuity -/

section NonVac

/-- The fixture replay: `L = 64`, no header, the installed position tag, an IN-C decoder refusing every segment. -/
def fxRep (o0 : JOut) (sg : List (List UInt8)) : OC (QB 64) Dig JOut :=
  jcRepOC (Bytes := List UInt8) (InSeg := Unit) [] none [] (fun _ => []) 0 (fun _ => zeroDig) (fun _ => zeroDig)
    (fun _ => zeroDig) posOC (fun _ _ _ => .ret none) (fun _ _ _ _ => .ret none) (fun _ _ t => .ret ([], t)) o0 0 sg

theorem fxRep_run (o0 : JOut) (G : QB 64 → Dig) : (fxRep o0 [[]]).run G = o0 := by
  simp [fxRep, jcRepOC, OC.run_bind, OC.run]

theorem fxRep_bounded (o0 : JOut) (sg : List (List UInt8)) : (fxRep o0 sg).Bounded 7 :=
  OC.Bounded.mono (jcRepOC_bounded (L := 64) (Bytes := List UInt8) (InSeg := Unit) [] none [] (fun _ => []) 0
    (fun _ => zeroDig) (fun _ => zeroDig) (fun _ => zeroDig) posOC (fun _ _ _ => .ret none)
    (fun _ _ _ _ => .ret none) (fun _ _ t => .ret ([], t)) o0 2 0 (fun _ => 0) (fun _ => 0)
    (fun t => PosOC.posOC_bounded t) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) 0 sg)
    (by simp)

/-- **Failure fixture**: the oracle replay is NOT bounded by `2`: besides the start query it asks the position tag's
two squeezes before decoding segment 0. -/
theorem fxRep_not_bounded2 (o0 : JOut) : ¬ (fxRep o0 [[]]).Bounded 2 := by
  have h12 : (startMsg []).length ≤ 64 := by decide
  have h47 : ∀ d : Dig, ∀ c : UInt64, (squeezeMsg d c).length ≤ 64 := by
    intro d c
    simp [squeezeMsg, squeezeTag, le64_length]
  intro h
  simp only [fxRep, jcRepOC, jcNewOC, h12, ↓reduceDIte, OC.bind, jOpsOC, posOC,
    ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC, h47, OC.Bounded, List.getElem?_cons_zero] at h
  exact h zeroDig zeroDig

/-- The component's non-vacuity (gate convention): the fixture replay returns its default output, is bounded by `7`
and not by `2`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JOut
  premises _ := True
  honestAccepts o0 := (∀ G : QB 64 → Dig, (fxRep o0 [[]]).run G = o0) ∧ (fxRep o0 [[]]).Bounded 7
    ∧ ¬ (fxRep o0 [[]]).Bounded 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(([], none), ncCore), trivial, fxRep_run _, fxRep_bounded _ _, fxRep_not_bounded2 _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC
