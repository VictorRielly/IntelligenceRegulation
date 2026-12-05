/-
D102 step 7, lane J7 CLOSURE, the FOUR-CUT LAYER, part 5: **the fourth cut is the same for every block (the common
log prefix), J's root on every trace, and the IO semantics at the fourth cut (`withIO4`, `hcsIO`).**

With block `k`'s prover `jcProver Adv (jcRep … k)` (the run adversary, then the replay of the run before block `k`,
`Adv.lean`, `Replay.lean`):
* `jr4_trace`: on every trace, the bytes block `k`'s header operation `|hdr| + 1` absorbs are J's root (`jcRep_run`:
  the replay's operations are `Rt.preOps … k ++ …`, whose operation `|hdr| + 1` is `bind_root`'s root absorb);
* `jcPreR` / `jcLg4`: the replay up to and including `bind_root` (the fresh transcript, the header, segment 0 decoded,
  `bind_root`'s two absorbs) does not depend on `k`; `jcRep_log_pre`: every block's replay log starts with its log
  (`jOpsOC_append4`: replaying `a ++ b` is replaying `a`, then `b`);
* `jcPreR_mem`: that common log asks `bind_root`'s root absorb (a query whose chain item absorbs J's root bytes;
  needs `99 ≤ L`, the absorb's hash-input length), so the cut at J's root ends inside it (`cutAt_append`); if the
  adversary absorbed J's root bytes itself, the cut ends inside the adversary's log, still common;
* **`cut4_trace`**: on every trace, block `k`'s fourth cut is the cut of the common log `jcLg4 G` at J's root, for
  every `k`; **`jcXr_four`**: the four-cut reading `xJ (cut4 …) (jr4 …)` is the run's reading `jcXr` at `jcLg4`
  (the extraction stability `hXs` at the fourth cut, PROVED);
* `withIO4`, **`withIO4_hcsIO`**: a four-cut claim semantics whose IO part is `ioSem` of a four-cut reading `Xc4`;
  `jcHcsIO4`: `jrun_knowledge4`'s `hcsIO` on every trace for the reading `xc4J xJ` (J's matrix read at the fourth cut).
Fixtures: `pf_blockcut`, `pf_cut4` (a log whose first query absorbs a block root, then J's data, then J's root: the
block cut is empty, the fourth cut, by `cutAt_append` through a common prefix, holds the data, for every extension).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx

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
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Replaying operations: keys, concatenation, the root absorb's query -/

section Ops

variable {L : ℕ}

/-- Running operations keeps the transcript's key. -/
theorem runOps_key4 (H : HIn → Dig) : ∀ (t : Tr) (ops : List Op), (runOps H t ops).key = t.key
  | _, [] => rfl
  | t, .absorb l x :: ops => by rw [runOps]; exact runOps_key4 H (t.absorb H l x) ops
  | t, .squeeze :: ops => by rw [runOps]; exact runOps_key4 H (t.squeeze H).2 ops

/-- **Replaying `a ++ b` is replaying `a`, then `b`.** -/
theorem jOpsOC_append4 : ∀ (t : Tr) (a b : List Op),
    jOpsOC (L := L) t (a ++ b) = (jOpsOC t a).bind fun t' => jOpsOC t' b
  | _, [], _ => rfl
  | t, .absorb l x :: a, b => by
    simp only [List.cons_append, jOpsOC]
    by_cases h : (absorbMsg t.state l x).length ≤ L
    · simp only [h, ↓reduceDIte, OC.bind]
      congr 1
      funext d
      exact jOpsOC_append4 _ a b
    · simp only [h, ↓reduceDIte]
      exact jOpsOC_append4 _ a b
  | t, .squeeze :: a, b => by
    simp only [List.cons_append, jOpsOC]
    by_cases h : (squeezeMsg t.state t.counter).length ≤ L
    · simp only [h, ↓reduceDIte, OC.bind]
      congr 1
      funext d
      exact jOpsOC_append4 _ a b
    · simp only [h, ↓reduceDIte]
      exact jOpsOC_append4 _ a b

/-- **A query absorbing `x` reads as absorbing `x`** on the code's chain (its key is the chain's, its bytes an absorb
message of at most `L` bytes). -/
theorem absOfC_absorbMsg4 (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (y : QB L) (st : Dig) (l x : List UInt8) (hk : y.1 = key)
    (hy : y.2.1 = absorbMsg st l x) (hok : l.length < 2 ^ 64 ∧ x.length < 2 ^ 64)
    (hlen : 48 + l.length + x.length ≤ L) : absOfC (chainEncB key domain hs L hL) y = some x := by
  have hy' : y = (chainEncB key domain hs L hL).link st ⟨.absorb l x, hok, hlen⟩ := Prod.ext hk (Subtype.ext hy)
  rw [hy']
  exact absOfC_link _ st _ l x rfl

/-- `bind_root`'s root absorb has `99` bytes of hash input. -/
theorem absorbMsg_root_length (st root : Dig) : (absorbMsg st labJRoot root.toList).length = 99 := by
  simp [absorbMsg, labJRoot, length_le64]

/-- **Replaying `bind_root` asks its root absorb** (within `L ≥ 99` bytes), under the incoming transcript's key. -/
theorem jOpsOC_bind_mem (G : QB L → Dig) (t : Tr) (sd root : Dig) (h99 : 99 ≤ L) :
    ∃ e ∈ ((jOpsOC t (jBindOps sd root)).runLog G).2,
      e.1.1 = t.key ∧ ∃ st, e.1.2.1 = absorbMsg st labJRoot root.toList := by
  have hl : ∀ st : Dig, (absorbMsg st labJRoot root.toList).length ≤ L := fun st => by
    rw [absorbMsg_root_length]; exact h99
  have h2 : ∀ t1 : Tr, t1.key = t.key → ∃ e ∈ ((jOpsOC t1 [.absorb labJRoot root.toList]).runLog G).2,
      e.1.1 = t.key ∧ ∃ st, e.1.2.1 = absorbMsg st labJRoot root.toList := by
    intro t1 hk
    let q : QB L := (t1.key, ⟨absorbMsg t1.state labJRoot root.toList, hl t1.state⟩)
    refine ⟨(q, G q), ?_, hk, t1.state, rfl⟩
    simp only [jOpsOC, hl, ↓reduceDIte, OC.runLog, List.mem_cons]
    exact Or.inl rfl
  have hsplit : jBindOps sd root = [.absorb labJStmt sd.toList] ++ [.absorb labJRoot root.toList] := rfl
  rw [hsplit, jOpsOC_append4, OC.runLog_bind]
  obtain ⟨e, he, h⟩ := h2 ((jOpsOC (L := L) t [.absorb labJStmt sd.toList]).run G) (by rw [jOpsOC_run, runOps_key4])
  exact ⟨e, List.mem_append_right _ he, h⟩

end Ops

/-! ## 2. The common prefix of every block's log -/

section Pre

variable {L : ℕ} {Bytes InSeg : Type}

/-- **The replay up to and including `bind_root`**: the fresh keyed transcript, the run header, segment 0 decoded,
`bind_root`'s two absorbs. It reads no block index. -/
def jcPreR (domain : List UInt8) (key : Option Dig) (hdr : List Op) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig)) (segs : List Bytes) : OC (QB L) Dig Unit :=
  (jcNewOC domain key).bind fun tn => (jOpsOC tn hdr).bind fun t0 =>
    match segs[0]? with
    | none => .ret ()
    | some raw0 =>
      match decIn0 raw0 (st0 t0) (pos0 t0) with
      | none => .ret ()
      | some d => (jOpsOC t0 (jBindOps (stmtD0 (st0 t0)) d.2.1)).bind fun _ => .ret ()

/-- **The common log**: the adversary's log, then the replay's up to and including `bind_root`. -/
def jcLg4 (domain : List UInt8) (key : Option Dig) (hdr : List Op) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig)) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) : List (QB L × Dig) :=
  ((Adv.bind (jcPreR domain key hdr stmtD0 st0 pos0 decIn0)).runLog G).2

/-- **Every block's replay log starts with the common replay's log.** -/
theorem jcRep_log_pre (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (k : ℕ)
    (segs : List Bytes) (G : QB L → Dig) :
    ∃ R, ((jcRep domain key hdr inOps inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k segs).runLog G).2
      = ((jcPreR domain key hdr stmtD0 st0 pos0 decIn0 segs).runLog G).2 ++ R := by
  unfold jcRep jcPreR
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

/-- **The common replay asks `bind_root`'s root absorb**, a query reading as an absorb of J's root bytes. -/
theorem jcPreR_mem (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hdr : List Op) (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig)) (segs : List Bytes) (G : QB L → Dig) (raw0 : Bytes)
    (d : InSeg × Dig × Dig) (h99 : 99 ≤ L) (h0 : segs[0]? = some raw0)
    (hd : decIn0 raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      (pos0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)) = some d) :
    ∃ e ∈ ((jcPreR domain key hdr stmtD0 st0 pos0 decIn0 segs).runLog G).2,
      absOfC (chainEncB key domain hs L hL) e.1 = some d.2.1.toList := by
  unfold jcPreR
  simp only [OC.runLog_bind, jcNewOC_run, jOpsOC_run, h0, hd]
  obtain ⟨e, he, hk, st, hy⟩ := jOpsOC_bind_mem G (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
    (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1 h99
  refine ⟨e, by simp [he], absOfC_absorbMsg4 key domain hs hL e.1 st labJRoot d.2.1.toList ?_ hy
    ⟨by simp [labJRoot], by simp⟩ (by simpa [labJRoot] using h99)⟩
  rw [hk, runOps_key4]
  rfl

end Pre

/-! ## 3. On every trace: J's root, and the fourth cut at the common log -/

section Trace

variable {L : ℕ} {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}

/-- **Operation `|hdr| + 1` of the run's operations before block `k` (and anything after) absorbs J's root**
(`bind_root`'s second absorb). -/
theorem opAbs_preOps (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {segs : (QB L → Dig) → List (List UInt8)}
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) (ext : List Op) :
    opAbs (Rt.preOps mS T k ++ ext) (Rt.hdr.length + 1) = some T.root.toList := by
  unfold opAbs JRt.preOps
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  simp [jBindOps]

/-- **J's root on every trace**: block `k`'s prover (the adversary, then the replay `jcRep … k`) shows J's root at
its header operation `|hdr| + 1` (`jcRep_run`). -/
theorem jr4_trace (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRep R J tags cfg first mS bdig0 blkOC) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg first l (jcSegs Adv) G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    jr4 (Rt.hdr.length + 1) (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      decF blkOC o0 k)) G = some T.root.toList := by
  unfold jr4
  rw [jcProver_run]
  show opAbs ((jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k
    (jcSegs Adv G)).run G).1.1 _ = _
  rw [jcRep_run Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 G T k hk]
  exact opAbs_preOps Rt mS T k _

/-- **THE FOURTH CUT IS THE SAME FOR EVERY BLOCK**: on every trace, block `k`'s log cut at J's root is the cut of the
common log `jcLg4 G` (the adversary's log, then the replay up to `bind_root`) at J's root: every block's log extends
the common log (`jcRep_log_pre`), and the common log asks `bind_root`'s root absorb (`jcPreR_mem`), so the cut ends
inside it (`cutAt_append`). -/
theorem cut4_trace (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRep R J tags cfg first mS bdig0 blkOC) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg first l (jcSegs Adv) G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    cut4 key domain hs hL (Rt.hdr.length + 1) (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0
      st0 pos0 decIn0 decF blkOC o0 k)) G
      = cutO (absOfC (chainEncB key domain hs L hL)) (some T.root.toList)
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) := by
  unfold cut4
  rw [jr4_trace Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G T k hk]
  show cutAt _ _ _ = cutAt _ _ _
  rw [jcProver_log]
  obtain ⟨Rr, hR⟩ := jcRep_log_pre domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k
    (Adv.run G) G
  rw [hR, ← List.append_assoc]
  have hLg : jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G
      = (Adv.runLog G).2 ++ ((jcPreR domain key Rt.hdr stmtD0 st0 pos0 decIn0 (Adv.run G)).runLog G).2 :=
    OC.runLog_bind G Adv _
  rw [hLg]
  apply cutAt_append
  have hdin := T.hdecIn
  rw [hdi G, hst G, hpos G, Rt.hstart G T.tr0 T.htr0] at hdin
  obtain ⟨e, he, hab⟩ := jcPreR_mem key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 (Adv.run G) G T.raw0 _ h99
    T.hraw0 hdin
  exact ⟨e, List.mem_append_right _ he, hab⟩

/-- **`hXs` AT THE FOURTH CUT, PROVED**: on every trace, J's matrix read at block `k`'s fourth cut and root bytes is
the run's reading `jcXr` at the common log `jcLg4`, for every block `k`. -/
theorem jcXr_four {K : Type} (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRep R J tags cfg first mS bdig0 blkOC) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg first l (jcSegs Adv) G) (k : ℕ) (hk : k < ZK60.J.blocks) :
    xJ (cut4 key domain hs hL (Rt.hdr.length + 1) (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0
        bdig0 st0 pos0 decIn0 decF blkOC o0 k)) G)
      (jr4 (Rt.hdr.length + 1) (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
        decF blkOC o0 k)) G)
      = jcXr xJ (absOfC (chainEncB key domain hs L hL)) (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) E R
          (jcSegs Adv) G := by
  rw [cut4_trace hs hL h99 Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G T k hk,
    jr4_trace Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G T k hk,
    jcXr_hXJ xJ _ _ E R I JT J tags cfg first l (jcSegs Adv) G T]

end Trace

/-! ## 4. The IO semantics at the fourth cut -/

section IO

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **A four-cut claim semantics with J's IO**: at each fourth cut `c4` and root bytes `jr`, `withIO` of the A/H part
`csAH4` and the four-cut reading `Xc4` of J's matrix. -/
def withIO4 (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (csAH4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K) :
    Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K :=
  fun cu c4 jr => withIO U ev k (fun cu' rt => csAH4 cu' c4 jr rt) (fun cu' rt => Xc4 cu' c4 jr rt) cu

/-- **J's matrix read at the fourth cut**: `xJ` at the fourth cut and J's root bytes (the block cuts and roots unread). -/
def xc4J (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) :
    Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K :=
  fun _ c4 jr _ => xJ c4 jr

/-- **`hcsIO` at the four-cut instance**: with the claim semantics `withIO4`, the IO claims at oracle `G` are `ioSem`
of `X` whenever the four-cut reading at `G`'s fourth cut is `X`. -/
theorem withIO4_hcsIO (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ)
    (csAH4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (bi : BlkInst4 K L SrcC FP S Lay) (hcs : bi.csX4 = withIO4 U ev k csAH4 Xc4)
    (G : QB L → Dig) (cu : Cuts3 L) (rt : RootsO) (X : ℕ → K)
    (hX : Xc4 cu (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G) rt = X) (c : Block.ZClaim) :
    (bi.atG key domain hs hL G).csX cu rt .inp c = ioSem U ev X (2 * k + 1) c
      ∧ (bi.atG key domain hs hL G).csX cu rt .out c = ioSem U ev X (2 * (k + 1)) c := by
  show bi.csX4 cu _ _ rt .inp c = _ ∧ bi.csX4 cu _ _ rt .out c = _
  rw [hcs]
  exact withIO_hcsIO U ev k _ _ cu rt X hX c

/-- **`jrun_knowledge4`'s `hcsIO`, DISCHARGED at J's replayed blocks**: block `k`'s prover is the adversary followed by
the replay `jcRep … k` (`hbiA`), its fourth-cut position is `bind_root`'s root absorb (`hjpos`), its claim semantics is
`withIO4` of an A/H part and J's matrix read at the fourth cut (`hcs`); then on every accepted run each block's IO
claims are `ioSem` of the run's reading `jcXr` at the common log (`jcXr_four` on the run's trace). -/
theorem jcHcsIO4 {SrcC' FP' InSeg OutSeg Blk WideClaims JointProof : Type} {key : Option Dig} {domain : List UInt8}
    {E : (QB L → Dig) → Entry (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC' × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC' FP'} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC' → FirstBlock FP'} {l : ℕ}
    (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRep R J tags cfg first mS bdig0 blkOC) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (bi : ℕ → BlkInst4 K L SrcC FP S Lay)
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      decF blkOC o0 k))
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ)) :
    ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
        (jcSegs Adv) G → ∀ k < ZK60.J.blocks, ∀ c,
      ((bi k).atG key domain hs hL G).csX (bcu key domain hs hL ((bi k).atG key domain hs hL G) G)
          (brt ((bi k).atG key domain hs hL G) G) .inp c
        = ioSem U ev (jcXr xJ (absOfC (chainEncB key domain hs L hL))
            (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) E R (jcSegs Adv) G) (2 * k + 1) c
      ∧ ((bi k).atG key domain hs hL G).csX (bcu key domain hs hL ((bi k).atG key domain hs hL G) G)
          (brt ((bi k).atG key domain hs hL G) G) .out c
        = ioSem U ev (jcXr xJ (absOfC (chainEncB key domain hs L hL))
            (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) E R (jcSegs Adv) G) (2 * (k + 1)) c := by
  intro G hacc k hk c
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  refine withIO4_hcsIO U ev k (csAH4 k) (xc4J xJ) key domain hs hL (bi k) (hcs k) G _ _ _ ?_ c
  show xJ _ _ = _
  rw [hbiA k, hjpos k]
  exact jcXr_four xJ hs hL h99 Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G T
    k hk

end IO

/-! ## 5. Fixtures -/

section Fix

/-- **The fourth cut through a common prefix** (the step of `cut4_trace`, at Base's fixture log): every block's log
is the common log `fcLog d` (the adversary absorbs a block root FIRST, queries J's data `d`, then J's root is absorbed)
followed by the block's own queries `ext`; for EVERY `ext` the fourth cut is the common log's, holding the data `d`,
while the block cut is empty. -/
theorem pf_common (d : ℕ) (ext : List (ℕ × ℕ)) :
    cutO fcAbs (some [2]) (fcLog d ++ ext) = [(0, 7), (2, d)] ∧ cutO fcAbs (some [1]) (fcLog d ++ ext) = [] := by
  constructor
  · show cutAt _ _ _ = _
    rw [cutAt_append fcAbs [2] (fcLog d) ext ⟨(1, 9), by simp [fcLog], rfl⟩]
    exact fc_cut4 d
  · show cutAt _ _ _ = _
    rw [cutAt_append fcAbs [1] (fcLog d) ext ⟨(0, 7), by simp [fcLog], rfl⟩]
    exact fc_blockcut d

/-- **Failure fixture: the common prefix must hold J's root absorb.** A common log `[(0, 7), (2, 3)]` WITHOUT it,
extended by two blocks' own queries: the cuts at J's root differ (the second block's extra data query enters). -/
theorem pf_needs_root :
    cutO fcAbs (some [2]) ([(0, 7), (2, 3)] ++ [(1, 9)])
      ≠ cutO fcAbs (some [2]) ([(0, 7), (2, 3)] ++ [(2, 4), (1, 9)]) := by
  decide

/-- The component's non-vacuity (gate convention): two blocks with different own queries after the common log
`fcLog d`: their fourth cuts coincide and return `d` (`fcRead4`), the block cut is empty. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
  premises x := x.2.1 ≠ x.2.2
  honestAccepts x := cutO fcAbs (some [2]) (fcLog x.1 ++ x.2.1) = cutO fcAbs (some [2]) (fcLog x.1 ++ x.2.2)
    ∧ fcRead4 (cutO fcAbs (some [2]) (fcLog x.1 ++ x.2.1)) = x.1 ∧ cutO fcAbs (some [1]) (fcLog x.1 ++ x.2.1) = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(3, [(5, 1)], []), List.cons_ne_nil _ _, by rw [(pf_common 3 _).1, (pf_common 3 _).1], by rw [(pf_common 3 _).1]; rfl,
    (pf_common 3 _).2⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
