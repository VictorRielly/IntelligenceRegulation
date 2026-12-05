/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG, part 7: **the replay on the
H-tower** (`Replay.lean`, `FourCut/Pfx.lean` untouched).

`Replay.JcBlkRep … first …` asks the block computation to replay `jBlockTower (liftH G) tags cfg first` at EVERY
oracle with one `first`; at J's installed rung the tower at `G` is `jBlockTower (liftH G) tags cfg (fH (liftH G))`.
The replay facts use the premise only at the trace's own oracle, so their twins hold with the oracle-indexed premise:

* `JcBlkRepH R J tags cfg fH mS bdig0 blkOC`: on every accepted block stage at `G` OF THE H-TOWER AT `G`, the block's
  computation returns the stage's `pb-run-*` absorbs (`jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS Bk`) and the
  transcript after it. `jcBlkRepH_const`: at a constant family it IS `JcBlkRep` (`Iff.rfl`).
* `jcLoop_traceH`, **`jcRep_runH`** (`jcRep_run` on traces of the H-tower), `jr4_traceH`, `cut4_traceH`,
  **`jcXr_fourH`** (J's matrix at the fourth cut is the run's reading at the common log) and **`jcHcsIO4H`**
  (`jrun_knowledge4`'s `hcsIO` at J's replayed blocks on runs of the H-tower): the originals' proofs with
  `first := fH (liftH G)` at the trace's oracle `G`.

The replay `jcRep … k` itself and its budget (`jcRep_bounded`) do not mention the first rung: unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `Replay`'s fixture (`jcRep` at the empty run returns its default output
with one query, and is not bounded by `0`), together with `jcBlkRepH_const` (the twin reduces to `JcBlkRep` at a
constant family).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4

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
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The block replay premise on the H-tower, and the replay on its traces -/

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP}
  {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- **One block's local replay premise on the H-tower**: on every accepted block stage at `G` of the tower with the
first rung `fH (liftH G)`, the block's computation at the stage's frame and incoming transcript returns the stage's
`pb-run-*` absorbs with its operations and the transcript after the stage. -/
def JcBlkRepH (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) :
    Prop :=
  ∀ (G : QB L → Dig) (s : List Bytes) (b : Dig) (j : ℕ), j < ZK60.J.blocks → ∀ (tr : Tr) (c : Census) (tr' : Tr)
    (c' : Census) (Bk : BlockRun (R G) (jBlockSteps (liftH G) J) (jBlockTower (liftH G) tags cfg (fH (liftH G))) s b j
      tr c tr' c'),
    (blkOC j Bk.fr tr).run G = (jStageOps j (bdig0 j) ++ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS Bk, tr')

/-- **The old model is the constant family**: at a first rung that ignores the oracle, `JcBlkRepH` is `JcBlkRep`. -/
theorem jcBlkRepH_const (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (f : SrcC → FirstBlock FP) (mS : ℕ → ℕ)
    (bdig0 : ℕ → Dig) (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) :
    JcBlkRepH R J tags cfg (fun _ => f) mS bdig0 blkOC ↔ JcBlkRep R J tags cfg f mS bdig0 blkOC := Iff.rfl

/-- **The block loop replays the blocks of a trace of the H-tower** (`jcLoop_trace`'s twin). -/
theorem jcLoop_traceH (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0)
    (pos0 : Tr → Dig) (st0 : Tr → Dig) (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) (ops0 : List Op) :
    ∀ n, n ≤ ZK60.J.blocks →
      (jcLoop decF pos0 (st0 T.tr0) blkOC (segs G) ((T.st 0).1, ops0) n).run G
        = ((T.st n).1, ops0 ++ jcBlksOps Rt mS T n)
  | 0, _ => by simp [jcLoop, OC.run, jcBlksOps]
  | n + 1, hn => by
    have hn' : n < ZK60.J.blocks := hn
    have ih := jcLoop_traceH Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T ops0 n (Nat.le_of_lt hn')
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

/-- **THE REPLAY MEETS `hrep` ON EVERY TRACE OF THE H-TOWER** (`jcRep_run`'s twin, premise `JcBlkRepH`). -/
theorem jcRep_runH (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0) (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut)
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) (k : ℕ) (hk : k < ZK60.J.blocks) :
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
  have hl := jcLoop_traceH Rt mS bdig0 hbd pos0 st0 hst hpos decF hdf blkOC hblk T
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

/-! ## 2. J's root and the fourth cut on every trace of the H-tower -/

section Four

variable {L : ℕ} {SrcC FP InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP}
  {l : ℕ}

/-- **J's root on every trace of the H-tower** (`jr4_trace`'s twin). -/
theorem jr4_traceH (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G) (k : ℕ)
    (hk : k < ZK60.J.blocks) :
    jr4 (Rt.hdr.length + 1) (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      decF blkOC o0 k)) G = some T.root.toList := by
  unfold jr4
  rw [jcProver_run]
  show opAbs ((jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0 decF blkOC o0 k
    (jcSegs Adv G)).run G).1.1 _ = _
  rw [jcRep_runH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 G T k hk]
  exact opAbs_preOps Rt mS T k _

/-- **The fourth cut is the same for every block, on every trace of the H-tower** (`cut4_trace`'s twin). -/
theorem cut4_traceH (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G) (k : ℕ)
    (hk : k < ZK60.J.blocks) :
    cut4 key domain hs hL (Rt.hdr.length + 1) (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0
      st0 pos0 decIn0 decF blkOC o0 k)) G
      = cutO (absOfC (chainEncB key domain hs L hL)) (some T.root.toList)
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G) := by
  unfold cut4
  rw [jr4_traceH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G T k hk]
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

/-- **`hXs` at the fourth cut on every trace of the H-tower** (`jcXr_four`'s twin). -/
theorem jcXr_fourH {K : Type} (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G) (k : ℕ)
    (hk : k < ZK60.J.blocks) :
    xJ (cut4 key domain hs hL (Rt.hdr.length + 1) (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0
        bdig0 st0 pos0 decIn0 decF blkOC o0 k)) G)
      (jr4 (Rt.hdr.length + 1) (jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
        decF blkOC o0 k)) G)
      = jcXr xJ (absOfC (chainEncB key domain hs L hL)) (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) E R
          (jcSegs Adv) G := by
  rw [cut4_traceH hs hL h99 Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G T k
      hk,
    jr4_traceH Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G T k hk,
    jcXr_hXJ xJ _ _ E R I JT J tags cfg (fH (liftH G)) l (jcSegs Adv) G T]

end Four

/-! ## 3. `hcsIO` at J's replayed blocks on runs of the H-tower -/

section IO

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`hcsIO` DISCHARGED at J's replayed blocks on runs of the H-tower, one shape per block** (`jcHcsIO4`'s twin):
block `k`'s prover is the adversary then `jcRep … k` (`hbiA`), its fourth-cut position is `bind_root`'s root absorb
(`hjpos`), its claim semantics `withIO4` of J's matrix at the fourth cut (`hcs`); then on every accepted run of the
H-tower each block's IO claims are `ioSem` of the run's reading at the common log. -/
theorem jcHcsIO4H {SrcC' FP' InSeg OutSeg Blk WideClaims JointProof : Type} {key : Option Dig} {domain : List UInt8}
    {E : (QB L → Dig) → Entry (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC' × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC' FP'} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC' → FirstBlock FP'}
    {l : ℕ}
    (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (h99 : 99 ≤ L)
    (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0)
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (InSeg × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (o0 : JOut) (Adv : OC (QB L) Dig (List (List UInt8)))
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (jcRep domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 bdig0 st0 pos0 decIn0
      decF blkOC o0 k))
    (hjpos : ∀ k, (bi k).jpos = Rt.hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ)) :
    ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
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
  exact jcXr_fourH xJ hs hL h99 Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk o0 Adv G T
    k hk

end IO

/-! ## 4. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `Replay`'s fixture (the replay at the empty run: its default
output with one query, not bounded by `0`). The twin premise reduces to `JcBlkRep` at a constant family
(`jcBlkRepH_const`, `Iff.rfl`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.Replay.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JRunSoundClosure.Replay.nonVacuity

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4
