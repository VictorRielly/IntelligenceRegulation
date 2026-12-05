/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece O5b (OUT-C): **the run header's squeeze count on every
trace of the H-tower, from the closure lane's count contracts** (`BndO.jso_bndO`'s premise `hsqT`).

`BndO.jso_bndO` reads OUT-C on `ProfI`'s one-part profile, whose header is the run's operations through the 26 blocks
`Rt.preOps mS T 26`; a profile fixes its header's squeeze count, so `jso_bndO` asks `hsqT : sqN (Rt.preOps mS T 26) = sq0`
on the traces. This file derives it from the two count contracts the closure lane already states for its replay
(`HdrRep.jcRep_hsq`): `hin` (IN-C's operations on every decoded segment 0 have `inSq` squeezes) and `hc` (every decoded
frame's block computation emits `cS` squeezes at every oracle; at J's installed instance `cS = 1091`,
`HdrRep.jcInst_blkSq`), through the replay premise `JcBlkRepH` (`BridgeH/Rep4.lean`), which ties the computation's
output on each trace to the block's operations.

* **`jso_preSq`**: on every trace of the H-tower, `sqN (Rt.preOps mS T k) = sqN Rt.hdr + inSq + k·cS` for `k ≤ 26`;
* **`jso_preSq26`**: `jso_bndO`'s `hsqT` at `sq0 = sqN Rt.hdr + inSq + 26·cS`.

Added hypotheses: `hin`, `hc` in exactly the closure lane's forms (`HdrRep.jcRep_hsq`'s; `hin` restricted to the squeeze
half), facts about the fixed functions `Rt.inOps` and `blkOC` on decoded data only; none carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `bind_root`'s two absorbs and a block's two `pb-run-*` absorbs add no
squeeze, so the count is the header's, IN-C's and the blocks' (`jso_bindSq`, `HdrSq.jcSq_stage`), and the failure fixture
`HdrSq.jcSq_tower_pos`: a computation whose tower part carries one value more emits one squeeze more, so `hc` is needed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.RepO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdrSq
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.SqO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)

/-- `bind_root`'s two absorbs add no squeeze. -/
theorem jso_bindSq (a b : Dig) : sqN (jBindOps a b) = 0 := rfl

section Trace

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **THE RUN HEADER'S SQUEEZE COUNT ON EVERY TRACE OF THE H-TOWER**: with IN-C's operations of `inSq` squeezes on every
decoded segment 0 (`hin`) and every decoded frame's block computation of `cS` squeezes at every oracle (`hc`), the run's
operations before block `k ≤ 26` have `sqN hdr + inSq + k·cS` squeezes. -/
theorem jso_preSq (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {fH : (HIn → Dig) → SrcC → FirstBlock FP}
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig)
    (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (inSq cS : ℕ)
    (hin : ∀ (raw : Bytes) (a p : Dig) (d : InSeg × Dig × Dig), decIn0 raw a p = some d → sqN (Rt.inOps d.1) = inSq)
    (hc : ∀ (j : ℕ) (raw : Bytes) (b p : Dig) (d : (Core × Option (List UInt8)) × Dig), decF j raw b p = some d →
      ∀ (t : Tr) (G : QB L → Dig), sqN ((blkOC j d.1 t).run G).1 = cS)
    (G : QB L → Dig) (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G) :
    ∀ k, k ≤ ZK60.J.blocks → sqN (Rt.preOps mS T k) = sqN Rt.hdr + inSq + k * cS
  | 0, _ => by
    have hdin := T.hdecIn
    rw [hdi G, hst G, hpos G] at hdin
    have h1 := hin _ _ _ _ hdin
    simp only [JRt.preOps, List.range_zero, List.flatMap_nil, List.append_nil, sqN_append, jso_bindSq, Nat.zero_mul,
      Nat.add_zero]
    rw [h1]
  | k + 1, hk => by
    have hk' : k < ZK60.J.blocks := hk
    have ih := jso_preSq Rt mS bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk inSq cS hin hc G T k
      (Nat.le_of_lt hk')
    have hdec : decF k (T.blk k hk').raw (st0 T.tr0) (pos0 (T.st k).1)
        = some ((T.blk k hk').fr, (T.blk k hk').fin) := by
      rw [← hst G, ← hpos G, ← hdf G]
      exact (T.blk k hk').hdec
    have hrun := hblk G (segs G) _ k hk' _ _ _ _ (T.blk k hk')
    have hsq := hc k _ _ _ _ hdec (T.st k).1 G
    rw [hrun] at hsq
    rw [Rt.preOps_succ mS T k hk', sqN_append, ih, hbd G]
    dsimp only at hsq
    rw [hsq]
    ring

/-- **`BndO.jso_bndO`'s `hsqT`** at `sq0 = sqN hdr + inSq + 26·cS`. -/
theorem jso_preSq26 (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {fH : (HIn → Dig) → SrcC → FirstBlock FP}
    (bdig0 : ℕ → Dig) (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig)
    (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : Bytes → Dig → Dig → Option (InSeg × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → Bytes → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC) (inSq cS : ℕ)
    (hin : ∀ (raw : Bytes) (a p : Dig) (d : InSeg × Dig × Dig), decIn0 raw a p = some d → sqN (Rt.inOps d.1) = inSq)
    (hc : ∀ (j : ℕ) (raw : Bytes) (b p : Dig) (d : (Core × Option (List UInt8)) × Dig), decF j raw b p = some d →
      ∀ (t : Tr) (G : QB L → Dig), sqN ((blkOC j d.1 t).run G).1 = cS) :
    ∀ G (T : JTrace E R I JT J tags cfg (fH (liftH G)) l segs G),
      sqN (Rt.preOps mS T ZK60.J.blocks) = sqN Rt.hdr + inSq + ZK60.J.blocks * cS :=
  fun G T => jso_preSq Rt mS bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk inSq cS hin hc G T
    ZK60.J.blocks le_rfl

end Trace

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `bind_root`'s and a block's `pb-run-*` absorbs add no squeeze
(`jso_bindSq`, `HdrSq.jcSq_stage`); failure fixture (`HdrSq.jcSq_tower_pos`): one tower value more is one squeeze more,
so the block computation's count is a real contract (`hc`), not a consequence of the frame. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig × Dig
  premises x := sqN (jBindOps x.1 x.2) = 0 ∧ ∀ j : ℕ, sqN (jStageOps j x.1) = 0
  honestAccepts x := ∀ (va vh : List Fp2) (y : Fp2) (term : Tr),
    sqN (jTowerOps x.1 x.2 (y :: va) vh term) = sqN (jTowerOps x.1 x.2 va vh term) + 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(zeroDig, zeroDig), ⟨jso_bindSq zeroDig zeroDig, fun j => HdrSq.jcSq_stage j zeroDig⟩,
    fun va vh y term => HdrSq.jcSq_tower_pos zeroDig zeroDig va vh y term⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.SqO
