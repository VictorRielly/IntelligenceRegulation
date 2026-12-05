/-
D102 step 7, lane J7 closure, `hsq` part (a) at J's installed instance: **`hin` DISCHARGED**. IN-C's operations
`Rt.inOps` of J's installed run schedule (`jRtInst`) have `Rt.inLen` operations and a fixed squeeze count on EVERY
decoded segment 0, at every decoder, not only on accepted IN-C.

The reason: J's decoded IN-C segment type `JInSeg Vi p` carries the decoder's shape (`JIncShaped`: the core of the
stage geometry's shape, the closing opening's group count), and the installed `inOps seg` is `stpsOps (rtPartStps
(jIncPart p) (jIncData Vi cx0 seg))`, whose counts depend only on that shape (`rt_stagePre`) and the IN-C profile's
fixed numbers (`RtInc`'s `hpre`, `hpsq`, `hgA`, `hgH`). `jInc_ops` used the same facts after acceptance; acceptance is
not needed for the counts.

* `jcPartSq`: a part's squeeze count is the single phase's plus the profile's fixed runs, for ANY data;
* **`jcInC_count`**: on every `seg : JInSeg Vi p`, the installed IN-C operations have `(jIncPart p).len` operations and
  `(jIncPart p).sq` squeezes;
* `jcRtInst_in`: `jRtInst`'s `inOps`/`inLen` are those operations and that count (definitional);
* **`jcInst_hin`**: `hin` of `HdrRep.jcRep_hsq`/`jcInst_hsq` at `Rt := jRtInst …`, `inSq := (jIncPart p).sq`, for every
  decoder `decIn0`.

No premise added; `RtInc` is the installed IN-C contract already required by `jRtInst`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the part with every count `0` and the data with an empty single
phase, `jcPartSq` gives `0` squeezes (`jcPartSq_nil`); failure fixture `jcPartSq_one`: one squeeze more in the single
phase is one squeeze more in the part, so the count is fixed only through the shape (`rt_stagePre`'s `hpsq` is
load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdrRep
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.InCnt

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.Exec.Link (sqN sqN_append sqN_stpsOps stpsOps opsStps mStps pcsStps)
open ZK60.J
open ZK60.J.Run
open ZK60.ProtocolClassify (RtPart RtData rtPartStps rtPartStps_length RtInc rtSqs rtSqs_sum rtSqs_append
  rtSqs_opsStps rtSqs_mStps rtSqs_pcsStps rt_stagePre)

/-! ## 1. A part's squeeze count -/

/-- **A part's squeezes**: the single phase's, then `M`'s `2S + 67` and the three openings' `w + m`, for any data. -/
theorem jcPartSq (p : RtPart) (d : RtData) :
    sqN (stpsOps (rtPartStps p d)) = sqN d.pre + (2 * p.S + 67) + (p.wA + p.mA) + (p.wH + p.mH) + (p.wX + p.mX) := by
  rw [sqN_stpsOps, ← rtSqs_sum]
  unfold rtPartStps
  rw [rtSqs_append, rtSqs_append, rtSqs_append, rtSqs_append, rtSqs_opsStps, rtSqs_mStps, rtSqs_pcsStps,
    rtSqs_pcsStps, rtSqs_pcsStps]
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_cons, List.sum_nil]
  omega

/-! ## 2. IN-C's counts on every decoded segment -/

/-- **IN-C's operation and squeeze counts on EVERY decoded segment** (`JInSeg` carries the decoder's shape), at every
IN-C verifier with the installed contract `RtInc`: no acceptance needed. -/
theorem jcInC_count (Vi : IncV) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (p : RtPart) (Gs : StageGeom)
    (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (seg : JInSeg Vi p) :
    (stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))).length = (jIncPart p).len
      ∧ sqN (stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))) = (jIncPart p).sq := by
  have hsh := seg.2
  obtain ⟨hl, hq, -⟩ := rt_stagePre Lq hL20 (Vi.bp cx0) seg.1.core (incHeadDraws Vi.pub)
    (jIncFrameOps Vi) hsh.1 (I.hgt ()) (fun j hj => (I.hgeomL () cx0 j hj).2) (jIncFrameOps_fit Vi Lq hL20)
  have hp1 : 12 + incHeadDraws Vi.pub + ZK60.Exec.Link.shapeLen (Vi.bp cx0) 0 (Vi.bp cx0).geom.slots = p.pre :=
    I.hpre () cx0
  have hp2 : incHeadDraws Vi.pub + ZK60.Exec.Link.shapeSq (Vi.bp cx0) 0 (Vi.bp cx0).geom.slots = p.preSq :=
    I.hpsq () cx0
  have hlen : (jIncData Vi cx0 seg.1).pre.length = (jIncPart p).pre := by
    show (jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) seg.1.core (incHeadDraws Vi.pub)
      ++ Block.fullOps (Vi.bp cx0) 0 seg.1.core.slots)).length = p.pre - 3
    rw [hl]
    simp only [jIncFrameOps, List.length_cons, List.length_nil]
    omega
  have hsq : sqN (jIncData Vi cx0 seg.1).pre = (jIncPart p).preSq := by
    show sqN (jIncFrameOps Vi ++ (StageFS.stageRootOps (Vi.bp cx0) seg.1.core (incHeadDraws Vi.pub)
      ++ Block.fullOps (Vi.bp cx0) 0 seg.1.core.slots)) = p.preSq
    rw [hq, jIncFrameOps_sq]
    omega
  refine ⟨rtPartStps_length _ _ hlen (hsh.1.2.2.2.2.2.2.2.1.trans (I.hgA ()))
    (hsh.1.2.2.2.2.2.2.2.2.1.trans (I.hgH ())) hsh.2, ?_⟩
  rw [jcPartSq, hsq]
  rfl

/-! ## 3. At J's installed run schedule -/

section Inst

variable {L : ℕ} {SrcC Bytes Blk WideClaims JointProof : Type}

/-- `jRtInst`'s IN-C operations and count (definitional). -/
theorem jcRtInst_in {Hdr : Type} (key : Option Dig) (domain : List UInt8) (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW)
    (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (I : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV) (stmtD : (QB L → Dig) → Dig → Dig) (bdig : (QB L → Dig) → ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) (stmtD G))
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) (bdig G)) :
    (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs).inOps
        = (fun seg => stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
      ∧ (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs).inLen = (jIncPart p).len :=
  ⟨rfl, rfl⟩

/-- **`hin` at J's installed run schedule**: for EVERY segment-0 decoder `decIn0`, IN-C's operations on every decoded
segment have `Rt.inLen` operations and `(jIncPart p).sq` squeezes (the exact `hin` of `HdrRep.jcInst_hsq` with
`inOps := Rt.inOps`, `inLen := Rt.inLen`, `inSq := (jIncPart p).sq`). -/
theorem jcInst_hin {Hdr : Type} (key : Option Dig) (domain : List UInt8) (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW)
    (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (I : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV) (stmtD : (QB L → Dig) → Dig → Dig) (bdig : (QB L → Dig) → ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) (stmtD G))
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) (bdig G))
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) :
    ∀ (raw : List UInt8) (a p' : Dig) (d : JInSeg Vi p × Dig × Dig), decIn0 raw a p' = some d →
      ((jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs).inOps d.1).length
          = (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs).inLen
        ∧ sqN ((jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs).inOps d.1)
          = (jIncPart p).sq :=
  fun _ _ _ d _ => jcInC_count Vi L hL20 p Gs I cx0 d.1

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- The part with every count `0`. -/
def ncPart0 : RtPart := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Data with the given single phase and empty openings. -/
def ncData (pre : List Op) : RtData := ⟨pre, ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩⟩

/-- Witness: at `ncPart0` and an empty single phase, the part has `67` squeezes (`M`'s fixed runs). -/
theorem jcPartSq_nil : sqN (stpsOps (rtPartStps ncPart0 (ncData []))) = 67 := by
  rw [jcPartSq]
  rfl

/-- **Failure fixture**: one squeeze more in the single phase is one squeeze more in the part. -/
theorem jcPartSq_one : sqN (stpsOps (rtPartStps ncPart0 (ncData [Op.squeeze]))) = 68 := by
  rw [jcPartSq]
  rfl

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises _ := True
  honestAccepts pre := sqN (stpsOps (rtPartStps ncPart0 (ncData pre))) = 67 + sqN pre

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[Op.squeeze], trivial, by
    show sqN (stpsOps (rtPartStps ncPart0 (ncData [Op.squeeze]))) = 67 + sqN [Op.squeeze]
    rw [jcPartSq_one]
    rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.InCnt
