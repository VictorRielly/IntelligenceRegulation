/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 14: **IN-C's prefix of J's run at ANY block stage and
block tower.**

The extractor-generic IN-C stack's trace layer (`SWRd`, `SWCvU`, `SWCvL`) reads a trace of v1's run type
`JRunBridge.JTrace` (block tower `jBlockTower` at a fixed first rung) and its operations `JRt.preOps mS T 0`. S's run has
the rule-`lrV2` block tower (`FamLJ.iBTL`: `SBTrace.JTraceG` at `laterChainR lrV2` and an oracle-indexed first rung). IN-C
reads only the run's prefix before block `0` (the header, `bind_root`'s two absorbs, IN-C's operations), which does not
depend on the block stage or the block tower. This file states that prefix for a trace `T` of `ZK60.J.RunTrace` at ANY
block stage `Bk` and block tower `BT`:

* **`bindPreT`**, **`pre0T`** (the bind prefix and the run's operations before block `0`); **`bindPreT_v1`**,
  **`pre0T_v1`** (at v1's trace they are `JRt.bindPre` and `JRt.preOps mS T 0`), **`pre0T_G`** (at the generic tower's
  trace they are `SBTrace.preOpsG … 0`);
* the three trace facts the IN-C stack reads, at any `Bk` / `BT`: **`jInHead_opsT`** (`JRunProf.jInHead_ops`),
  **`jcsr_hXT`** (`RunRd.jcsr_hX`, through `jcRoot_trace`), **`jcsp_fit0T`** (`RunPv.jcsp_fit0`);
* `pre0T_bindPre` (the prefix starts with the bind prefix).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `bind_root`'s two absorbs fit `L = 2^20` (`jcsr_bind_fit`),
so `jcsp_fit0T`'s fit clause is met by its middle part; failure control: at `L = 0` they do not fit (a `jBindOps`
absorb has positive length).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrace
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV
open ZK60.J
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.ProtocolClassify (StgVw stgVw stgCuts)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_preOps0 jcsr_bind_fit)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)

section Pre

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {l : ℕ} {segs : (QB L → Dig) → List Bytes}
  {Bk : BlockSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {BT : ZK60.B6b.BlockTowerIface (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).TS
    (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).CS (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).Dig
    (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).SrcClaims
    (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).TowerProof}

/-- **The bind prefix of a trace at any block stage and tower**: the header and `bind_root`'s two absorbs. -/
def bindPreT (Rt : JRt key domain L E R I) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G)) : List Op :=
  Rt.hdr ++ jBindOps (Rt.stmtD G ((R G).state T.tr0)) T.root

/-- **The run's operations before block `0`**: the bind prefix and IN-C's operations. -/
def pre0T (Rt : JRt key domain L E R I) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G)) : List Op :=
  bindPreT Rt T ++ Rt.inOps T.inSeg

theorem pre0T_bindPre (Rt : JRt key domain L E R I) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G)) :
    ∃ rest, pre0T Rt T = bindPreT Rt T ++ rest := ⟨_, rfl⟩

/-- **IN-C's head transcript at any block stage and tower** (`JRunProf.jInHead_ops`). -/
theorem jInHead_opsT (Rt : JRt key domain L E R I) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G)) :
    (R G).bindRoot ((R G).state T.tr0) T.root T.tr0
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (bindPreT Rt T) := by
  have e := Rt.hstart G T.tr0 T.htr0
  rw [Rt.hbind G]
  unfold bindPreT
  rw [runOps_append, ← e]

/-- **`hX` at any block stage and tower** (`RunRd.jcsr_hX`): the view's matrix at J's root position, after the bind
prefix, is `jcXr`. -/
theorem jcsr_hXT {K : Type} (Rt : JRt key domain L E R I) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (rest : List Op) :
    jXv xJ Rt.rootPos (stgVw absOf (Lg G) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      (bindPreT Rt T ++ rest))) = jcXr xJ absOf Lg E R segs G := by
  have hr : jcXr xJ absOf Lg E R segs G
      = xJ (Block.cutO absOf (some T.root.toList) (Lg G)) (some T.root.toList) := by
    rw [jcRoot_trace T zeroDig]
    rfl
  rw [hr]
  unfold bindPreT JRt.rootPos
  exact jXv_run xJ absOf (Lg G) (liftH G) _ Rt.hdr _ T.root rest

/-- **The operations before block `0`'s two stage absorbs fit `L` and have a fixed count**, at any block stage and
tower (`RunPv.jcsp_fit0`). -/
theorem jcsp_fit0T (hL20 : 2 ^ 20 ≤ L) (Rt : JRt key domain L E R I) {G : QB L → Dig}
    (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G)) :
    (∀ op ∈ pre0T Rt T ++ jStageOps 0 (Rt.bdig G 0), op.len ≤ L)
      ∧ (pre0T Rt T ++ jStageOps 0 (Rt.bdig G 0)).length = Rt.hdr.length + (2 + Rt.inLen) + 2 := by
  obtain ⟨-, hlen, hfitI⟩ := Rt.hin G T.inSeg _ T.tr1 T.inRecs T.pending none T.hinC
  refine ⟨?_, ?_⟩
  · intro op hop
    simp only [pre0T, bindPreT, List.mem_append] at hop
    rcases hop with ((h | h) | h) | h
    · exact Rt.hhdrFit op h
    · exact jcsr_bind_fit _ _ hL20 op h
    · exact hfitI op h
    · simp only [jStageOps, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact jop_fit hL20 (by simp [ZK60.ProtocolClassify.labRunStage]) (jle64_len _)
      · exact jop_fit hL20 (by simp [ZK60.ProtocolClassify.labRunBlock]) (jdig_len _)
  · simp only [pre0T, bindPreT, List.length_append, hlen, jBindOps, jStageOps, List.length_cons, List.length_nil]
    omega

end Pre

/-! ## 2. The two instances -/

section Inst

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **At v1's trace the bind prefix is `JRt.bindPre`.** -/
theorem bindPreT_v1 (Rt : JRt key domain L E R I) {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) :
    bindPreT Rt T = Rt.bindPre T := rfl

/-- **At v1's trace the prefix is `JRt.preOps … 0`.** -/
theorem pre0T_v1 (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) : pre0T Rt T = Rt.preOps mS T 0 := by
  rw [jcsr_preOps0]
  rfl

/-- **At the generic tower's trace the prefix is `SBTrace.preOpsG … 0`.** -/
theorem pre0T_G {LC : (HIn → Dig) → ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer.LaterCh}
    {fH : (HIn → Dig) → SrcC → FirstBlock FP} (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : SBTrace.JTraceG E R I JT J LC tags cfg fH l segs G) : pre0T Rt T = SBTrace.preOpsG Rt mS T 0 := by
  simp only [pre0T, bindPreT, SBTrace.preOpsG, List.range_zero, List.flatMap_nil, List.append_nil]

end Inst

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Fixture.** `bind_root`'s two absorbs fit `L = 2^20`. -/
theorem fx_bind_fit (sd root : Dig) : ∀ op ∈ jBindOps sd root, op.len ≤ 2 ^ 20 :=
  jcsr_bind_fit sd root le_rfl

/-- **Failure fixture.** At `L = 0` the first absorb of `bind_root` does not fit. -/
theorem fx_bind_nofit (sd root : Dig) : ¬ ∀ op ∈ jBindOps sd root, op.len ≤ 0 := by
  intro h
  have h1 := h _ (List.mem_cons_self ..)
  simp [Op.len] at h1

/-- Premises: a query bound of at least `2^20` bytes. Honest: `bind_root`'s absorbs fit (`fx_bind_fit`); control: at
`L = 0` they do not (`fx_bind_nofit`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := (∀ sd root : Dig, ∀ op ∈ jBindOps sd root, op.len ≤ L)
    ∧ ∀ sd root : Dig, ¬ ∀ op ∈ jBindOps sd root, op.len ≤ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), (le_rfl : 2 ^ 20 ≤ 2 ^ 20), fx_bind_fit, fx_bind_nofit⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr
