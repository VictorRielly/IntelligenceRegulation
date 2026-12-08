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

S's run schedule at the deployed configuration, shared by the IN-C stack's fixtures: **`fxCfgS`** (`DeployedV2Inst`'s
`jDeployedConfigS jZeroRun`), **`fxRtS`** (`FarDepSJ.jRtIVL lrV2` there at query bound `2^20`), `fxRtS_hdr` (`8`),
`fxRtS_inLen` (`602`), **`fx_hIvS`** (`hIv` at S's stage family `iI`).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's schedule every trace's prefix `pre0T` before block
`0`'s stage absorbs fits `2^20` and counts `614` (`fx_pre0S`); failure control: at `L = 0` the bind absorbs do not fit
(a `jBindOps` absorb has positive length).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrace
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst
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

/-! ## 3. S's run schedule at the deployed configuration, and non-vacuity -/

section FxS

open ZK60.ProtocolClassify (ClsStmt clsHdrOps_length rcCx0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS jZeroRun jDeployedConfigS_hdr jDeployedConfigS_dom)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (jRtIVL viDS pDS icsDS pubAt_inputS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (stagePub_inC)

/-- S's deployed configuration at the zero-block run statement (`DeployedV2Inst`): every exported J v2 constant. -/
abbrev fxCfgS := jDeployedConfigS jZeroRun

theorem fx_hsS : decodeLink (startMsg fxCfgS.domain) = none := (jDeployedConfigS_dom jZeroRun).2.1

theorem fx_hLS : (startMsg fxCfgS.domain).length ≤ 2 ^ 20 := by
  rw [(jDeployedConfigS_dom jZeroRun).2.2]; norm_num

theorem fx_hhfS (s : ClsStmt Unit) :
    64 + ((fxCfgS.hw s.hdr).shape.length + (fxCfgS.hw s.hdr).params.length + (fxCfgS.hw s.hdr).chunk.length + 84)
      ≤ 2 ^ 20 :=
  (jDeployedConfigS_hdr jZeroRun (le_refl (2 ^ 20)) s.hdr).2.2.2

/-- **S's run schedule at the deployed configuration** (query bound `2^20`): `FarDepSJ.jRtIVL` at rule `lrV2`, the
`Rt` of the bundle's far facts (`FarDepSJ.farFactsS_dep`) at `jDeployedConfigS jZeroRun` and statement `s`. -/
noncomputable def fxRtS (s : ClsStmt Unit) :=
  jRtIVL lrV2 fxCfgS.key fxCfgS.domain fxCfgS.hw s (fx_hhfS s) (le_refl (2 ^ 20)) (fxCfgS.pubAt s) (viDS fxCfgS)
    (pubAt_inputS fxCfgS s) (icsDS (le_refl (2 ^ 20)) fxCfgS s) rcCx0 fxCfgS.baseEntry

/-- S's header is eight operations. -/
theorem fxRtS_hdr (s : ClsStmt Unit) : (fxRtS s).hdr.length = 8 := clsHdrOps_length _ _ _

/-- S's IN-C operations: `602` (`InNdSJ.jIncLen_S`). -/
theorem fxRtS_inLen (s : ClsStmt Unit) : (fxRtS s).inLen = 602 := by
  show (jIncPart (pDS fxCfgS)).len = 602
  exact ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ.jIncLen_S lrV2 fxCfgS.P₀.stageTag fxCfgS.P₀.statement
    fxCfgS.P₀.embeddingDigest fxCfgS.P₀.embeddingFold fxCfgS.P₀.inRow

/-- **`hIv` at S's stage family, at any deployed configuration** (`WireVerifyH.stagePub_inC`): an accepted IN-C step
of `iI (pubAt s)` is an accepted `jIncVerify` at S's deployed IN-C verifier. -/
theorem hIv_cfgS {Hdr PB Θ : Type} {R : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0} {Lq : ℕ}
    (cfg : ZK60.Lib.SegmentRun.JPrivacy.DeployedV2.JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) :
    ∀ (G : QB Lq → Dig) seg t t' recs pend br,
      (iI (Vi := viDS cfg) (p := pDS cfg) (L := Lq) (cfg.pubAt s) G).inC seg t = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) (viDS cfg) e seg.1 t = .ok ((recs, pend), t') :=
  fun G _ _ _ _ _ _ h => ⟨_, stagePub_inC (H := liftH G) (V := cfg.pubAt s) h⟩

/-- `hIv` at S's stage family at the deployed configuration `fxCfgS` (`hIv_cfgS` applied). -/
theorem fx_hIvS (s : ClsStmt Unit) :
    ∀ (G : QB (2 ^ 20) → Dig) seg t t' recs pend br,
      (iI (Vi := viDS fxCfgS) (p := pDS fxCfgS) (L := 2 ^ 20) (fxCfgS.pubAt s) G).inC seg t
        = some (t', recs, pend, br) →
      ∃ e, jIncVerify (liftH G) (viDS fxCfgS) e seg.1 t = .ok ((recs, pend), t') :=
  hIv_cfgS fxCfgS s

end FxS

section NonVac

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}

/-- The prefix count of a run schedule: on every trace (any block stage, tower, joint tower, length and segments), the
operations before block `0`'s two stage absorbs fit `L` and number `n`. -/
def fxPre0Cnt (Rt : JRt key domain L E R I) (n : ℕ) : Prop :=
  ∀ (G : QB L → Dig) (Bk : BlockSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (BT : ZK60.B6b.BlockTowerIface (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).TS
      (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).CS (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).Dig
      (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).SrcClaims
      (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof).TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Bytes) (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G)),
    (∀ op ∈ pre0T Rt T ++ jStageOps 0 (Rt.bdig G 0), op.len ≤ L)
      ∧ (pre0T Rt T ++ jStageOps 0 (Rt.bdig G 0)).length = n

end NonVac

section NonVacS

open ZK60.ProtocolClassify (ClsStmt)

/-- **Fixture at S's schedule**: every trace's prefix before block `0`'s stage absorbs fits `2^20` and has
`8 + (2 + 602) + 2 = 614` operations (`jcsp_fit0T`, `fxRtS_hdr`, `fxRtS_inLen`). -/
theorem fx_pre0S (s : ClsStmt Unit) : fxPre0Cnt (fxRtS s) 614 := by
  intro G Bk BT JT l segs T
  obtain ⟨h1, h2⟩ := jcsp_fit0T (le_refl (2 ^ 20)) (fxRtS s) T
  refine ⟨h1, ?_⟩
  rw [h2, fxRtS_hdr, fxRtS_inLen]

/-- **Failure fixture.** At `L = 0` the first absorb of `bind_root` does not fit. -/
theorem fx_bind_nofit (sd root : Dig) : ¬ ∀ op ∈ jBindOps sd root, op.len ≤ 0 := by
  intro h
  have h1 := h _ (List.mem_cons_self ..)
  simp [Op.len] at h1

/-- Premises: S's deployed header fits `2^20` at the statement. Honest: at S's run schedule (`fxRtS`, the deployed
configuration's `jRtIVL lrV2`) the prefix `pre0T` before block `0`'s stage absorbs fits and counts `614` on every
trace; control: at `L = 0` the bind absorbs do not fit (`fx_bind_nofit`), so the fit clause is not automatic. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := 64 + ((fxCfgS.hw s.hdr).shape.length + (fxCfgS.hw s.hdr).params.length
    + (fxCfgS.hw s.hdr).chunk.length + 84) ≤ 2 ^ 20
  honestAccepts s := fxPre0Cnt (fxRtS s) 614 ∧ ∀ sd root : Dig, ¬ ∀ op ∈ jBindOps sd root, op.len ≤ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, fx_hhfS _, fx_pre0S _, fx_bind_nofit⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr
