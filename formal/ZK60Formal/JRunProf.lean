/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, MILESTONE 5 (a partial): **J's run as ONE transcript with fixed
positions (W16R2's `RtRun.tr` pattern for J's order), the stages' IO functionals reading J's planes over the view,
their IO half on that view, and the IN-C decoder `decode_joint_in` modelled.**

Read 2026-12-02 at head 754e536af (paths relative to `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`; nothing
there is changed):
* `token_io/classify_joint_run.rs:16-108` (the order: the common entry's header, segment 0 decoded by
  `decode_joint_in`, `bind_root` BEFORE IN-C, IN-C, the 26 blocks, OUT-C, the census, J's opening on the same root);
* `joint_boundary.rs:146-169` (`bind_root`: `joint-boundary-statement`, then `joint-boundary-root` = J's root: so J's
  root is the run transcript's item `hdr + 1`, below both stage heads);
* `token_io/compact_wire/joint.rs:14-37` (`joint_openings`: `total = TOTAL`, the magic, no `B` root, index `0`, ONE
  close for the incoming endpoint; four openings `M`, `A`, `H`, the close), `:71-103` (`decode_joint`: the limit, the
  header, J's root (`take 32`), the prefix body with the roots `A`, `H`, `M`, the four openings decoded against the keys
  `[M, A, H, incoming]`, the trailer, no trailing bytes, then the ORDINARY `StageSegGeom::decode` of the plain bytes),
  `:106-111` (`decode_joint_in`);
* `token_io/stage_in_c.rs:258`, `stage_out_c.rs:449` (IN-C's census record is its `B_in` output, OUT-C's its `B_out`
  input; J7 milestone 3's `jrun_stages_io`).

**What is proved.**
* `JRt.bindPre`, **`JRt.preOps_bindPre`**, `JRt.preOps_step`, `JRt.preOps_mono`: the run's operations before any
  block start with the header and `bind_root`'s two absorbs, and grow by whole steps.
* `JRt.tr` (**THE RUN'S TRANSCRIPT up to OUT-C's head**: `opTrace` of the run's operations through the 26 blocks, from
  the fresh keyed transcript; its data include oracle-fixed values: the binding digest and the towers' terminals, read
  off the trace, so unlike W16R2's `rtTr` it is indexed by the oracle's trace, not by an oracle-free reading),
  **`JRt.tr_prefix`** (the transcript entering block `k` is a prefix of it), `JRt.rootPos`, **`jRoot_absAt`** (item
  `hdr + 1` absorbs J's root, on every operation list starting with the bind prefix), `jInHead_ops`, `jOutHead_ops`
  (IN-C's and OUT-C's heads are transcripts of operation lists starting with the bind prefix).
* `jXv` (J's matrix over the view: an extractor `xJ` at the log cut and the bytes of the root the view absorbs at
  `rootPos`), **`jCsIOI`**, **`jCsIOO`** (THE STAGES' IO SEMANTICS ON J'S PLANES: IN-C's `.out` claims are `ioSem` at
  census site `0`, OUT-C's `.inp` claims at site `53`; IN-C's `.inp`, the input token endpoint, is W16R2's functional
  `epX`, kept by J), **`vwLoc_jCsIOI`**, **`vwLoc_jCsIOO`** (they read the view below every stage head: J's root is
  absorbed before IN-C), `jCsIOI_value`, `jCsIOO_value` (they read a claim's functional only), **`jXv_run`** (on J's
  run every such view reads the matrix extracted at J's root).
* **`jrun_stages_io_view`**: on every trace of an accepted J run whose census is true of `X`, and with `X` the matrix
  extracted at J's root, every `B_in` claim IN-C leaves and every `B_out` claim OUT-C opens is TRUE under `jCsIOI` /
  `jCsIOO` at EVERY view of J's run transcript past J's root: the IO half of the stages' `StgTrueAt` on J's run.
* `jTake`, `jDigOf`, `jDecOpens`, **`decodeJointIn`** (a model of `decode_joint_in`: the four opening decoders
  abstract, the header J6's `rdJHeader TOTAL 0 binding start`, Antigravity's Audit E), **`decodeJointIn_stage`** (an accepted segment is the ordinary decoder's output on the
  plain bytes), **`decodeJointIn_shaped`** (so it has `JIncShaped`'s shape, by W16R2's `rt_decodeStage_spec` and W16R2's
  IN-C contract), **`jDecIn`** (the model with J1's `decodeIn` type, landing in `JInSeg`), `jDecIn_some`, `jTrace_decIn`.
* `JStageIOV`, `jStageIOV_of`, **`jrun_knowledge_m5`**: `jrun_knowledge_inst` with the stage terms' events carrying
  the IO half at J's views (so the stage terms are now exactly the stages' relation-and-doom terms over J's planes),
  under the extraction hypothesis `hXJ` (D89, beside `hcsIO`).

**What remains explicit, and why this is a partial.** The knowledge half proper: W16R2's `shdU1_inst_hdin_cl` /
`shdU1_inst_hdout` go through `shd_hdinX_gen_w16` / `shd_outc_doomAt_w16`, whose algebra reads the IO as W16R2's
BOUNDARY matrices (`bxUxVW16`: rows by `2^14 + 280` columns, `claimSem`'s row and column weights, the `In` table at
`(c, 0)` equal to `B_out`'s plane reader, `outc_identIn_w16`). On J the IO is `ioSem` (the data part on plane `siteRow s`
through the data evaluation `ev`, the mask parts on the site's mask pair). Porting those identities needs `ev` concrete
(the multilinear evaluation of a dyadic cube of J's plane, abstract since J2/J5) and `StgCsIODeg` for `jCsIOI` /
`jCsIOO`; and the doom covers need W16R2's kinds (`rtKoW`) on `JRt.tr`, whose positions are fixed here but whose parts do
not have W16R2's `RtPart` schedule (J's blocks open `A`/`H` through the tower). Also explicit: `hRp`, `hcsIO`, `hXJ`
(D89), OUT-C's own transcript contract (its operations after its head), the first rung, the later rungs' Fiat–Shamir
lift, the 97-bit budget.

**The J7 kill line** (a stage's knowledge on J's run needs a check the Rust does not make, or the stage functionals
cannot read J's planes as the code lays them out) is NOT met: J's root is absorbed at item `hdr + 1`, before both stage
heads, so the IO functionals are view-local (`vwLoc_jCsIOI`, `vwLoc_jCsIOO`) exactly as W16R2's are below its `B` roots;
every IO claim either stage proves is a census record that J's tower binds on that same root (`T.hJ`); and the IN-C
decoder's shape is the ordinary decoder's (`compact_wire/joint.rs:102`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunInst
import ZK60Formal.RunStgShieldDef

set_option autoImplicit false

namespace ZK60.J.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc ssh_absAt_eq)
open scoped ENNReal

/-! ## 1. J's run as one transcript with fixed positions -/

section RunTr

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
variable {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
  {segs : (QB L → Dig) → List Bytes}

/-- **J's root's position** on the run transcript: after the header's operations and `bind_root`'s statement
absorb. -/
def JRt.rootPos (Rt : JRt key domain L E R I) : ℕ := Rt.hdr.length + 1

/-- **The bind prefix**: the header's operations, then `bind_root`'s two absorbs on the binding digest and J's root. -/
def JRt.bindPre (Rt : JRt key domain L E R I) {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) :
    List Op :=
  Rt.hdr ++ jBindOps (Rt.stmtD G ((R G).state T.tr0)) T.root

/-- The run's operations before block `k` start with the bind prefix. -/
theorem JRt.preOps_bindPre (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) :
    ∃ rest, Rt.preOps mS T k = Rt.bindPre T ++ rest :=
  ⟨_, by unfold JRt.preOps JRt.bindPre; exact List.append_assoc _ _ _⟩

/-- One more block's steps. -/
theorem JRt.preOps_step (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) :
    ∃ more, Rt.preOps mS T (k + 1) = Rt.preOps mS T k ++ more := by
  refine ⟨if hj : k < ZK60.J.blocks then jStageOps k (Rt.bdig G k) ++ jBlkOps (liftH G) J tags cfg first mS (T.blk k hj)
    else [], ?_⟩
  unfold JRt.preOps
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  simp only [List.append_assoc]

/-- The run's operations grow by whole steps. -/
theorem JRt.preOps_mono (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) :
    ∀ d, ∃ more, Rt.preOps mS T (k + d) = Rt.preOps mS T k ++ more
  | 0 => ⟨[], by simp⟩
  | d + 1 => by
    obtain ⟨m1, h1⟩ := JRt.preOps_mono Rt mS T k d
    obtain ⟨m2, h2⟩ := JRt.preOps_step Rt mS T (k + d)
    exact ⟨m1 ++ m2, by rw [← Nat.add_assoc, h2, h1, List.append_assoc]⟩

/-- **J'S RUN TRANSCRIPT up to OUT-C's head**: the trace of the run's operations through the 26 blocks, from the fresh
keyed transcript. -/
def JRt.tr (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) : List (TItem × Dig) :=
  opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T ZK60.J.blocks)

/-- **The transcript entering block `k` is a prefix of the run's transcript** (`RtRun.tr`'s one-transcript property,
for J). -/
theorem JRt.tr_prefix (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) (k : ℕ) (hk : k ≤ ZK60.J.blocks) :
    opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T k)
      = (Rt.tr mS T).take (Rt.preOps mS T k).length := by
  obtain ⟨more, hm⟩ := JRt.preOps_mono Rt mS T k (ZK60.J.blocks - k)
  rw [Nat.add_sub_cancel' hk] at hm
  unfold JRt.tr
  rw [hm, opTrace_append, List.take_left' (opTrace_length _ _ _)]

/-- **Item `hdr + 1` absorbs J's root**, on every operation list that starts with the header and `bind_root`. -/
theorem jRoot_absAt (H : HIn → Dig) (t0 : Tr) (hdr : List Op) (sd root : Dig) (rest : List Op) :
    Block.absAt (opTrace H t0 (hdr ++ jBindOps sd root ++ rest)) (hdr.length + 1) = some root.toList := by
  rw [opTrace_append H t0 (hdr ++ jBindOps sd root) rest, opTrace_append H t0 hdr (jBindOps sd root),
    List.append_assoc, ZK60.Exec.Link.absAt_append_right' _ _ hdr.length 1 (opTrace_length H t0 hdr),
    ZK60.Exec.Link.absAt_append_left _ _ 1 (by rw [opTrace_length]; simp [jBindOps])]
  simp [jBindOps, opTrace, Block.absAt]

/-- On J's run transcript, item `rootPos` absorbs J's root. -/
theorem JRt.tr_root (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTrace E R I JT J tags cfg first l segs G) :
    Block.absAt (Rt.tr mS T) Rt.rootPos = some T.root.toList := by
  obtain ⟨rest, h⟩ := JRt.preOps_bindPre Rt mS T ZK60.J.blocks
  unfold JRt.tr JRt.rootPos
  rw [h]
  exact jRoot_absAt _ _ _ _ _ _

/-- **IN-C's head**: the transcript IN-C reads is that of the bind prefix (`classify_joint_run.rs:42-56`). -/
theorem jInHead_ops (Rt : JRt key domain L E R I) {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) :
    (R G).bindRoot ((R G).state T.tr0) T.root T.tr0
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T) := by
  have e := Rt.hstart G T.tr0 T.htr0
  rw [Rt.hbind G]
  unfold JRt.bindPre
  rw [runOps_append, ← e]

/-- **OUT-C's head**: the transcript OUT-C reads is that of the run's operations through the 26 blocks (`jst_ops`),
which start with the bind prefix. -/
theorem jOutHead_ops (Rt : JRt key domain L E R I) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    {G : QB L → Dig} (T : JTrace E R I JT J tags cfg first l segs G) :
    (T.st ZK60.J.blocks).1 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.preOps mS T ZK60.J.blocks)
      ∧ ∃ rest, Rt.preOps mS T ZK60.J.blocks = Rt.bindPre T ++ rest :=
  ⟨jst_ops Rt mtag mS hPm hgeom hdecS T ZK60.J.blocks le_rfl, JRt.preOps_bindPre Rt mS T ZK60.J.blocks⟩

end RunTr

/-! ## 2. The stages' IO functionals on J's planes, over the view -/

section View

variable {K : Type} [Field K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) {L : ℕ}

/-- **J's matrix over the view**: the extractor `xJ` at the log cut the view shows at `pos` and the bytes the view
absorbs there (on J's run, `pos` is J's root's position: `jXv_run`). -/
def jXv (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (v : StgVw L) : ℕ → K :=
  xJ (v.1 pos) (Block.absAt v.2 pos)

/-- **IN-C's IO semantics on J**: a claim on the input token endpoint (`.inp`) is W16R2's functional `epX` (J keeps that
opening); a claim on `B_in` (`.out`) is `ioSem` on J's plane `0` (census site `0`); `0` on `A`, `H` (read by `stgCsv`). -/
def jCsIOI (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (epX : StgVw L → Block.ZClaim → K) :
    StgVw L → Cm → Block.ZClaim → K :=
  fun v cm z =>
    match cm with
    | .inp => epX v z
    | .out => ioSem U ev (jXv xJ pos v) 0 z
    | _ => 0

/-- **OUT-C's IO semantics on J**: a claim on `B_out` (`.inp`) is `ioSem` on J's plane `26` (census site `53`); `0`
otherwise (OUT-C makes no claim on an output endpoint). -/
def jCsIOO (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) : StgVw L → Cm → Block.ZClaim → K :=
  fun v cm z =>
    match cm with
    | .inp => ioSem U ev (jXv xJ pos v) (ZK60.J.sites - 1) z
    | _ => 0

omit [Field K] [Algebra GF K] in
/-- `jXv` reads the view below `n` when `pos < n`. -/
theorem vwLoc_jXv (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos n : ℕ) (hn : pos < n) :
    VwLoc n (jXv xJ pos) := by
  intro v v' h1 h2
  unfold jXv
  rw [h1 pos hn, ssh_absAt_eq v.2 v'.2 n pos hn h2]

/-- **IN-C's IO semantics reads the view below `n`** (J's root below `n`, the endpoint's functional too). -/
theorem vwLoc_jCsIOI (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos n : ℕ) (hn : pos < n)
    (epX : StgVw L → Block.ZClaim → K) (hep : VwLoc n epX) : VwLoc n (jCsIOI U ev xJ pos epX) := by
  intro v v' h1 h2
  funext cm z
  cases cm with
  | a => rfl
  | h => rfl
  | inp => exact congrFun (hep v v' h1 h2) z
  | out =>
    show ioSem U ev (jXv xJ pos v) 0 z = ioSem U ev (jXv xJ pos v') 0 z
    rw [vwLoc_jXv xJ pos n hn v v' h1 h2]

/-- **OUT-C's IO semantics reads the view below `n`** (J's root below `n`). -/
theorem vwLoc_jCsIOO (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos n : ℕ) (hn : pos < n) :
    VwLoc n (jCsIOO U ev xJ pos) := by
  intro v v' h1 h2
  funext cm z
  cases cm with
  | a => rfl
  | h => rfl
  | out => rfl
  | inp =>
    show ioSem U ev (jXv xJ pos v) (ZK60.J.sites - 1) z = ioSem U ev (jXv xJ pos v') (ZK60.J.sites - 1) z
    rw [vwLoc_jXv xJ pos n hn v v' h1 h2]

/-- `ioSem` reads a claim's parts, not its value. -/
theorem ioSem_value (X : ℕ → K) (s : ℕ) (z : Block.ZClaim) (a : Fp2) :
    ioSem U ev X s { z with value := a } = ioSem U ev X s z := rfl

/-- IN-C's IO semantics reads a claim's functional only (`stgCsv_value`'s `hIO`). -/
theorem jCsIOI_value (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (epX : StgVw L → Block.ZClaim → K) (hep : ∀ v (z : Block.ZClaim) (a : Fp2), epX v { z with value := a } = epX v z) :
    ∀ v (cm : Cm) (z : Block.ZClaim) (a : Fp2),
      jCsIOI U ev xJ pos epX v cm { z with value := a } = jCsIOI U ev xJ pos epX v cm z := by
  intro v cm z a
  cases cm with
  | a => rfl
  | h => rfl
  | inp => exact hep v z a
  | out => exact ioSem_value U ev _ 0 z a

/-- OUT-C's IO semantics reads a claim's functional only. -/
theorem jCsIOO_value (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) :
    ∀ v (cm : Cm) (z : Block.ZClaim) (a : Fp2),
      jCsIOO U ev xJ pos v cm { z with value := a } = jCsIOO U ev xJ pos v cm z := by
  intro v cm z a
  cases cm with
  | a => rfl
  | h => rfl
  | out => rfl
  | inp => exact ioSem_value U ev _ (ZK60.J.sites - 1) z a

omit [Field K] [Algebra GF K] in
/-- **On J's run every view reads the matrix extracted at J's root**: at any operation list starting with the header and
`bind_root`, `jXv` at `hdr + 1` is `xJ` at the prover's log cut at J's root and J's root's bytes. -/
theorem jXv_run (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : List (QB L × Dig)) (H : HIn → Dig) (t0 : Tr) (hdr : List Op) (sd root : Dig) (rest : List Op) :
    jXv xJ (hdr.length + 1) (stgVw absOf Lg (opTrace H t0 (hdr ++ jBindOps sd root ++ rest)))
      = xJ (Block.cutO absOf (some root.toList) Lg) (some root.toList) := by
  simp only [jXv, stgVw, stgCuts, jRoot_absAt]

end View

/-! ## 3. The stages' IO half on J's view -/

section IOView

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Bytes : Type}
variable {key : Option Dig} {domain : List UInt8}

/-- **THE STAGES' IO HALF ON J'S VIEW.** On every trace of an accepted J run (IN-C, OUT-C as `jStageStepsS`) whose
census is true of `X`, with `X` the matrix extracted at J's root from the prover's log `Lg`: W16R2's IN-C slot phase
accepts on J's frame and every `B_in` claim it leaves is TRUE under `jCsIOI` at EVERY view of an operation list starting
with the bind prefix; W16R2's OUT-C slot phase accepts and every `B_out` claim it opens is TRUE under `jCsIOO` at every
such view. Both stage heads read such lists (`jInHead_ops`, `jOutHead_ops`), so this is the IO component of the stages'
`StgTrueAt` on J's run. -/
theorem jrun_stages_io_view (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (X : ℕ → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List Bytes}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G)
    (hc : CensusTrue U ev X T.c)
    (hX : X = xJ (Block.cutO absOf (some T.root.toList) Lg) (some T.root.toList)) :
    (∃ accW : Acc, (∃ recs t4, stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub (Vi.headCh (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))).1)) (incElog Vi.pub Vi.geo.bLogN)
        Fp2.zero Fp2.zero Fp2.zero [] 0 T.inSeg.1.core.slots {} (Vi.slotT (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))) = .ok (recs, accW, t4))
      ∧ ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
        jCsIOI U ev xJ Rt.rootPos epX (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (Rt.bindPre T ++ rest))) .out c = c.value.toK U)
    ∧ (∃ accW : Acc, (∃ ch recs t4, StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga T.outSeg.core
        (Vo.frame (liftH G) (T.st ZK60.J.blocks).1) = .ok (ch, recs, accW, t4))
      ∧ ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.inp →
        jCsIOO U ev xJ Rt.rootPos (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (Rt.bindPre T ++ rest))) .inp c = c.value.toK U) := by
  obtain ⟨⟨aI, hsI, hI⟩, ⟨aO, hsO, hO⟩⟩ := jrun_stages_io_S U hU ev X (liftH G) Vi p epRoot Vo T hc
  have hv : ∀ rest : List Op, jXv xJ Rt.rootPos (stgVw absOf Lg (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
      (Rt.bindPre T ++ rest))) = X := by
    intro rest
    unfold JRt.rootPos JRt.bindPre
    rw [jXv_run, hX]
  refine ⟨⟨aI, hsI, fun rest c hcm => ?_⟩, ⟨aO, hsO, fun rest c hcm => ?_⟩⟩
  · show ioSem U ev (jXv xJ Rt.rootPos _) 0 c = c.value.toK U
    rw [hv rest]
    exact hI c hcm
  · show ioSem U ev (jXv xJ Rt.rootPos _) (ZK60.J.sites - 1) c = c.value.toK U
    rw [hv rest]
    exact hO c hcm

end IOView

/-! ## 4. `decode_joint_in`, modelled -/

section DecIn

/-- `take(raw, n)` (`wire/joint.rs`): the first `n` bytes, refused when fewer remain. -/
def jTake (n : ℕ) (raw : List UInt8) : Except String (List UInt8 × List UInt8) :=
  if n ≤ raw.length then .ok (raw.take n, raw.drop n) else .error "joint wire: truncated"

/-- A 32-byte digest (`try_into()`, `"joint root size"`). -/
def jDigOf (b : List UInt8) : Except String Dig :=
  if h : b.length = 32 then .ok ⟨b, h⟩ else .error "joint root size"

/-- The openings decoded in order (`compact_wire/joint.rs:93-96`): opening `i` against key `keys[i]`, each returning
its plain bytes and the rest of the raw bytes (`Opening::decode`, abstract: `opDec`). -/
def jDecOpens (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) :
    ℕ → List (List UInt8) → List UInt8 → Except String (List UInt8 × List UInt8)
  | _, [], raw => .ok ([], raw)
  | i, k :: ks, raw =>
    opDec i k raw >>= fun p => jDecOpens opDec (i + 1) ks p.2 >>= fun q => .ok (p.1 ++ q.1, q.2)

/-- **`decode_joint_in`** (`compact_wire/joint.rs:71-111` with `Expect::In(incoming)`): the joint geometry check
(`joint_openings`, `geomOk`: `TOTAL`, the magic, no `B` root, index `0`, one close), the limit, the header
(`header(bytes, 0, binding, start)`, `wire/joint.rs:26-36`, `compact_wire/joint.rs:75`: J6's `rdJHeader` at
`TOTAL = BLOCKS + 2` and index `0`, which reads exactly `SEG_HEADER = runHeader = 88` bytes and compares the magic,
the binding, `TOTAL`, the index and the start tag with the verifier's), J's root (`take 32`), the prefix body and its roots `A`, `H`, `M`, the four openings against
`[M, A, H, incoming]`, the trailer, no trailing bytes, then the ORDINARY decoder (`StageSegGeom::decode`,
`decodeStage`) of the plain bytes (`bytes[..SEG_HEADER] ++ body ++ openings ++ trailer`). -/
def decodeJointIn (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (incoming binding start : Dig) (bytes : List UInt8) : Except String (StageSeg × Dig × Dig) :=
  if geomOk = false then .error "joint endpoint geometry does not match installed stage" else
  if limit < bytes.length then .error "joint endpoint exceeds its geometry" else
  ZK60.J.Blk.rdJHeader (ZK60.J.blocks + 2) 0 binding start bytes >>= fun hr =>
  jTake 32 hr.2 >>= fun p0 =>
  jDigOf p0.1 >>= fun jroot =>
  jTake (pfx - ZK60.J.Blk.runHeader) p0.2 >>= fun p1 =>
  jTake 32 p1.1 >>= fun pa =>
  jTake 32 pa.2 >>= fun ph =>
  jTake 32 ph.2 >>= fun pm =>
  jDecOpens opDec 0 [pm.1, pa.1, ph.1, incoming.toList] p1.2 >>= fun po =>
  jTake segTrailer po.2 >>= fun pt =>
  if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
  decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (p1.1 ++ (po.1 ++ pt.1))) >>= fun r =>
  .ok (r.1, jroot, r.2)

/-- **An accepted IN-C segment is the ordinary decoder's output** on some plain bytes. -/
theorem decodeJointIn_stage (g : StageGeom) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (incoming binding start : Dig) (bytes : List UInt8) (seg : StageSeg) (root e : Dig)
    (h : decodeJointIn g geomOk pfx limit segTrailer opDec incoming binding start bytes
      = .ok (seg, root, e)) :
    ∃ plain, decodeStage g binding start plain = .ok (seg, e) := by
  unfold decodeJointIn at h
  split_ifs at h with h1 h2
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, pt, -, h⟩ := h
  split_ifs at h with h3
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨r, hr, h⟩ := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl⟩ := h
  exact ⟨_, hr⟩

/-- **The decoder's shape, from the model**: with W16R2's IN-C contract `Ic` at the decoder's geometry (the geometry's
core is the verifier's, one close with the profile's group count), every segment `decodeJointIn` accepts has
`JIncShaped`'s shape (by W16R2's `rt_decodeStage_spec`). -/
theorem decodeJointIn_shaped {L : ℕ} (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool)
    (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (incoming binding start : Dig) (bytes : List UInt8) (seg : StageSeg) (root e : Dig)
    (h : decodeJointIn Gs geomOk pfx limit segTrailer opDec incoming binding start bytes
      = .ok (seg, root, e)) :
    JIncShaped Vi p seg := by
  obtain ⟨plain, hd⟩ := decodeJointIn_stage Gs geomOk pfx limit segTrailer opDec incoming binding start
    bytes seg root e h
  have hgt' : Gs.g.slots.length = Gs.g.terms.length := by
    rw [Ic.hgeo ()]
    exact Ic.hgt ()
  obtain ⟨-, hshape0, hclz⟩ := ZK60.ProtocolClassify.rt_decodeStage_spec hgt' hd
  obtain ⟨c, hc, hcg⟩ := Ic.hclose ()
  refine ⟨?_, ?_⟩
  · rw [Ic.hgeo ()] at hshape0
    exact hshape0
  · rw [hc] at hclz
    rw [ZK60.ProtocolClassify.rt_closes_head c seg.closes IncV.ozk0 hclz, hcg]

/-- **J1's `decodeIn` from the model** (`decode_joint_in`): the decoded segment lands in `JInSeg` (its shape proved by
`decodeJointIn_shaped`), with J's root and the end tag. Arguments in J1's order: the segment's bytes, the binding, the
start tag. -/
def jDecIn {L : ℕ} (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool)
    (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) : Option (JInSeg Vi p × Dig × Dig) :=
  match h : decodeJointIn Gs geomOk pfx limit segTrailer opDec incoming binding start bytes with
  | .ok (seg, root, e) =>
    some (⟨seg, decodeJointIn_shaped Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming binding
      start bytes seg root e h⟩, root, e)
  | .error _ => none

/-- `jDecIn` accepts exactly what `decodeJointIn` accepts. -/
theorem jDecIn_some {L : ℕ} (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool)
    (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) (s : JInSeg Vi p) (root e : Dig)
    (h : jDecIn Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming bytes binding start
      = some (s, root, e)) :
    decodeJointIn Gs geomOk pfx limit segTrailer opDec incoming binding start bytes
      = .ok (s.1, root, e) := by
  unfold jDecIn at h
  split at h
  · rename_i seg root' e' hd
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hd
  · cases h

/-- **On J's run with the modelled decoder**, segment 0 was decoded by `decode_joint_in` against the binding and the
start tag of the common entry's transcript: IN-C's segment and J's root are the model's output on `segs[0]`. -/
theorem jTrace_decIn {L : ℕ} {SrcC FP Blk WideClaims JointProof : Type}
    (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool)
    (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {I : (QB L → Dig) → StageSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    {segs : (QB L → Dig) → List (List UInt8)} {G : QB L → Dig}
    (hRi : (R G).decodeIn = jDecIn Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming)
    (T : JTrace E R I JT J tags cfg first l segs G) :
    (segs G)[0]? = some T.raw0
      ∧ decodeJointIn Gs geomOk pfx limit segTrailer opDec incoming ((R G).state T.tr0)
        ((R G).pos T.tr0) T.raw0 = .ok (T.inSeg.1, T.root, T.end0) := by
  refine ⟨T.hraw0, ?_⟩
  have h := T.hdecIn
  rw [hRi] at h
  exact jDecIn_some Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming _ _ _ _ _ _ h

end DecIn

/-! ## 5. Run soundness with the stages' IO half on J's view -/

section RunM5

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk WideClaims JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **The stages' IO half on J's view at oracle `G`**: on every trace, every `B_in` claim IN-C leaves and every `B_out`
claim OUT-C opens is true under `jCsIOI` / `jCsIOO` at every view of an operation list starting with the bind prefix
(`jrun_stages_io_view`'s conclusion, the slot loops' acceptance included). -/
def JStageIOV (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (absOf : QB L → Option (List UInt8)) (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    {key : Option Dig} {domain : List UInt8} {Bytes : Type} (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart)
    (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (l : ℕ)
    (segs : (QB L → Dig) → List Bytes)
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (G : QB L → Dig) : Prop :=
  ∀ T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G,
    (∃ accW : Acc, (∃ recs t4, stSlotsLoop (liftH G) (Vi.bp (incCtx Vi.pub (Vi.headCh (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))).1)) (incElog Vi.pub Vi.geo.bLogN)
        Fp2.zero Fp2.zero Fp2.zero [] 0 T.inSeg.1.core.slots {} (Vi.slotT (liftH G) T.inSeg.1.core
        (jIncFrame (liftH G) Vi ((R G).bindRoot ((R G).state T.tr0) T.root T.tr0))) = .ok (recs, accW, t4))
      ∧ ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.out →
        jCsIOI U ev xJ Rt.rootPos epX (stgVw absOf (Lg G) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (Rt.bindPre T ++ rest))) .out c = c.value.toK U)
    ∧ (∃ accW : Acc, (∃ ch recs t4, StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga T.outSeg.core
        (Vo.frame (liftH G) (T.st ZK60.J.blocks).1) = .ok (ch, recs, accW, t4))
      ∧ ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.inp →
        jCsIOO U ev xJ Rt.rootPos (stgVw absOf (Lg G) (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (Rt.bindPre T ++ rest))) .inp c = c.value.toK U)

/-- The IO half on J's view holds wherever the census is true of `X` and `X` is the matrix extracted at J's root. -/
theorem jStageIOV_of (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    {key : Option Dig} {domain : List UInt8} {Bytes : Type} (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart)
    (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (l : ℕ)
    (segs : (QB L → Dig) → List Bytes)
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (X : (QB L → Dig) → ℕ → K)
    (G : QB L → Dig)
    (hc : CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs U ev X G)
    (hX : ∀ T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l segs G,
      X G = xJ (Block.cutO absOf (some T.root.toList) (Lg G)) (some T.root.toList)) :
    JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT J tags cfg first l segs Rt G :=
  fun T => jrun_stages_io_view U hU ev (X G) xJ absOf (Lg G) epX Vi p epRoot Vo Rt T (hc T) (hX T)

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE, WITH THE STAGES' IO HALF ON J'S VIEW** (D63 lane J7, milestone 5, a
partial): `jrun_knowledge_inst` with the stage terms `hIn`/`hOut` asked only on the event where, in addition, every
`B_in` claim of IN-C and every `B_out` claim of OUT-C is TRUE under the stages' IO functionals on J's planes
(`jCsIOI`, `jCsIOO`) at every view of J's run past J's root (`JStageIOV`): the stage terms are now exactly the
stages' relation-and-doom terms over J's planes, the form W16R2's `shdU1_inst_hdin_cl` / `shdU1_inst_hdout` bound.
The extraction hypothesis `hXJ` (D89: J's census matrix `X` is the matrix extracted at J's root) joins `hcsIO`.
The conclusion includes the blocks' chaining `JChain` (slots 21 and 22; `jchain_planes`), at the added cost
`Σ_{k<26} εio k` (`hIO`, discharged by `jio_bound_run`, `JRunChain.lean`). -/
theorem jrun_knowledge_m5 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    -- the statement's header
    {Hdr : Type} (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW) (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    -- J's installed block parameters
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    -- the frame decoder's limits and expansion
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    -- the stages: W16R2's IN-C contract at J's IN-C verifier, OUT-C's verifier
    (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (I : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV)
    -- the run's components, installed
    (stmtD : (QB L → Dig) → Dig → Dig) (bdig : (QB L → Dig) → ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) (stmtD G))
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) (bdig G))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : ∀ k, (bi k).hdrLen = (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs).hdrLen
      (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH) k)
    -- the replay (D89)
    (hRp : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs
        G) k (hk : k < ZK60.J.blocks),
      Replays (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs) (fun _ => 23)
        (bi k).A G T k hk)
    -- extraction stability (D89)
    (hcsIO : ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G → ∀ k < ZK60.J.blocks, ∀ c,
      (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
        ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c)
    -- J's matrix extracted at J's root (D89), and the input endpoint's functional
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    (hXJ : ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G →
      ∀ T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs G,
        X G = xJ (Block.cutO absOf (some T.root.toList) (Lg G)) (some T.root.toList))
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev X G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs) G
      ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev X G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs) G
      ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < ZK60.J.blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (hM : ∀ k < ZK60.J.blocks, prH (evM U key domain hs hL k (bi k)) ≤ εM k)
    (hSc : ∀ k < ZK60.J.blocks, prH (evSc U key domain hs hL k (bi k)) ≤ εsc k)
    (hRel : ∀ k < ZK60.J.blocks, prH (evRel U key domain hs hL k (bi k)) ≤ εrel k)
    (hLk : ∀ k < ZK60.J.blocks, prH (evLk U key domain hs hL fams k (bi k)) ≤ εlk k)
    -- the chaining (slots 21 and 22): the blocks' common reading of J's planes, the IO slots' event
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < ZK60.J.blocks, prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ evIO U key domain hs hL π ix k (bi k) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G)
          (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
          (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
          JT l segs U ev X G ∧ InSat G ∧ OutSat G ∧ (∀ k < ZK60.J.blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range ZK60.J.blocks, εio k :=
  jrun_knowledge_inst U hU key domain hs hL hL20 hw s hhf tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first
    lim mLim expand maxTower Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs hRd JT l segs ev X fams hF hW h24 bi hjp
    hhl hRp hcsIO InSat OutSat εJ εIn εOut εfirst εlater εM εsc εrel εlk hJ
    (le_trans (jprH_mono fun G h => ⟨h.1, h.2.1, jStageIOV_of U hU ev xJ absOf Lg epX Vi p epRoot Vo JT _ tags _ first l
      segs _ X G h.2.1 (hXJ G h.1), h.2.2⟩) hIn)
    (le_trans (jprH_mono fun G h => ⟨h.1, h.2.1, jStageIOV_of U hU ev xJ absOf Lg epX Vi p epRoot Vo JT _ tags _ first l
      segs _ X G h.2.1 (hXJ G h.1), h.2.2⟩) hOut)
    hFirst hLater hM hSc hRel hLk π ix εio hIO

end RunM5

end ZK60.J.Run
