/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), closure C1: **the extraction hypothesis `hXJ` of
`jrun_knowledge_m5` discharged.**

`jrun_knowledge_m5` (`JRunProf.lean`) asks, beside `hcsIO`, that on every accepted run and for every trace `T`, J's
census matrix `X G` be the matrix `xJ` extracted from the prover's log `Lg G` cut at `T.root` (`hXJ`, D89). Here `X` is
DEFINED that way, at the root DECODED from segment 0 without reference to a trace (`jcRoot`: the common entry's
transcript, `segs[0]`, `decode_joint_in` against its binding and start tag; a fixed default when any of these is
missing). Every trace's root is that root (`jcRoot_trace`: all three are functions of the oracle, and a trace records
each), so `hXJ` holds for every trace (`jcXr_hXJ`), and `jrun_knowledge_c1` is `jrun_knowledge_m5` at that `X` with
`hXJ` removed. Every other hypothesis is `jrun_knowledge_m5`'s, unchanged. The decoded root is relative to the
SUPPLIED IN-C decoder `(R G).decodeIn` (`hRd` pins only the block frame decoder); the installed-byte reading
instantiates `(R G).decodeIn = jDecIn …` (`jTrace_decIn`, `JRunProf.lean`) at the final endpoint.

The inventory of the remaining hypotheses and the plan are in
`results/zk60_claude_lean_j7_closure_20261204/RECORD.md`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a concrete two-point fixture of the reader `jcRoot` on a concrete run
signature, entry and run steps: at the accepting fixture (segment 0 decodes) the reader returns the decoded root and a
trace-shaped record of the same three facts forces it; the refusing fixture (segment 0 does not decode) returns the
default.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunProf
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc)
open scoped ENNReal

/-! ## 1. The root decoded from segment 0 -/

section Root

/-- **J's root as the run decodes it** (`classify_joint_run.rs:34-41`): the common entry's transcript, segment 0,
`decode_joint_in` against the transcript's binding digest and position tag; `d` when any step is missing. -/
def jcRoot {Sg : ZK60.J.Sig} (E : ZK60.J.Entry Sg) (R : ZK60.J.RunSteps Sg) (segs : List Sg.Bytes) (d : Sg.Dig) :
    Sg.Dig :=
  match E.transcript with
  | none => d
  | some tr0 =>
    match segs[0]? with
    | none => d
    | some raw0 =>
      match R.decodeIn raw0 (R.state tr0) (R.pos tr0) with
      | none => d
      | some x => x.2.1

/-- **Every trace's root is the decoded root**: the trace records the entry's transcript, segment 0 and the decoder's
output. -/
theorem jcRoot_trace {Sg : ZK60.J.Sig} {E : ZK60.J.Entry Sg} {R : ZK60.J.RunSteps Sg} {B : ZK60.J.BlockSteps Sg}
    {I : ZK60.J.StageSteps Sg} {BT : ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof}
    {JT : ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof} {l : ℕ} {segs : List Sg.Bytes}
    (T : ZK60.J.RunTrace E R B I BT JT l segs) (d : Sg.Dig) : T.root = jcRoot E R segs d := by
  unfold jcRoot
  rw [T.htr0]
  simp only
  rw [T.hraw0]
  simp only
  rw [T.hdecIn]

end Root

/-! ## 2. J's matrix at the decoded root -/

section Mat

variable {K : Type} {L : ℕ} {SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **J's census matrix, extracted at the decoded root**: `xJ` at the log cut of `Lg G` at the decoded root's
bytes (the zero digest when nothing decodes). -/
def jcXr (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig))
    (E : (QB L → Dig) → ZK60.J.Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → ZK60.J.RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (segs : (QB L → Dig) → List Bytes) : (QB L → Dig) → ℕ → K :=
  fun G => xJ (Block.cutO absOf (some (jcRoot (E G) (R G) (segs G) zeroDig).toList) (Lg G))
    (some (jcRoot (E G) (R G) (segs G) zeroDig).toList)

/-- **`hXJ` holds at `jcXr`**, for every trace at every oracle (no acceptance needed). -/
theorem jcXr_hXJ (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig))
    (E : (QB L → Dig) → ZK60.J.Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → ZK60.J.RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → ZK60.J.StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    {FP : Type} (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (l : ℕ) (segs : (QB L → Dig) → List Bytes) (G : QB L → Dig)
    (T : JTrace E R I JT J tags cfg first l segs G) :
    jcXr xJ absOf Lg E R segs G = xJ (Block.cutO absOf (some T.root.toList) (Lg G)) (some T.root.toList) := by
  rw [jcRoot_trace T zeroDig]
  rfl

end Mat

/-! ## 3. Run soundness without `hXJ` -/

section RunC1

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk WideClaims JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE, `hXJ` DISCHARGED** (D102 step 7, J7 closure C1):
`jrun_knowledge_m5` with J's census matrix the matrix extracted at the root decoded from segment 0 (`jcXr`). Every
other hypothesis is `jrun_knowledge_m5`'s. -/
theorem jrun_knowledge_c1 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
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
    (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    -- J's matrix extracted at the root DECODED from segment 0 (`jcXr`): `hXJ` is gone
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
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
      (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (jcXr xJ absOf Lg E R segs G) (2 * k + 1) c
        ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (jcXr xJ absOf Lg E R segs G) (2 * (k + 1)) c)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev (jcXr xJ absOf Lg E R segs) G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev (jcXr xJ absOf Lg E R segs) G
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
        JT l segs U ev (jcXr xJ absOf Lg E R segs) G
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
      ∧ evIO U key domain hs hL π ix k (bi k) (jcXr xJ absOf Lg E R segs G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G)
          (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
          (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
          JT l segs U ev (jcXr xJ absOf Lg E R segs) G ∧ InSat G ∧ OutSat G ∧ (∀ k < ZK60.J.blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi (jcXr xJ absOf Lg E R segs) G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range ZK60.J.blocks, εio k :=

  jrun_knowledge_m5 U hU key domain hs hL hL20 hw s hhf tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first
    lim mLim expand maxTower Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs hRd JT l segs ev
    (jcXr xJ absOf Lg E R segs) fams hF hW h24 bi hjp hhl hRp hcsIO xJ absOf Lg epX
    (fun G _ T => jcXr_hXJ xJ absOf Lg E R _ JT _ tags _ first l segs G T)
    InSat OutSat εJ εIn εOut εfirst εlater εM εsc εrel εlk hJ hIn hOut hFirst hLater hM hSc hRel hLk π ix εio hIO

end RunC1

/-! ## 4. Non-vacuity: the decoded-root reader on a concrete run signature -/

section NonVac

/-- A concrete run signature: transcripts, digests and segment bytes are numbers. -/
def ncSig : ZK60.J.Sig where
  TS := ℕ
  Dig := ℕ
  decDig := inferInstance
  Bytes := ℕ
  InSeg := Unit
  OutSeg := Unit
  Frame := Unit
  Blk := Unit
  SeqClaim := Unit
  Chal := Unit
  Acc := Unit
  TowerProof := Unit
  SrcClaims := Unit
  WideClaims := Unit
  JointProof := Unit
  CS := Unit

/-- The common entry: every check passes, transcript `5`. -/
def ncE : ZK60.J.Entry ncSig where
  rulingsBuilt := true
  tierOk := true
  floorBits := 97
  minBits := 97
  blockCount := 26
  fitsNtt := true
  tablesOk := true
  legacyStack := false
  transcript := some (5 : ℕ)
  isJoint := true

/-- The run steps: segment 0 decodes only from the byte `3`, to the root `raw + binding + position`. -/
def ncR : ZK60.J.RunSteps ncSig where
  state := fun t => (t : ℕ)
  pos := fun _ => (0 : ℕ)
  load := fun _ => some ()
  passed := fun _ => false
  stageOk := fun _ _ => true
  boundary0 := true
  boundaryL := true
  decodeIn := fun (raw b p : ℕ) => if raw = 3 then some ((), raw + b + p, (0 : ℕ)) else none
  towerOk := true
  wireOk := true
  keyed := fun _ => true
  bindRoot := fun _ _ t => t
  layoutOk := fun _ => true
  decodeFrame := fun _ _ _ _ => none
  absorbStage := fun _ t => t
  decodeOut := fun _ _ _ => none
  evalClaims := fun _ => none

/-- The fixture's segment lists: `[3]` decodes (accepting), `[2]` does not (refusing). -/
def ncSegs (ok : Bool) : List ℕ := if ok then [3] else [2]

/-- **Failure fixture**: segment 0 does not decode, the reader returns the default. -/
theorem nc_refuse : jcRoot ncE ncR (ncSegs false) (0 : ℕ) = (0 : ℕ) := rfl

/-- The accepting fixture's decoder output: the root `3 + 5 + 0 = 8`. -/
theorem nc_decode : ncR.decodeIn (3 : ℕ) (ncR.state (5 : ℕ)) (ncR.pos (5 : ℕ)) = some ((), (8 : ℕ), (0 : ℕ)) := rfl

/-- The reader's spec: the entry's transcript is present and segment 0 exists (the premises `jcRoot_trace` reads off
a trace). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises ok := ncE.transcript = some (5 : ℕ) ∧ (ncSegs ok)[0]? = some (if ok then (3 : ℕ) else 2)
  honestAccepts ok := ncR.decodeIn (ncSegs ok).head! (ncR.state (5 : ℕ)) (ncR.pos (5 : ℕ)) = some ((), (8 : ℕ), (0 : ℕ))
    ∧ jcRoot ncE ncR (ncSegs ok) (0 : ℕ) = (8 : ℕ)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, ⟨rfl, rfl⟩, ⟨nc_decode, rfl⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure
