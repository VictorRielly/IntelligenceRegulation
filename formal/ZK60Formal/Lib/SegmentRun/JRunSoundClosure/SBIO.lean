/-
Profile J v2 (D109), the J7 bundle at S, item 3 (session 4): **`hcsIO` at the generic tower with a statement-indexed
run schedule** (twin of `CBIO.cbHcsIOW` / `FinJ4.jcCsIO4_run`).

* `opAbs_preOpsG`: the run's operations before block `k` (`SBTrace.preOpsG`, any later chain) show J's root at
  `|hdr| + 1` (twin of `FourCut.Pfx.opAbs_preOps`);
* **`cbHcsIOWGS`**: `FinJ4.JcCsIO4` at the families `fun G => Es (σ G) G` and the block tower `jBlockTowerG` at the
  later chains `LC`, with the matrix `CBIO.jcXW xJ … W …` read from the window prover's log, for block instances whose
  provers have `W`'s log (`hlogA`) and replay the run before their block at `Rt (σ G)` (`hopsA`), fourth-cut position
  `|hdr| + 1` (`hjpos`) and claim semantics `withIO4 … (xc4J xJ)` (`hcs`);
* **`hopsA_of_replays`**: `hopsA` from the replays (`SBTrace.ReplaysG`, the bridge's premise): the tail is block `k`'s
  two stage absorbs;
* **`jcCsIO4_ofAcc`**: `JcCsIO4` at any matrix `X` that agrees with the read matrix on every accepted run.

No premise carries a conclusion (`hlogA`, `hopsA`, `hjpos`, `hcs` are value equations of the block instances; the
replays come from the recording pass). No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CBIO`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBTrace
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBIO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBIO

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW jcLgW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (JcCsIO4 JcCsIODAt jb4At)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Circuit (GF)

/-! ## 1. J's root in the run's operations at the generic tower -/

section Root

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
  {key : Option Dig} {domain : List UInt8}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {J : ℕ → JParams SrcC FP} {LC : (HIn → Dig) → LaterCh} {tags : Role → MTag} {cfg : BlockCfg}
  {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ} {segs : (QB L → Dig) → List Bytes}

/-- **The run's operations before block `k` show J's root at `|hdr| + 1`** (any later chain; twin of
`FourCut.Pfx.opAbs_preOps`). -/
theorem opAbs_preOpsG (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (ext : List Op) :
    opAbs (preOpsG Rt mS T k ++ ext) (Rt.hdr.length + 1) = some T.root.toList := by
  unfold opAbs preOpsG
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  simp [jBindOps]

/-- **`hopsA` from the replays**: a block prover that replays the run at block `k` shows the run's operations before
block `k` followed by block `k`'s two stage absorbs. -/
theorem hopsA_of_replays (Rt : JRt key domain L E R I) (mS : ℕ → ℕ) (A : OC (QB L) Dig JOut) {G : QB L → Dig}
    (T : JTraceG E R I JT J LC tags cfg fH l segs G) (k : ℕ) (hk : k < ZK60.J.blocks)
    (h : ReplaysG Rt mS A G T k hk) : ∃ rest : List Op, (A.run G).1.1 = preOpsG Rt mS T k ++ rest :=
  ⟨jStageOps k (Rt.bdig G k), by rw [h]⟩

end Root

/-! ## 2. `hcsIO` at the generic tower, statement-indexed -/

section IO

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`hcsIO` AT THE GENERIC TOWER, STATEMENT-INDEXED** (twin of `CBIO.cbHcsIOW`): on every accepted run at the later
chains `LC`, each block's IO claims are `ioSem` of J's matrix read from the window prover's log (`jcXW`). The run
schedule is per statement (`Rt s`), read at `σ G`. -/
theorem cbHcsIOWGS {SrcC' FP' InSeg OutSeg Blk WideClaims JointProof : Type} {St : Type} (σ : (QB L → Dig) → St)
    (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8)
    (Es : St → (QB L → Dig) → Entry (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (Rs : St → (QB L → Dig) → RunSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (Is : St → (QB L → Dig) → StageSteps (jSig SrcC' (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC' × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC' FP') (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC' → FirstBlock FP')
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (Rt : ∀ s, JRt key domain L (Es s) (Rs s) (Is s)) (mS : ℕ → ℕ) {α : Type} (W : OC (QB L) Dig α)
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (hlogA : ∀ k G, ((bi k).A.runLog G).2 = (W.runLog G).2)
    (hopsA : ∀ G (T : JTraceG (Es (σ G)) (Rs (σ G)) (Is (σ G)) JT J LC tags cfg fH l segs G), ∀ k < ZK60.J.blocks,
      ∃ rest : List Op, ((bi k).A.run G).1.1
        = preOpsG (E := Es (σ G)) (R := Rs (σ G)) (I := Is (σ G)) (Rt (σ G)) mS T k ++ rest)
    (hjpos : ∀ G k, (bi k).jpos = (Rt (σ G)).hdr.length + 1)
    (csAH4 : ℕ → Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k, (bi k).csX4 = withIO4 U ev k (csAH4 k) (xc4J xJ)) :
    JcCsIO4 U key domain hs hL (fun G => Es (σ G) G) (fun G => Rs (σ G) G) (fun G => jBlockSteps (liftH G) J)
      (fun G => Is (σ G) G) (fun G => SBVer.jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs ev
      (jcXW xJ (absOfC (chainEncB key domain hs L hL)) W (fun G => Es (σ G) G) (fun G => Rs (σ G) G) segs) bi := by
  intro G hacc k hk c
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hops⟩ := hopsA G T k hk
  refine withIO4_hcsIO U ev k (csAH4 k) (xc4J xJ) key domain hs hL (bi k) (hcs k) G _ _ _ ?_ c
  show xJ _ _ = _
  rw [hjpos G k]
  have hjr : jr4 ((Rt (σ G)).hdr.length + 1) (bi k).A G = some T.root.toList := by
    unfold jr4
    rw [hops]
    exact opAbs_preOpsG (E := Es (σ G)) (R := Rs (σ G)) (I := Is (σ G)) (Rt (σ G)) mS T k rest
  have hroot : T.root = jcRoot (Es (σ G) G) (Rs (σ G) G) (segs G) zeroDig := jcRoot_trace T zeroDig
  unfold cut4
  rw [hjr, hlogA k G, hroot]
  rfl

/-- **`JcCsIO4` at any matrix that agrees with the read matrix on every accepted run** (the IO claims are read only
on accepted runs). -/
theorem jcCsIO4_ofAcc {Sg : Sig} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X X' : (QB L → Dig) → ℕ → K)
    (bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (h : JcCsIO4 U key domain hs hL E R B I BT JT l segs ev X bi)
    (hX : ∀ G, RunAcc E R B I BT JT l segs G → X' G = X G) :
    JcCsIO4 U key domain hs hL E R B I BT JT l segs ev X' bi := by
  intro G hacc k hk c
  rw [hX G hacc]
  exact h G hacc k hk c

end IO

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `CBIO`'s (the projected prover's log and result at a one-query fixture; the root
position's read and its failure side). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CBIO.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CBIO.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBIO
