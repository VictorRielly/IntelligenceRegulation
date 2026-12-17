/-
Profile J v2 (D109), the J7 bundle at S, item 1 (session 4): **the run–block bridge with a statement-indexed run
schedule**.

S's families are read at the prover's statement (`FinASJ.aF f P G = f (P.run G).1 G`), and S's run header
`clsHdrOf hw s` reads `s.inRoot` and `s.verdict`, so no single `JRt` (whose `hdr` is fixed) covers S's entry family.
Every step of the bridge is pointwise in the oracle `G`, so a schedule per statement suffices:

* **`jBr_of_replaysGS`**: `SBBr.JcBrHG` at the families `fun G => Es (σ G) G` (and the same for the run record and
  the stage record), from a run schedule `Rt s` per statement `s` and, at every oracle `G`, the replays
  (`SBTrace.ReplaysG`) at `Rt (σ G)`; header length `(Rt (σ G)).hdrLen (jBlkLen …) k` (`hhl`, one equation per
  oracle). At a constant `σ` it is `SBGateS.jBr_of_replaysG`'s statement.

No premise carries a conclusion: `Rt` is a run schedule (equations of the record), `hM`, `hgeom`, `hdefA`, `hdefH`,
`hdecS` facts of J's parameters and record, `hfitB` a fit of the run's operations, `hhl` the instances' header lengths,
`hRp` the replays (from the recording pass, `SBRep.replaysG_of_pass`), stated on the traces at the statement's own
families `Es (σ G)` (the same type at `G`; a caller at concrete families then never compares two families). No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBGateS`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBGateS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBBrS

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace
open ZK60.Circuit (GF)

section BrS

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`JcBrHG` from the replays at a statement-indexed run schedule**: the families are read at the statement `σ G`;
the run schedule `Rt s` is per statement; at every oracle `G` the block provers replay the run at `Rt (σ G)` and have
its header length. (`jhdrOK_of_replaysG` at `Rt (σ G)`, then `SBBr.jBr_of_hdrG`.) -/
theorem jBr_of_replaysGS {St : Type} (σ : (QB L → Dig) → St) (LC : (HIn → Dig) → LaterCh) (key : Option Dig)
    (domain : List UInt8)
    (Es : St → (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (Rs : St → (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (Is : St → (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (hjp : ∀ k, (bi k).jp = J k)
    (Rt : ∀ s, JRt key domain L (Es s) (Rs s) (Is s)) (mS : ℕ → ℕ) (cntA cntH : ℕ → ℕ → ℕ) (hM : MaskOps J mS)
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hdecS : ∀ (s : St) (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (Rs s G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (hL104 : 104 ≤ L)
    (hfitB : ∀ G (T : JTraceG (fun G => Es (σ G) G) (fun G => Rs (σ G) G) (fun G => Is (σ G) G) JT J LC tags cfg fH l
        segs G) j (hj : j < ZK60.J.blocks),
      ∀ op ∈ jBlkOpsG (liftH G) J (LC (liftH G)) tags cfg (fH (liftH G)) mS (T.blk j hj), op.len ≤ L)
    (hhl : ∀ (G : QB L → Dig) k, (bi k).hdrLen = (Rt (σ G)).hdrLen (jBlkLen J mS cntA cntH) k)
    (hRp : ∀ G (T : JTraceG (Es (σ G)) (Rs (σ G)) (Is (σ G)) JT J LC tags cfg fH l segs G) k (hk : k < ZK60.J.blocks),
      ReplaysG (E := Es (σ G)) (R := Rs (σ G)) (I := Is (σ G)) (Rt (σ G)) mS (bi k).A G T k hk) :
    SBBr.JcBrHG LC key domain (fun G => Es (σ G) G) (fun G => Rs (σ G) G) (fun G => jBlockSteps (liftH G) J)
      (fun G => Is (σ G) G) (fun G => SBVer.jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs bi
      fH :=
  SBBr.jBr_of_hdrG LC key domain (fun G => Es (σ G) G) (fun G => Rs (σ G) G) (fun G => Is (σ G) G) JT J tags cfg fH
    hJt l segs bi hjp (fun G T k hk => by
      rw [hhl G k]
      exact jhdrOK_of_replaysG (E := Es (σ G)) (R := Rs (σ G)) (I := Is (σ G)) (JT := JT) (LC := LC) (tags := tags)
        (cfg := cfg) (fH := fH) (l := l) (segs := segs) (Rt (σ G)) mS cntA cntH hM hgeom hdefA hdefH (hdecS (σ G))
        hL104 G T (hfitB G T) (bi k).A k hk (hRp G T k hk))

end BrS

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `SBGateS`'s (the replay-shaped output meets the gate at `lo = hi = 2` and fails it
at `lo = 3`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBGateS.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBGateS.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBBrS
