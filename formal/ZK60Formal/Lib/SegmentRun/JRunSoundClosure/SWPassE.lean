/-
Profile J v2 (D109), the S bundle's window system, FINDING J7c-7 option (a) (the coordinator's ruling): **S's recording
pass EXTENDED BY OUT-C's operations** (`vOCSE`), so the run chain covers OUT-C.

S's recording pass `SBHBr.vOCS` stops after OUT-C's decode (`VSing.outOC` runs the position tag and the decoder only),
and its operation state (`out.1.2.2`) is the run's operations through the last block. OUT-C's covers need the window's
operations to continue through OUT-C (`SWOutSdS.hcOutSd_S`'s and `OpnOutBS.jcsOpenBndOutS`'s `hopsO`), and the run
chain's queries must be in the log (the bundle's `hrep`). The extension:

* **`outcOpsS cfg v od`**: OUT-C's operations, the OUT-C part's steps `stpsOps (rtPartStps (jIncPart (pOS cfg))
  (rtOutcData (voS cfg v) seg))` on the decoded segment `seg` at S's verifier `voS cfg v` (the operations the honest
  verifier runs for OUT-C; at a trace's statement `(cfg.pubAt s).output = voS cfg s.verdict`, `OutShS.pubAt_outputS`),
  none when OUT-C did not decode; **`opsE`**: the pass's operations followed by them; **`outE`**: the output with that
  operation list, every other field unchanged;
* **`vOCSE nE`**: `vOCS`, then a fresh keyed transcript (`Replay.jcNewOC`) and the first `nE` of `opsE` on it
  (`Replay.jcOpsN`), returning `outE`. The verdict `v` is the statement's (`b.1.verdict`, the byte the header absorbs
  at position `6`, `RunAbsHdr.clsHdrOps`); the pass's input carries the statement;
* THE PREFIX LEMMAS (every gated `vOCS` fact stays valid): **`vOCSE_run`** (the output is `outE` of `vOCS`'s),
  **`vOCSE_log`** (the log is `vOCS`'s followed by the replay's), **`vOCSE_logPfx`**, **`outE_js`**, **`outE_out`**,
  **`outE_blk`**, **`outE_rec`** (the recorded `JOut`s, the OUT-C decode, the per-block operations and the tower
  records are `vOCS`'s), **`opsE_pfx`** (the operations extend `vOCS`'s), **`vOCSE_bounded`** (`bV + (1 + nE)`);
  the same at the run prover: **`ApSE`**, **`apSE_run`**, **`apSE_log`**, **`apSE_logPfx`**; **`vOCSE_tr`**: when
  `|opsE| ≤ nE`, the replay's transcript is `runOps` of `opsE` from the fresh keyed transcript;
* the readers: **`ropsS`** (`out.1.2.2`; OUT-C's `opsO ∘ fO` and the run chain's operations), **`ropsS_outE`**.

No premise carries a conclusion (`nE` is the replay cap, a public count; `hB` is `vOCS`'s own bound). No probability
bound; the constant does not move (`bV` enters only the bundle's `hV : bV + nV + 1 ≤ 2^63`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's deployed configuration an output without an OUT-C decode keeps
its operations (`ropsS_outE` at `none`); failure control: a one-operation list is not a prefix of the empty list (the
prefix lemma is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHBr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutShS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Exec.Link (stpsOps)
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcNewOC_bounded jcOpsN jcOpsN_run
  jcOpsN_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)

/-! ## 1. The extension -/

section Def

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **OUT-C's operations at S**: the OUT-C part's steps on the decoded segment at S's verifier `voS cfg v`; none when
OUT-C did not decode. -/
noncomputable def outcOpsS (v : ℕ) : Option (StageSeg × OutWire.DecodedOutAttachment × Dig) → List Op
  | some y => stpsOps (rtPartStps (jIncPart (pOS cfg)) (rtOutcData (voS cfg v) y.1))
  | none => []

/-- **The run chain's operations** of an output: its operation state. -/
def ropsS (out : OutS) : List Op := out.1.2.2

/-- **The extended operations**: the pass's operations, then OUT-C's. -/
noncomputable def opsE (v : ℕ) (out : OutS) : List Op := out.1.2.2 ++ outcOpsS cfg v out.1.1.2

/-- **The extended output**: the operation state replaced by `opsE`, every other field unchanged. -/
noncomputable def outE (v : ℕ) (out : OutS) : OutS := ((out.1.1, out.1.2.1, opsE cfg v out), out.2)

theorem ropsS_outE (v : ℕ) (out : OutS) : ropsS (outE cfg v out) = out.1.2.2 ++ outcOpsS cfg v out.1.1.2 := rfl

theorem outE_js (v : ℕ) (out : OutS) : (outE cfg v out).1.1.1 = out.1.1.1 := rfl

theorem outE_out (v : ℕ) (out : OutS) : (outE cfg v out).1.1.2 = out.1.1.2 := rfl

theorem outE_blk (v : ℕ) (out : OutS) : (outE cfg v out).1.2.1 = out.1.2.1 := rfl

theorem outE_rec (v : ℕ) (out : OutS) : (outE cfg v out).2 = out.2 := rfl

theorem opsE_pfx (v : ℕ) (out : OutS) : out.1.2.2 <+: ropsS (outE cfg v out) := List.prefix_append _ _

theorem outcOpsS_none (v : ℕ) : outcOpsS cfg v none = [] := rfl

variable (Lq : ℕ) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- The replay of the extended operations from a fresh keyed transcript (its first `nE`). -/
noncomputable def repE (nE : ℕ) (v : ℕ) (out : OutS) : OC (QB Lq) Dig Tr :=
  (jcNewOC cfg.domain cfg.key).bind fun t => jcOpsN nE t (opsE cfg v out)

/-- **S'S EXTENDED RECORDING PASS**: `vOCS`, then the replay of `opsE` at the statement's verdict, returning `outE`. -/
noncomputable def vOCSE (nE : ℕ) (b : ClsStmt Hdr × JFrames) : OC (QB Lq) Dig OutS :=
  (vOCS Lq cfg sJ decOut d0 o0 b).bind fun out =>
    (repE cfg Lq nE b.1.verdict out).bind fun _ => .ret (outE cfg b.1.verdict out)

variable (nE : ℕ)

/-- **The extended pass's output is `outE` of `vOCS`'s.** -/
theorem vOCSE_run (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    (vOCSE cfg Lq sJ decOut d0 o0 nE b).run G = outE cfg b.1.verdict ((vOCS Lq cfg sJ decOut d0 o0 b).run G) := by
  unfold vOCSE
  rw [OC.run_bind, OC.run_bind]
  rfl

/-- **The extended pass's log is `vOCS`'s followed by the replay's.** -/
theorem vOCSE_log (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ((vOCSE cfg Lq sJ decOut d0 o0 nE b).runLog G).2 = ((vOCS Lq cfg sJ decOut d0 o0 b).runLog G).2
      ++ ((repE cfg Lq nE b.1.verdict ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).runLog G).2 := by
  unfold vOCSE
  rw [OC.runLog_bind, OC.runLog_bind]
  simp [OC.runLog]

theorem vOCSE_logPfx (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ((vOCS Lq cfg sJ decOut d0 o0 b).runLog G).2 <+: ((vOCSE cfg Lq sJ decOut d0 o0 nE b).runLog G).2 := by
  rw [vOCSE_log]
  exact List.prefix_append _ _

/-- **The replay's transcript** is `runOps` of the extended operations when they number at most `nE`. -/
theorem vOCSE_tr (v : ℕ) (out : OutS) (G : QB Lq → Dig) (h : (opsE cfg v out).length ≤ nE) :
    (repE cfg Lq nE v out).run G = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (opsE cfg v out) := by
  unfold repE
  rw [OC.run_bind, jcNewOC_run]
  exact jcOpsN_run G nE _ _ h

/-- **The extended pass is bounded** by `vOCS`'s bound, one fresh-transcript query and the cap `nE`. -/
theorem vOCSE_bounded (bV : ℕ) (hB : ∀ b, (vOCS Lq cfg sJ decOut d0 o0 b).Bounded bV) (b : ClsStmt Hdr × JFrames) :
    (vOCSE cfg Lq sJ decOut d0 o0 nE b).Bounded (bV + ((1 + nE) + 0)) :=
  OC.Bounded.bind (hB b) fun _ => OC.Bounded.bind
    (OC.Bounded.bind (jcNewOC_bounded cfg.domain cfg.key) fun t => jcOpsN_bounded nE t _) fun _ => trivial

end Def

/-! ## 2. At the run prover -/

section Run

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **The extended run prover** (`SWInCS.ApSS` at `vOCSE`). -/
noncomputable abbrev ApSE : OC (QB Lq) Dig OutS :=
  runP (aProj s0 A) (vOCSE cfg Lq sJ decOut d0 o0 nE)

theorem apSE_run (G : QB Lq → Dig) :
    (ApSE Lq cfg sJ decOut d0 o0 nE s0 A).run G
      = outE cfg (sOfA Lq s0 A G).verdict ((runP (aProj s0 A) (vOCS Lq cfg sJ decOut d0 o0)).run G) := by
  show ((aProj s0 A).bind _).run G = outE cfg (sOfA Lq s0 A G).verdict (((aProj s0 A).bind _).run G)
  rw [OC.run_bind, OC.run_bind, vOCSE_run]
  rfl

theorem apSE_log (G : QB Lq → Dig) :
    ((ApSE Lq cfg sJ decOut d0 o0 nE s0 A).runLog G).2
      = ((runP (aProj s0 A) (vOCS Lq cfg sJ decOut d0 o0)).runLog G).2
        ++ ((repE cfg Lq nE (sOfA Lq s0 A G).verdict
          ((runP (aProj s0 A) (vOCS Lq cfg sJ decOut d0 o0)).run G)).runLog G).2 := by
  show (((aProj s0 A).bind _).runLog G).2 = (((aProj s0 A).bind _).runLog G).2 ++ _
  rw [OC.runLog_bind, OC.runLog_bind, vOCSE_log, OC.run_bind, List.append_assoc]
  rfl

theorem apSE_logPfx (G : QB Lq → Dig) :
    ((runP (aProj s0 A) (vOCS Lq cfg sJ decOut d0 o0)).runLog G).2
      <+: ((ApSE Lq cfg sJ decOut d0 o0 nE s0 A).runLog G).2 := by
  rw [apSE_log]
  exact List.prefix_append _ _

end Run

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)

/-- Premises (failure control): a one-operation list is not a prefix of the empty list (`opsE_pfx` is load-bearing).
Honest: at S's deployed configuration (`SWTr.fxCfgS`) an output without an OUT-C decode keeps its operations under the
extension. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises l := ¬ (Op.absorb [] [] :: l <+: ([] : List Op))
  honestAccepts l := ropsS (outE fxCfgS 0 (((([], none), [], l)), [])) = l

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([] : List Op), fun h => Nat.not_succ_le_zero 0 (List.IsPrefix.length_le h), rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE
