/-
D108, the S bundle's window system (the J7 instance lane), ruling on FINDING J7-s56, option (a), part 1: **THE PREFIX
FACT** that replaces the equality `hbiA` of the first-rung chain: the block prover's log is a PREFIX of the window
run's log.

At the final pass the window run is `runP Pr (vOCSE2 ..)`, which runs `vOCS`, then the replays `repE` and `repL`;
S's block prover `b4SSw .. k` runs `Pr`, then `vOCS`, then a pure output map. So the two computations are NOT equal
(the run has query nodes the block prover lacks), but the block prover's log is a prefix of the run's log on every
oracle.

* **`runF_log_pre`**: the forest run `runF C Stp Ar chs` logs `Ar`'s log first.
* **`runF_pfx`**: so a prefix of `Ar`'s log is a prefix of the forest run's log.
* **`b4SSw_pfx`** (the prefix fact at S, on every oracle, for every prover `Pr`, so for every adversary at
  `Pr := aProj s0 A`): `((runP Pr (vOCSE2 ..)).runLog G).2 = ((b4SSw .. k).A.runLog G).2 ++ R` for some `R`
  (`SBLs.b4SSw_log`, `RDSe2.vOCSE2_log`, `SWPassE.vOCSE_log`, `OC.runLog_bind`).

No premise. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a concrete pair of logs where the prefix holds; failure controls: the
two logs are not equal (the equality form is false where the prefix form holds), and a non-prefix pair.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLs
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDSe2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatPfx

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP Shp ptsK)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)

/-! ## 1. Generic: the forest run logs the run prover first -/

section Gen

variable {Q D ι It α β : Type}

/-- **The forest run's log starts with the run prover's log.** -/
theorem runF_log_pre (C : ChainEncF ι It Q D) (Stp : Steps It) (Ar : OC Q D α) (chs : α → List (ι × List It))
    (G : Q → D) : ∃ R, ((runF C Stp Ar chs).runLog G).2 = (Ar.runLog G).2 ++ R := by
  unfold runF
  rw [OC.runLog_bind]
  exact ⟨_, rfl⟩

/-- **A prefix of the run prover's log is a prefix of the forest run's log.** -/
theorem runF_pfx (C : ChainEncF ι It Q D) (Stp : Steps It) (Ar : OC Q D α) (chs : α → List (ι × List It))
    (P : OC Q D β) (G : Q → D) (h : ∃ R, (Ar.runLog G).2 = (P.runLog G).2 ++ R) :
    ∃ R, ((runF C Stp Ar chs).runLog G).2 = (P.runLog G).2 ++ R := by
  obtain ⟨R1, h1⟩ := h
  obtain ⟨R0, h0⟩ := runF_log_pre C Stp Ar chs G
  exact ⟨R1 ++ R0, by rw [h0, h1, List.append_assoc]⟩

end Gen

/-! ## 2. The prefix fact at S -/

section AtS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (vOCSE vOCSE_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2 (vOCSE2 vOCSE2_log)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (Pr : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)

/-- **THE PREFIX FACT AT S** (module header): on every oracle, block `k`'s prover's log (S's block instance
`b4SSw .. k` at the prover `Pr`) is a prefix of the final pass's run log `runP Pr (vOCSE2 ..)`. -/
theorem b4SSw_pfx (k : ℕ) (G : QB Lq → Dig) :
    ∃ R0, ((runP Pr (vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP)).runLog G).2
      = ((b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.runLog G).2
        ++ R0 := by
  rw [b4SSw_log]
  unfold runP
  rw [OC.runLog_bind, OC.runLog_bind, vOCSE2_log, vOCSE_log]
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

/-- **The prefix fact at S on the forest run** (`runF_pfx` at `b4SSw_pfx`). -/
theorem b4SSw_pfxF {ιf It : Type} (C : ChainEncF ιf It (QB Lq) Dig) (Stp : Steps It)
    (chs : OutS → List (ιf × List It)) (k : ℕ) (G : QB Lq → Dig) :
    ∃ R0, ((runF C Stp (runP Pr (vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP)) chs).runLog G).2
      = ((b4SSw Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.runLog G).2
        ++ R0 :=
  runF_pfx C Stp _ chs _ G
    (b4SSw_pfx Lq cfg sJ decOut d0 o0 Pr U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 nE kO nT dT dA dP k G)

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The block prover's log `[1]` and the run's log `[1, 2]` (the run adds a replay query). -/
def fxPfx : List ℕ × List ℕ := ([1], [1, 2])

/-- **Failure control (the equality form)**: the two logs of the fixture are not equal. -/
theorem fxPfx_ne : fxPfx.1 ≠ fxPfx.2 := by decide

/-- **Failure control (a non-prefix pair)**: `[2]` is not a prefix of `[1, 2]`. -/
theorem fxPfx_bad : ¬ ∃ R : List ℕ, fxPfx.2 = [2] ++ R := by
  rintro ⟨R, h⟩
  simp [fxPfx] at h

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ × List ℕ
  premises x := x.1 ≠ x.2
  honestAccepts x := ∃ R, x.2 = x.1 ++ R

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxPfx, fxPfx_ne, ⟨[2], rfl⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatPfx
