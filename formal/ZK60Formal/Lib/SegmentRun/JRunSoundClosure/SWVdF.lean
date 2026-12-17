/-
Profile J v2 (D109): **every premise of `SWVdE.vdSS3wSE2` at the FINAL INSTANCE** (`b4SSw`, `P := aProj s0 A`, an
arbitrary oracle `G`), the audit asked for by the coordinator after M1.

`vdSS3wSE2`'s premises fall in three groups:

* **discharged inside, by definition or by a proved lemma** (`SWVdE.vdSS3wE` at `b4SSw`): `hjp`, `hhl`, `hjpos`
  (`rfl`), `hcs` (`jcCsAHR`), `hrun` (`SBLs.b4SSw_run`) and `hlogA` (`SBLs.b4SSw_log`). `hlogA` equates the block
  provers' log with the RECORDING pass's log `P.bind vOCS`, never with the window prover `ApSE2`'s (which EXTENDS it,
  `SWIoE.hlog_SE2`). Here **`hlogA_fin`** and **`hrun_fin`** restate both at `P := aProj s0 A` for EVERY oracle `G`:
  no hypothesis at all, so they hold on every run, accepting or not;
* **the matrix pin `hX`**: **`vdFin`** is `vdSS3wSE2` at `P := aProj s0 A`, `X := XfS … (PreOCS kc) s0 A`,
  `xJ := xJB U (tgS cfg) …` with `hX := SWVdE.hX_fin` (every oracle, on `RunAcc`), so the bundle's remaining inputs
  are exactly the other lanes' fields `W : J7WinSE … vOCSE2` and the six window fields;
* **the static premises** `hhf`, `hs`, `hL`, `h64`, `hL2`, `hR`: **`statSatF`** shows them TOGETHER at one public run
  statement `R` (`ShieldU1Run R ∧ R.Valid`, from `shieldU1_run_exists`) and the concrete deployed configuration
  `jDeployedConfigS R`, for every `Lq ≥ 2^20` (`SWSdP.hpS_deployed`, `FarDepSJ.hhf_of_pinS`, `SWSdP.hLwS`).

No premise carries a conclusion; no log-equality premise against a prover log remains. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the header fit `64 + (88 + 2,469 + 56 + 84) = 2,761 ≤ 2^20`, failure
control `2,761 ≤ 2,760` fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWVdE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWSdP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdF

open scoped ENNReal BigOperators
open ZK60 ZK60.Sound ZK60.Circuit ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run shieldU1_run_exists)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run b4SSw_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS tgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (xJB PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdE (vdSS3wSE2 hX_fin)

section Fin

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (U : K) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (InSat OutSat : (QB Lq → Dig) → Prop) (qa : ℕ) (εS : ℝ≥0∞)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **`hlogA` AT THE FINAL INSTANCE, EVERY ORACLE**: block `k`'s prover in `b4SSw` at `P := aProj s0 A` has the log
of the recording pass `(aProj s0 A).bind vOCS` (by definition of `b4SSw`; no hypothesis). -/
theorem hlogA_fin (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (k : ℕ) (G : QB Lq → Dig) :
    ((b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
        (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k).A.runLog G).2
      = (((aProj s0 A).bind (vOCS Lq cfg sJ decOut d0 o0)).runLog G).2 :=
  b4SSw_log Lq cfg sJ decOut d0 o0 (aProj s0 A) U jcsEv xJ hR RD _ _ _ Rm _ _ msX h64 hL2 e2 k G

/-- **`hrun` AT THE FINAL INSTANCE, EVERY ORACLE**: block `k`'s prover returns block `k`'s `JOut` of the recording
pass (no hypothesis). -/
theorem hrun_fin (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (k : ℕ) (G : QB Lq → Dig) :
    (b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
        (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k).A.run G
      = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 ((aProj s0 A).run G)).run G) :=
  b4SSw_run Lq cfg sJ decOut d0 o0 (aProj s0 A) U jcsEv xJ hR RD _ _ _ Rm _ _ msX h64 hL2 e2 k G

variable (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
  (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))

include hhf in
/-- **THE BUNDLE AT THE FINAL INSTANCE WITH THE MATRIX PIN DISCHARGED**: `vdSS3wSE2` at `P := aProj s0 A`,
`X := XfS … (PreOCS kc) s0 A`, `xJ := xJB U (tgS cfg) …`, `hX := hX_fin`. What is left: the other lanes' fields
`W : J7WinSE … vOCSE2` and the six window fields. -/
noncomputable def vdFin :=
  fun W => vdSS3wSE2 Lq hL20 cfg hhf sJ decOut d0 o0 (aProj s0 A) U hs hL
    (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) InSat OutSat qa (xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)) εS hR
    RD Rm msX h64 hL2 e2 nE kO nT dT dA dP W (hX_fin Lq hL20 cfg hhf sJ decOut d0 o0 kc U s0 A hs hL)

end Fin

section Sat

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)

/-- **THE STATIC PREMISES OF `vdSS3wSE2` HOLD TOGETHER** at one public run statement (`ShieldU1Run R`, `R.Valid`)
and the concrete deployed configuration `jDeployedConfigS R`, for every `Lq ≥ 2^20`: `hhf`, `hs`, `hL`, `h64`,
`hL2`. -/
theorem statSatF : ∃ R : ClassifyRunPublicP shieldS0, ShieldU1Run R ∧ R.Valid ∧ ∀ Lq : ℕ, 2 ^ 20 ≤ Lq →
    (∀ s : ClsStmt Unit, 64 + (((jDeployedConfigS R).hw s.hdr).shape.length
        + ((jDeployedConfigS R).hw s.hdr).params.length + ((jDeployedConfigS R).hw s.hdr).chunk.length + 84) ≤ Lq)
      ∧ decodeLink (startMsg (jDeployedConfigS R).domain) = none
      ∧ (startMsg (jDeployedConfigS R).domain).length ≤ Lq
      ∧ 64 ≤ Lq ∧ 32 + 8 * laterV2.w2.lanes ≤ Lq := by
  obtain ⟨R, hR, hV⟩ := shieldU1_run_exists
  refine ⟨R, hR, hV, fun Lq hL20 => ?_⟩
  obtain ⟨hp, hs, hL⟩ := SWSdP.hpS_deployed R Lq hL20
  refine ⟨fun s => hhf_of_pinS _ hp hL20 s, hs, hL, ?_, (SWSdP.hLwS (Lq := Lq) hL20).1⟩
  have : (64 : ℕ) ≤ 2 ^ 20 := by norm_num
  omega

end Sat

/-! ## Non-vacuity -/

/-- Premise: the deployed header fit `64 + (88 + 2,469 + 56 + 84) ≤ 2^20`. Failure control: `2,761 ≤ 2,760` fails. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := 64 + (88 + 2469 + 56 + 84) ≤ n
  honestAccepts _ := ¬ (64 + (88 + 2469 + 56 + 84) ≤ 2760)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), by dsimp only [nonVacuitySpec]; norm_num, by dsimp only [nonVacuitySpec]; norm_num⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWVdF
