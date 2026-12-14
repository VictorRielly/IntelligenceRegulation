/-
Profile J v2 (D109; D108), the J7 bundle at S (`TwinJTTS`), item 1: **the block instances at S by construction**
(`FourCut.BiJ4.jcBi4R`), with the run's public data, so `hPb` holds by `rfl`.

* **`jPkR_cov`**, **`jPkR_logCols`**: at any leaf rule, J's per-block parameters `jPkR lr …` are a covered W16R2
  parameter set (`covParamsW16R`) with `logCols = 14` (the leaf rule changes only the opening-check fields);
* **`jpS cfg s`** (block `k`'s parameters at S: the public instance's own `(cfg.pubAt s).blocksAt k`) and
  **`jpS_hlc`** (`logCols = 14`, the `hlc` argument of `jcBi4R`);
* **`b4FS`**: block `k`'s four-cut instance fixed before the prover, `jcBi4R` at `jp k` with the run's public data
  `AsmJ.jcPbJ hR k`, the layer's tables `shdP_w16Pub (jcLyJ k) (jcPbJ hR k)`, the layer's `cnA`/`cnM`, the claim
  semantics `withIO4 … (jcCsAHR U RD) (xc4J xJ)` and `W2Good := fun _ => True` (as at J v1, `AsmJ.jrun_knowledge_J`'s
  `hbi`); its prover is a placeholder, overwritten per prover;
* **`b4S`**: the bundle's instances, `JrelLogBJ.b4Prv` of `b4FS` at the run prover `Adv.bind V` and block `k`'s
  output map `fOut k` (the ruled per-prover split);
* **`b4S_hPb`** (`(jb4Base (b4S …) k).Pb = jcPbJ hR k`, `rfl`), `b4S_hjp`, `b4S_hdrLen`, `b4S_jpos`, `b4S_hcs`,
  `b4S_Bp` (all `rfl`), `b4S_run`, `b4S_log` (`JrelLogBJ.b4Prv_run`, `b4Prv_log`);
* `fOutT o0 k`: block `k`'s `JOut` of the recording pass's output (`VSing.projOut` of its first component).

The remaining arguments of `b4FS` (the tower's code data `RD`, the endpoint family `rE QE XE4`, the mask rows `Rm`,
the mask table `msX`, `ev`, `xJ`, the header lengths and positions) are instance data chosen by their owners, as at
J v1. No premise; no probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture `k = 3` the parameters at `lrV2` have `logCols = 14` and
equal the covered set of some layer; failure control: `logCols ≠ 13`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TwinJTTS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.JrelLogBJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.BiJ4
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (withIO4 xc4J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcCsAHR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.BiJ4 (jcBi4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.JrelLogBJ (b4Prv b4Prv_run b4Prv_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 jPkR shdU1_Pk0R covParamsW16R)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP)
open ZK60.Exec.Block.Join.W16U1
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0 shieldCal zeroPub)
open ZK60.RunShape.ShieldU1 (shieldExportU1 ShieldU1Run)
open ZK60.ProtocolClassify (shdP_w16Pub ClsStmt)
open ZK60.Block (BlockPublic)
open ZK60.Circuit (GF gP)

/-! ## 1. The per-block parameters at a leaf rule -/

section Pk

variable (lr : LeafRule) (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit) (Rp : ClassifyRunPublicP shieldS0)

/-- **J's per-block parameters at a leaf rule are a covered W16R2 set** at some layer and public data. -/
theorem jPkR_cov (k : ℕ) : ∃ (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)),
    jPkR lr tag ioIn ioOut co Rp k = jNoLeg (covParamsW16R lr tag ioIn ioOut co Ly Pb) := by
  classical
  unfold jPkR shdU1_Pk0R
  cases h1 : shieldExportU1[min k 25]? with
  | none => exact ⟨_, _, rfl⟩
  | some Ly =>
    cases h2 : Rp.blks[min k 25]? with
    | none => exact ⟨_, _, rfl⟩
    | some b =>
      by_cases hcal : b.cal = shieldCal Ly
      · exact ⟨Ly, cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) hcal) b.pub, by simp [hcal]⟩
      · exact ⟨Ly, zeroPub (shieldShape Ly), by simp [hcal]⟩

/-- **The row log at a leaf rule**: `logCols = 14` at every block. -/
theorem jPkR_logCols (k : ℕ) : (jPkR lr tag ioIn ioOut co Rp k).logCols = 14 := by
  obtain ⟨Ly, Pb, e⟩ := jPkR_cov lr tag ioIn ioOut co Rp k
  rw [e]
  rfl

end Pk

/-! ## 2. The per-block parameters at S -/

section JpS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- **Block `k`'s parameters at S**: the public instance's own (`(cfg.pubAt s).blocksAt k`, the rule-`lrV2` block
verifier at `jPkR lrV2 …`). -/
noncomputable def jpS (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) : ℕ → JParams BlockSrc FirstRungP :=
  (cfg.pubAt s).blocksAt

/-- **`hlc` at S**: block `k`'s row log is `14`. -/
theorem jpS_hlc (cfg : JDeployedConfigS Hdr PB Θ R) (s : ClsStmt Hdr) (k : ℕ) :
    (jpS cfg s k).P.logCols = 14 :=
  jPkR_logCols lrV2 _ _ _ _ _ k

end JpS

/-! ## 3. The instances -/

section Inst

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
variable {Rp : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run Rp) (U : K)
  (jp : ℕ → JParams BlockSrc FirstRungP) (hlc : ∀ k, (jp k).P.logCols = 14) (hdrLen jpos : ℕ → ℕ) (o0 : JOut)
  (RD : JcRD L kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jp k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 L → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (msX : ℕ → Cuts3 L → RootsO → List (ℕ × List Fp2) → K)

/-- **Block `k`'s four-cut instance before the prover**: `jcBi4R` at `jp k`, the run's public data `jcPbJ hR k`, the
layer's tables and cell counts, `Xc4 := xc4J xJ`, `W2Good := fun _ => True`; the prover `ret o0` is a placeholder
(`b4S` overwrites it). -/
noncomputable def b4FS : (k : ℕ) → BlkInst4 K L BlockSrc FirstRungP (shieldShape (jcLyJ k)) (jcLayJ k) :=
  fun k => jcBi4R U (jp k) (hlc k) (hdrLen k) (jpos k) (OC.ret o0) RD (rE k) (QE k) (XE4 k) (Rm k)
    (jcLyJ k).cnA (jcLyJ k).cnM ioIn ioOut ev k (xc4J xJ) (msX k) (jcPbJ hR k)
    (shdP_w16Pub (jcLyJ k) (jcPbJ hR k)) (fun _ => True)

variable {σ β : Type} (V : σ → OC (QB L) Dig β) (fOut : ℕ → β → JOut) (Adv : OC (QB L) Dig σ)

/-- **The bundle's block instances at S**: `b4FS` with block `k`'s prover the run prover `Adv.bind V` followed by
block `k`'s output map `fOut k`. -/
noncomputable def b4S : (k : ℕ) → BlkInst4 K L BlockSrc FirstRungP (shieldShape (jcLyJ k)) (jcLayJ k) :=
  b4Prv (b4FS hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX) V fOut Adv

/-- **`hPb` at S**: block `k`'s public data is the run's (`rfl`). -/
theorem b4S_hPb (k : ℕ) :
    (jb4Base (b4S hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX V fOut Adv) k).Pb = jcPbJ hR k :=
  rfl

/-- Block `k`'s layout tables are the layer's (`rfl`). -/
theorem b4S_Bp (k : ℕ) :
    (b4S hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX V fOut Adv k).Bp
      = shdP_w16Pub (jcLyJ k) (jcPbJ hR k) :=
  rfl

/-- Block `k`'s parameters are `jp k` (`rfl`; the bridge's `hjp`). -/
theorem b4S_hjp (k : ℕ) :
    (jb4Base (b4S hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX V fOut Adv) k).jp = jp k :=
  rfl

/-- Block `k`'s header length (`rfl`; the bridge's `hhl`). -/
theorem b4S_hdrLen (k : ℕ) :
    (jb4Base (b4S hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX V fOut Adv) k).hdrLen = hdrLen k :=
  rfl

/-- Block `k`'s fourth-cut position (`rfl`; `cbHcsIOW`'s `hjpos`). -/
theorem b4S_jpos (k : ℕ) :
    (b4S hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX V fOut Adv k).jpos = jpos k :=
  rfl

/-- Block `k`'s claim semantics (`rfl`; `cbHcsIOW`'s `hcs`). -/
theorem b4S_hcs (k : ℕ) :
    (b4S hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX V fOut Adv k).csX4
      = withIO4 U ev k (jcCsAHR U RD) (xc4J xJ) :=
  rfl

/-- Block `k`'s prover's output is block `k`'s output map of the run prover's. -/
theorem b4S_run (G : QB L → Dig) (k : ℕ) :
    (b4S hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX V fOut Adv k).A.run G
      = fOut k ((Adv.bind V).run G) :=
  b4Prv_run _ V fOut Adv G k

/-- Block `k`'s prover's log is the run prover's. -/
theorem b4S_log (G : QB L → Dig) (k : ℕ) :
    ((b4S hR U jp hlc hdrLen jpos o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX V fOut Adv k).A.runLog G).2
      = ((Adv.bind V).runLog G).2 :=
  b4Prv_log _ V fOut Adv G k

end Inst

/-! ## 4. Block `k`'s output map of the recording pass -/

/-- **Block `k`'s `JOut` in the recording pass's output** (`VSing.projOut` of its first component). -/
def fOutT {Oo : Type} (o0 : JOut) (k : ℕ) (r : ((List JOut × Oo) × List (List Op) × List Op) × List (List Op)) :
    JOut :=
  r.1.1.1.getD k o0

/-! ## 5. Non-vacuity -/

section NonVac

/-- The component's non-vacuity: at the fixture block `k = 3` (any opening check and run data) the parameters at
`lrV2` are a covered set with `logCols = 14`; failure control: their row log is not `13`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = 3
  honestAccepts k := ∀ (tag : MTag) (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
      (Rp : ClassifyRunPublicP shieldS0),
    (∃ (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)),
      jPkR lrV2 tag 0 0 co Rp k = jNoLeg (covParamsW16R lrV2 tag 0 0 co Ly Pb))
    ∧ (jPkR lrV2 tag 0 0 co Rp k).logCols = 14 ∧ (jPkR lrV2 tag 0 0 co Rp k).logCols ≠ 13

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(3 : ℕ), rfl, fun tag co Rp => ⟨jPkR_cov lrV2 tag 0 0 co Rp 3, jPkR_logCols lrV2 tag 0 0 co Rp 3, ?_⟩⟩
  rw [jPkR_logCols]
  decide

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst
