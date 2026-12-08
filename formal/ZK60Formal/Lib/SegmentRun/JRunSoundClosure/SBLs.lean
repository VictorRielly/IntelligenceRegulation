/-
Profile J v2 (D109), the J7 bundle at S (the ruling on the block towers' later rungs, option (a)): **S's block instances
with the salted W2 goodness, and `hcLater_jBS`'s instance facts at them**.

* `b4W`: a block family with its `W2Good` replaced (every other field kept, `rfl`);
* **`w2S`**: block `k`'s salted W2 goodness at S: `SBLw.W2GoodAS` at block `k`'s own parameters with the run's first
  rung `fH`, block `k`'s own prover, the block tower's W2 shape `laterV2.w2` at its tags and the salted table `Vw2AS`;
* **`b4SSw`**: S's block instances `SBVd.b4SS` with `W2Good := w2S` (replacing `fun _ => True`);
* `b4SSw_hW2` (`Iff.rfl`), `b4SSw_hLat`, `b4SSw_hTgs`, `b4SSw_hNtt`, `b4SSw_hbiA` (`rfl`): `SBLw.hcLater_jBS`'s
  instance premises at `bi := b4SSw k`, `Ar := P.bind (vOCS …)`, `fk := fOutT o0 k`, `(s2, s3, sB) := laterV2`;
* `hjpW`, `hhlW`, `hrunW`, `hlogW`, `hjposW`, `hcsW`: `SBVd.vdS`'s value equations at `b4SSw` (as at `b4SS`);
* `laterV2`'s shape facts for the cover (`hn2V` … `hgeo3V`, `fitsB_2p20` in `SBLw`).

No premise carries a conclusion; no probability bound; the constant does not change (`SBLw`'s header).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the W2 shape's geometry facts hold at S's NTT size `18`; failure
control: they fail at NTT size `17` (`hgeo2V`'s NTT premise is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP Shp ptsK)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ (ljCol)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)

/-! ## 1. Replacing a block family's `W2Good` -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type}
  {Ct Cw Cg Cj Cd Cf : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **A block family with its `W2Good` replaced.** -/
def b4W (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (W2 : ℕ → (QB L → Dig) → Prop) :
    (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k) :=
  fun k => { b4 k with W2Good := W2 k }

end Gen

/-! ## 2. The block tower's W2 shape at S -/

section Shape

/-- The block tower's W2 width is positive. -/
theorem hn2V : 0 < laterV2.w2.width := by decide
theorem hn3V : 0 < laterV2.w3.width := by decide
theorem hnBV : 0 < laterV2.w4.width := by decide
theorem hc2V : 0 < laterV2.w2.checks := by decide
theorem hc3V : 0 < laterV2.w3.checks := by decide
theorem hcBV : 0 < laterV2.w4.checks := by decide
theorem hrows2V : laterV2.w2.rows ≤ 2 ^ laterV2.w2.rowVars := by decide
theorem hmw2V : laterV2.w2.maskWords ≤ laterV2.w2.width := by decide
theorem h642V : laterV2.w2.width < 2 ^ 64 := by decide
theorem hrows3V : laterV2.w3.rows ≤ 2 ^ laterV2.w3.rowVars := by decide
theorem hmw3V : laterV2.w3.maskWords ≤ laterV2.w3.width := by decide
theorem h643V : laterV2.w3.width < 2 ^ 64 := by decide
theorem hBrV : laterV2.w4.rows = 1 := by decide

/-- W2's geometry at any NTT size `≥ 18`. -/
theorem hgeo2V {nttLog : ℕ} (h : 18 ≤ nttLog) :
    laterV2.w2.codeLog ≤ nttLog
      ∧ laterV2.w2.width + laterV2.w2.pads + laterV2.w2.maskWords + laterV2.w2.pads
        ≤ laterV2.w3.rows * laterV2.w3.width :=
  ⟨le_trans (by decide) h, by decide⟩

/-- W3's geometry at any NTT size `≥ 18`. -/
theorem hgeo3V {nttLog : ℕ} (h : 18 ≤ nttLog) :
    laterV2.w3.codeLog ≤ nttLog
      ∧ laterV2.w3.width + laterV2.w3.pads + laterV2.w3.maskWords + laterV2.w3.pads
        ≤ laterV2.w4.rows * laterV2.w4.width :=
  ⟨le_trans (by decide) h, by decide⟩

/-- **Failure control**: W2's code log is `18`, so its geometry fails at NTT size `17`. -/
theorem hgeo2V_fail : ¬ laterV2.w2.codeLog ≤ 17 := by decide

end Shape

/-! ## 3. S's block instances with the salted W2 goodness -/

section AtS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVd (b4SS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT b4S_run b4S_log)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **Block `k`'s salted W2 goodness at S**: `W2GoodAS` at block `k`'s parameters with S's first rung `fHS`, block
`k`'s own prover, W2's shape `laterV2.w2` at S's tower tags, the salted table and the decoding radius `e2`. -/
def w2S : ℕ → (QB Lq → Dig) → Prop :=
  fun k G => W2GoodAS (cfg.pubAt sJ).tags h64 cfg.key cfg.domain
    { (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX k).jp with
      first := fHS cfg sJ (liftH G) }
    (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX k).A U laterV2.w2.role
    laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes hL2
    (encLin (ptsK laterV2.w2.codeLog) (coefForm hn2V)) e2 (rowBits laterV2.w2.rowVars)
    (ljCol laterV2.w2.width laterV2.w2.pads hn2V) G

/-- **S's block instances with the salted W2 goodness.** -/
noncomputable def b4SSw : (k : ℕ) → BlkInst4 K Lq BlockSrc FirstRungP (shieldShape (jcLyJ k)) (jcLayJ k) :=
  b4W (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX)
    (w2S Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2)

/-- **`hW2` at S** (`Iff.rfl`). -/
theorem b4SSw_hW2 (k : ℕ) (G : QB Lq → Dig) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).W2Good G
      ↔ W2GoodAS (cfg.pubAt sJ).tags h64 cfg.key cfg.domain
        { (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp with
          first := fHS cfg sJ (liftH G) }
        (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A U laterV2.w2.role
        laterV2.w2.codeLog laterV2.w2.rowVars laterV2.w2.rows laterV2.w2.lanes hL2
        (encLin (ptsK laterV2.w2.codeLog) (coefForm hn2V)) e2 (rowBits laterV2.w2.rowVars)
        (ljCol laterV2.w2.width laterV2.w2.pads hn2V) G :=
  Iff.rfl

/-- **`hLat` at S**: block `k`'s later geometry is `laterV2`. -/
theorem b4SSw_hLat (k : ℕ) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.cfg.later
      = ⟨laterV2.w2, laterV2.w3, laterV2.w4⟩ := rfl

/-- **`hTgs` at S.** -/
theorem b4SSw_hTgs (k : ℕ) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.tags
      = (cfg.pubAt sJ).tags := rfl

/-- **`hNtt` at S.** -/
theorem b4SSw_hNtt (k : ℕ) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.cfg.nttLog
      = (cfg.pubAt sJ).nttLog := rfl

/-- **`hbiA` at S**: block `k`'s prover is the run prover followed by block `k`'s output map. -/
theorem b4SSw_hbiA (k : ℕ) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A
      = (P.bind (vOCS Lq cfg sJ decOut d0 o0)).bind (fun o => OC.ret (fOutT o0 k o)) := rfl

/-- Every field but `W2Good` is `b4SS`'s (`rfl`). -/
theorem b4SSw_A (k : ℕ) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A
      = (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX k).A := rfl

theorem b4SSw_jp (k : ℕ) :
    (jb4Base (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) k).jp
      = jpS cfg sJ k := rfl

theorem b4SSw_jpos (k : ℕ) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jpos = 9 := rfl

/-- `vdS`'s `hrun` at `b4SSw`. -/
theorem b4SSw_run (k : ℕ) (G : QB Lq → Dig) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.run G
      = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G) :=
  (b4S_run hR U (jpS cfg sJ) (jpS_hlc cfg sJ) (hdrLenS cfg sJ) (fun _ => 9) o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX (vOCS Lq cfg sJ decOut d0 o0) (fOutT o0) P G k).trans (by rw [OC.run_bind])

/-- `vdS`'s `hlogA` at `b4SSw`. -/
theorem b4SSw_log (k : ℕ) (G : QB Lq → Dig) :
    ((b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.runLog G).2
      = ((P.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog G).2 :=
  b4S_log hR U (jpS cfg sJ) (jpS_hlc cfg sJ) (hdrLenS cfg sJ) (fun _ => 9) o0 RD rE QE XE4 Rm ioIn ioOut ev xJ msX (vOCS Lq cfg sJ decOut d0 o0) (fOutT o0) P G k

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: W2's and W3's geometry hold at NTT size `18`; W2's fails at `17`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := 18 ≤ n
  honestAccepts n := (laterV2.w2.codeLog ≤ n ∧ laterV2.w3.codeLog ≤ n) ∧ ¬ laterV2.w2.codeLog ≤ 17

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(18 : ℕ), le_rfl, ⟨(hgeo2V le_rfl).1, (hgeo3V le_rfl).1⟩, hgeo2V_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs
