/-
Profile J v2 (D109), the J7 bundle at S: **the bundle's shape fields and rung spans at S** (`BundleSG.J7DataTQS`'s
`fams`, `hFm`, `hW`, `h24`, `lo`, `hi`, `hrg`, `hlp`).

* **`famsS`**, **`hFmS`**, **`hWS`**, **`h24S`**: S's block shapes are `shieldShape (jcLyJ k)` (`SBInst.b4FS`), so the
  lookup families are the shield export's (`famsLogUpW16U1`, `famsOK_shieldU1`, `shieldU1_shapes_w16Widths` at
  `AsmJ.jcLyJ_mem`), and every shape has `h24` (`rfl`);
* **`loSJ`**, **`hiSJ`**, **`hrgSJ`**: block `k`'s span `[lo k, hi k)` of the run chain at S, `WdOkJ.loJ` / `hiJ` /
  `hrgJ` at S's schedule `SBHBr.rtSJ` and cap `SBHBr.nBS`; **`loSJ_eq`**, **`hiSJ_eq`**: they are S's header lengths
  `SBHBr.hdrLenS` (statement-free), i.e. EXACTLY `SBGate.gateR_of_ops`'s `lo`, `hi` at `c0 := 8 + 2 + |IN-C|`,
  `bl := nBS` (the honest gate of `SBGateS.passRep_lo_eqG` / `hi_eqG`);
* **`hlpS`**: the helpers' event at S's oracle-indexed block instances (`SBRc.EvHlpJG` at `jcAtH (jb4At … b4 G k) fH G`,
  helper start claims `HGd` a parameter).

No premise carries a conclusion; no probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture caps `bl := fun _ => 1`, `c0 := 0`, block `0`'s span ends
where block `1`'s starts (`hrg` met); failure control: a block's own span is nonempty (`lo 1 < hi 1`), so `hrg` would fail
at `k₁ = k₂`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHBr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdOkJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AsmJ
import ZK60Formal.RunShapeShieldU1
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRg

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (famsLogUpW16U1 famsOK_shieldU1 shieldU1_shapes_w16Widths)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLyJ_mem)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (rtSJ nBS hdrLenS rtSJ_hdrLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdOkJ (loJ hiJ hrgJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (EvHlpJG)
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Circuit (GF)

/-! ## 1. The shape fields -/

/-- **S's lookup families** (the shield export's). -/
def famsS : List (ℕ × ℕ) := famsLogUpW16U1

theorem hFmS : ZK60.Circuit.FamsOK famsS := famsOK_shieldU1

/-- **`hW` at S**: every block shape `shieldShape (jcLyJ k)` has the export's widths. -/
theorem hWS : ∀ k, ZK60.Layout.W16Widths (shieldShape (jcLyJ k)) famsS :=
  fun k => shieldU1_shapes_w16Widths (jcLyJ k) (jcLyJ_mem k)

/-- **`h24` at S.** -/
theorem h24S : ∀ k, (shieldShape (jcLyJ k)).h24 = true := fun _ => rfl

/-! ## 2. The rung spans -/

section Span

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (sJ : ClsStmt Hdr)

/-- **Block `k`'s span start at S** (`WdOkJ.loJ` at S's schedule and cap). -/
noncomputable def loSJ : ℕ → ℕ := loJ (rtSJ Lq hL20 cfg hhf sJ) (nBS cfg sJ)

/-- **Block `k`'s span end at S** (`WdOkJ.hiJ`). -/
noncomputable def hiSJ : ℕ → ℕ := hiJ (rtSJ Lq hL20 cfg hhf sJ) (nBS cfg sJ)

/-- **`hrg` at S**: the spans are ordered. -/
theorem hrgSJ : ∀ k₁ k₂, k₁ < k₂ → hiSJ Lq hL20 cfg hhf sJ k₁ ≤ loSJ Lq hL20 cfg hhf sJ k₂ :=
  hrgJ (rtSJ Lq hL20 cfg hhf sJ) (nBS cfg sJ)

/-- **The span start is S's header length** (statement-free; `gateR_of_ops`'s `lo` at `c0 := 8 + 2 + |IN-C|`). -/
theorem loSJ_eq (k : ℕ) : loSJ Lq hL20 cfg hhf sJ k = hdrLenS cfg sJ k :=
  rtSJ_hdrLen Lq hL20 cfg hhf sJ sJ k

/-- **The span end is the next block's header length.** -/
theorem hiSJ_eq (k : ℕ) : hiSJ Lq hL20 cfg hhf sJ k = hdrLenS cfg sJ (k + 1) :=
  rtSJ_hdrLen Lq hL20 cfg hhf sJ sJ (k + 1)

/-- **`gateR_of_ops`'s form**: `lo k = c0 + jBlksLen bl k + 2` at `c0 := 8 + 2 + |IN-C|`, `bl := nBS`. -/
theorem loSJ_ops (k : ℕ) :
    loSJ Lq hL20 cfg hhf sJ k = (8 + 2 + (jIncPart (FarDepSJ.pDS cfg)).len) + jBlksLen (nBS cfg sJ) k + 2 :=
  loSJ_eq Lq hL20 cfg hhf sJ k

theorem hiSJ_ops (k : ℕ) :
    hiSJ Lq hL20 cfg hhf sJ k
      = (8 + 2 + (jIncPart (FarDepSJ.pDS cfg)).len) + jBlksLen (nBS cfg sJ) (k + 1) + 2 :=
  hiSJ_eq Lq hL20 cfg hhf sJ k

end Span

/-! ## 3. The helpers' event at S's block instances -/

section Hlp

variable {K : Type} [Field K] [Algebra GF K] (U : K) {L : ℕ} (LC : (HIn → Dig) → LaterCh)
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **The bundle's `hlp` at a block family**: the helpers' event (`EvHlpJG LC`, start claims `HGd k`) at the
oracle-indexed block instance. -/
def hlpS (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (HGd : ℕ → Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop) :
    ℕ → (QB L → Dig) → Prop :=
  fun k G => EvHlpJG U LC key domain hs hL k (jcAtH (jb4At key domain hs hL b4 G k) fH G) (HGd k) G

end Hlp

/-! ## Non-vacuity -/

section NonVac

/-- Block `0`'s span end at the fixture caps (`c0 := 0`, `bl := fun _ => 1`). -/
theorem fxRg_ok : 0 + jBlksLen (fun _ => 1) (0 + 1) + 2 ≤ 0 + jBlksLen (fun _ => 1) 1 + 2 := le_rfl

/-- **Failure control**: block `1`'s own span is nonempty, so `hrg` cannot hold at `k₁ = k₂`. -/
theorem fxRg_fail : 0 + jBlksLen (fun _ => 1) 1 + 2 < 0 + jBlksLen (fun _ => 1) (1 + 1) + 2 := by
  simp only [jBlksLen]
  omega

/-- The component's non-vacuity (gate convention): `hrg`'s shape holds at adjacent blocks of the fixture caps, and a
block's own span is nonempty. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := 0 + jBlksLen (fun _ => 1) (0 + 1) + 2 ≤ 0 + jBlksLen (fun _ => 1) 1 + 2
  honestAccepts _ := 0 + jBlksLen (fun _ => 1) 1 + 2 < 0 + jBlksLen (fun _ => 1) (1 + 1) + 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxRg_ok, fxRg_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRg
