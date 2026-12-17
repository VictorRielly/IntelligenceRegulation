/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 3: **IN-C's opening facts and opening-failure side event,
generic in the column extractor and in the input endpoint's semantics.**

Twins of `Stages.OpenEv.JcsOpenOk` / `JcsOpenInOk` and `WinCvStU.StInOpenFail` with the stage's claim and mask
semantics at a column extractor `cx` (`SWExt.stgCsvG` / `stgMsvG`) and the input endpoint's claim semantics a parameter
`epX` (v1: `RunEp.endpointClaim`, read through v1's two-query leaf; S: the salted endpoint reader). At S the IN-C side
event is `StInOpenFailG` at `SWExt.cxS`, which reads the tables the S verifier's `lrV2` openings authenticate.

* **`JcsOpenOkG`**, **`JcsOpenInOkG`**, **`StInOpenFailG`**;
* v1 cross-checks: **`jcsOpenOkG_v1`**, **`jcsOpenInOkG_v1`**, **`stInOpenFailG_v1`** (each `=` its v1 original at
  `cx := cxV1 tag L h64`, `epX := endpointClaim …`);
* **`jcsOpenInOkG_nil`**: the opening facts hold at the empty transcript (no reading), at every extractor.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every extractor and endpoint semantics the opening facts
hold off the readings (`jcsOpenInOkG_nil`), so the side event is not identically true; failure control: the per-window
facts they quantify are refutable (`OpenEv.jcsoe_M_fail`, `OpenEv.jcsoe_C_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWExt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStU
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenOk JcsOpenInOk StgClaimsEpS jcsoe_noRd jcsoe_M_fail
  jcsoe_C_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU (StInOpenFail)

/-! ## 1. The opening facts and the side event -/

section Ok

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **A stage's `A`/`H` and `M` opening facts** (`JcsOpenOk` at the extractor `cx`). -/
def JcsOpenOkG (U : K) (cx : ColEx L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (lc h Q e rA rH S : ℕ) (lsc : Block.ZClaim) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  StgClaimsAH U key domain Pof m hdrLen bgaOf absOf
      (stgCsvG U cx lc h Q e rA rH hdrLen (hdrLen + 4 + m) (fun _ _ _ => 0)) G Lg τ
    ∧ StgMAt U key domain Pof m hdrLen bgaOf absOf (stgMsvG U cx S (hdrLen + 3)) G Lg τ
    ∧ ∀ hdr core ch rs, StgRd key domain L Pof m hdrLen bgaOf G τ hdr core ch rs →
      stgCsvG U cx lc h Q e rA rH hdrLen (hdrLen + 4 + m) (fun _ _ _ => 0) (stgVw absOf Lg τ) .h lsc
        = lsc.value.toK U

/-- **IN-C's opening facts** (`JcsOpenInOk` at the extractor `cx` and the endpoint semantics `epX`). -/
def JcsOpenInOkG (U : K) (cx : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vi : IncV)
    (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  JcsOpenOkG U cx key domain (Block.absOfC (chainEncB key domain hs L hL)) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15
      hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) lc h Q e rA rH S Vi.lay.logupSumClaim G Lg τ
    ∧ StgClaimsEpS U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Block.absOfC (chainEncB key domain hs L hL)) (fun _ k => StageV.incElog Vi.pub Vi.geo.bLogN k)
      (fun v _ z => epX v z) G Lg τ

/-- **IN-C's opening failure at a log and trace** (`StInOpenFail` at the extractor `cx` and the endpoint semantics
`epX`). -/
def StInOpenFailG (U : K) (cx : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vi : IncV)
    (n0 hdrLen rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  ¬ (JcsOpenInOkG U cx epX key domain hs hL Vi hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G Lg τ
    ∧ StgTrueAtC U key domain (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 hdrLen (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero))
      (Block.absOfC (chainEncB key domain hs L hL))
      (fun v ch => ((vdWin Vi) (v.2.take n0)).bp (incCtx ((vdWin Vi) (v.2.take n0)).pub ch))
      (fun v k => incElog ((vdWin Vi) (v.2.take n0)).pub ((vdWin Vi) (v.2.take n0)).geo.bLogN k)
      (stgCsvG U cx ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 15) csIO)
      (stgMsvG U cx S (hdrLen + 3)) G Lg τ)

end Ok

/-! ## 2. v1 cross-checks -/

section V1

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) {L : ℕ} (h64 : 64 ≤ L)

theorem jcsOpenOkG_v1 (key : Option Dig) (domain : List UInt8) (absOf : QB L → Option (List UInt8))
    (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ) (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (lc h Q e rA rH S : ℕ)
    (lsc : Block.ZClaim) (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) :
    JcsOpenOkG U (cxV1 tag L h64) key domain absOf Pof m hdrLen bgaOf lc h Q e rA rH S lsc G Lg τ
      = JcsOpenOk U tag h64 key domain absOf Pof m hdrLen bgaOf lc h Q e rA rH S lsc G Lg τ := by
  unfold JcsOpenOkG JcsOpenOk
  rw [stgCsvG_v1, stgMsvG_v1]

theorem jcsOpenInOkG_v1 (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vi : IncV) (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) :
    JcsOpenInOkG U (cxV1 tag L h64) (endpointClaim tag L h64 key domain hs hL U) key domain hs hL Vi hdrLen lc h Q
        e rA rH S G Lg τ
      = JcsOpenInOk U tag h64 key domain hs hL Vi hdrLen lc h Q e rA rH S G Lg τ := by
  unfold JcsOpenInOkG JcsOpenInOk
  rw [jcsOpenOkG_v1]

theorem stInOpenFailG_v1 (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (Vi : IncV) (n0 hdrLen rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig) (Lg : List (QB L × Dig))
    (τ : List (TItem × Dig)) :
    StInOpenFailG U (cxV1 tag L h64) (endpointClaim tag L h64 key domain hs hL U) key domain hs hL Vi n0 hdrLen rA rH
        S csIO G Lg τ
      = StInOpenFail U tag h64 key domain hs hL Vi n0 hdrLen rA rH S csIO G Lg τ := by
  unfold StInOpenFailG StInOpenFail
  rw [jcsOpenInOkG_v1, stgCsvG_v1, stgMsvG_v1]

end V1

/-! ## 3. Off the readings -/

section Nil

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **IN-C's opening facts hold at the empty transcript** (no reading), at every extractor, endpoint semantics and log. -/
theorem jcsOpenInOkG_nil (U : K) (cx : ColEx L) (epX : StgVw L → Block.ZClaim → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vi : IncV)
    (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) :
    JcsOpenInOkG U cx epX key domain hs hL Vi hdrLen lc h Q e rA rH S G Lg [] := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> intro hdr core ch rs hrd <;>
    exact absurd hrd (jcsoe_noRd key domain _ _ _ _ G hdr core ch rs)

end Nil

/-! ## 4. Non-vacuity -/

/-- Premises: the per-window facts are refutable (`jcsoe_M_fail`, `jcsoe_C_fail`); honest: at every extractor (in
particular S's salted `cxS`) and endpoint semantics, IN-C's opening facts hold at the empty transcript. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ Block.MTrue (0 : GF) (fun _ => 1) [⟨[], Fp2.zero⟩]
    ∧ ¬ Block.ClaimsTrue (0 : GF) (fun _ _ => 1) { a := [⟨[], Fp2.zero⟩] }
  honestAccepts _ := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vi : IncV) (G : QB 64 → Dig),
    JcsOpenInOkG (0 : GF) (cxS MTag.legacy 64 le_rfl) (fun _ _ => 0) none domain hs hL Vi 0 0 0 0 0 0 0 0 G [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨jcsoe_M_fail, jcsoe_C_fail⟩, fun domain hs hL Vi G =>
    jcsOpenInOkG_nil (0 : GF) (cxS MTag.legacy 64 le_rfl) (fun _ _ => 0) none domain hs hL Vi 0 0 0 0 0 0 0 0 G []⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen
