/-
Profile J v2 (D109), D113 (2): **every production request header meets the header pin `FarDepSJ.JHdrPinS`**.

The production request headers (`JDeployedConstsJ` section 7.8, built by the classifier door for each registered
policy, each `n` and each chunk shape): the shape word always has `88` bytes and the chunk word always `56` (every
chunk of every content total from `1` to `4,096`); the parameter line has its policy's exported length at `n`
(moderate-sexual and moderate-violence `n = 1 .. 55`, moderate-hate `n = 1 .. 49`; `2,465` to `2,472` bytes). Every
chunk of a multi-chunk post has `n` equal to its policy's chunk size `n_max` and the `n_max` request's shape word and
parameter line, so the chunk forms add no word length outside the `(policy, n)` members (`chunkForms`).

* `HdrPol` (the three registered policies), `HdrPol.nMin`, `HdrPol.nMax`, `HdrPol.lenByN` (the exported parameter-line
  length at `n = nMin .. nMax`), `HdrPol.paramsLenMin`, `HdrPol.paramsLenMax`;
* **`InHdrFamAt p n w`** (the words `w` are the family's member at policy `p` and request size `n`: `nMin ≤ n ≤ nMax`,
  the shape and chunk lengths in the family's ranges, the parameter-line length the policy's exported length at `n`),
  `InHdrFam` (at some policy and `n`);
* `lenByN_length`, `lenByN_range` (every listed length lies in its policy's range), `polRange_sub` (each policy's range
  lies in the family's `2,465 .. 2,472`), `chunkForms` (the exported chunk facts);
* `famParamsRange` (a member's parameter line has `2,465` to `2,472` bytes), **`pinW_of_famAt`** (a member's words meet
  the pin's bounds), **`pinS_of_fam`** (**a header map whose every header is a family member satisfies `JHdrPinS`**:
  every policy, every `n`, every chunk);
* `exported_inFam` (the deployed configuration's exported header `DeployedV2Inst.jDeployedHdrW` is the moderate-sexual
  member at `n = 55`), **`pinS_deployedFam`** (`JHdrPinS` at `jDeployedConfigS R` through the family; `SWSdP.hpS_deployed`
  gives it through the exported words);
* `hateN1W` (a header with the moderate-hate `n = 1` word lengths `88`, `2,465`, `56`; zero bytes, since the pin and the
  family read lengths only), `hateN1_inFam`; `overW` (a `2,473`-byte parameter line), `overW_notFam`, `fx_params_over`.

No premise carries a conclusion. No probability bound; the soundness constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-header map, the exported moderate-sexual `n = 55` header and the
moderate-hate `n = 1` header (parameter lines of `2,469` and `2,465` bytes), is a family member at each header and
satisfies `JHdrPinS`; failure control (`fx_params_over`, `overW_notFam`): a header with a `2,473`-byte parameter line
is outside the family and refused by the pin.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2Inst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HdrFamS

open ZK60 ZK60.Exec ZK60.ProtocolClassify
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedHdrW jDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hdrLensS)

/-! ## 1. The production header family -/

/-- The three registered category policies of the production profile. -/
inductive HdrPol where
  | sexual
  | violence
  | hate

namespace HdrPol

/-- The policy's smallest request size `n` (`1`). -/
def nMin : HdrPol → ℕ
  | sexual => jHdrFamSexualNMin
  | violence => jHdrFamViolenceNMin
  | hate => jHdrFamHateNMin

/-- The policy's largest request size `n`, its chunk size (`55`, `55`, `49`). -/
def nMax : HdrPol → ℕ
  | sexual => jHdrFamSexualNMax
  | violence => jHdrFamViolenceNMax
  | hate => jHdrFamHateNMax

/-- The policy's exported parameter-line length at `n = nMin, ..., nMax`. -/
def lenByN : HdrPol → List ℕ
  | sexual => jHdrFamSexualParamsLenByN
  | violence => jHdrFamViolenceParamsLenByN
  | hate => jHdrFamHateParamsLenByN

/-- The policy's shortest exported parameter line (`2,467`, `2,469`, `2,465`). -/
def paramsLenMin : HdrPol → ℕ
  | sexual => jHdrFamSexualParamsLenMin
  | violence => jHdrFamViolenceParamsLenMin
  | hate => jHdrFamHateParamsLenMin

/-- The policy's longest exported parameter line (`2,470`, `2,472`, `2,468`). -/
def paramsLenMax : HdrPol → ℕ
  | sexual => jHdrFamSexualParamsLenMax
  | violence => jHdrFamViolenceParamsLenMax
  | hate => jHdrFamHateParamsLenMax

end HdrPol

/-- **The words `w` are the production family's member at policy `p` and request size `n`**: `n` is in the policy's
range, the shape and chunk words have the family's lengths, and the parameter line has the policy's exported length at
`n`. -/
def InHdrFamAt (p : HdrPol) (n : ℕ) (w : ClsHdrW) : Prop :=
  p.nMin ≤ n ∧ n ≤ p.nMax
    ∧ jHdrFamShapeLenMin ≤ w.shape.length ∧ w.shape.length ≤ jHdrFamShapeLenMax
    ∧ w.params.length = p.lenByN.getD (n - p.nMin) 0
    ∧ jHdrFamChunkLenMin ≤ w.chunk.length ∧ w.chunk.length ≤ jHdrFamChunkLenMax

/-- The words are a member of the production family at some policy and request size. -/
def InHdrFam (w : ClsHdrW) : Prop := ∃ p n, InHdrFamAt p n w

/-- Each policy's per-`n` list covers `n = nMin .. nMax`. -/
theorem lenByN_length (p : HdrPol) : p.lenByN.length = p.nMax + 1 - p.nMin := by
  cases p <;> decide

/-- Every listed parameter-line length lies in its policy's range. -/
theorem lenByN_range (p : HdrPol) :
    ∀ i, i < p.lenByN.length → p.paramsLenMin ≤ p.lenByN.getD i 0 ∧ p.lenByN.getD i 0 ≤ p.paramsLenMax := by
  cases p <;> decide

/-- Each policy's range lies in the family's, `2,465 .. 2,472`. -/
theorem polRange_sub (p : HdrPol) :
    jHdrFamParamsLenMin ≤ p.paramsLenMin ∧ p.paramsLenMax ≤ jHdrFamParamsLenMax := by
  cases p <;> decide

/-- **The exported chunk facts**: for each policy the chunk size is `n_max`, every chunk holds `min(total, chunk size)`
ids, a chunk of a multi-chunk post has the `n_max` request's header, and the parameter line at every `n` is the `n_max`
line with only its four `n`-dependent fields substituted; the shape and chunk words have one length each. -/
theorem chunkForms :
    (jHdrFamSexualChunkSize = jHdrFamSexualNMax ∧ jHdrFamSexualEveryChunkHoldsMin = true
      ∧ jHdrFamSexualMultiChunkHeaderEqualsNMaxHeader = true ∧ jHdrFamSexualParamsSubstitutionOk = true)
    ∧ (jHdrFamViolenceChunkSize = jHdrFamViolenceNMax ∧ jHdrFamViolenceEveryChunkHoldsMin = true
      ∧ jHdrFamViolenceMultiChunkHeaderEqualsNMaxHeader = true ∧ jHdrFamViolenceParamsSubstitutionOk = true)
    ∧ (jHdrFamHateChunkSize = jHdrFamHateNMax ∧ jHdrFamHateEveryChunkHoldsMin = true
      ∧ jHdrFamHateMultiChunkHeaderEqualsNMaxHeader = true ∧ jHdrFamHateParamsSubstitutionOk = true)
    ∧ jHdrFamShapeLenMin = jHdrFamShapeLenMax ∧ jHdrFamChunkLenMin = jHdrFamChunkLenMax := by
  decide

/-! ## 2. Every member meets the pin -/

/-- A family member's parameter line has `2,465` to `2,472` bytes. -/
theorem famParamsRange {p : HdrPol} {n : ℕ} {w : ClsHdrW} (hf : InHdrFamAt p n w) :
    jHdrFamParamsLenMin ≤ w.params.length ∧ w.params.length ≤ jHdrFamParamsLenMax := by
  obtain ⟨h1, h2, -, -, h5, -, -⟩ := hf
  have hi : n - p.nMin < p.lenByN.length := by
    rw [lenByN_length]
    omega
  obtain ⟨r1, r2⟩ := lenByN_range p (n - p.nMin) hi
  obtain ⟨s1, s2⟩ := polRange_sub p
  rw [h5]
  exact ⟨le_trans s1 r1, le_trans r2 s2⟩

/-- **A family member's words meet the pin's bounds** (`88`, `2,472`, `56`). -/
theorem pinW_of_famAt {p : HdrPol} {n : ℕ} {w : ClsHdrW} (hf : InHdrFamAt p n w) :
    w.shape.length ≤ jHdrFamShapeLenMax ∧ w.params.length ≤ jHdrFamParamsLenMax
      ∧ w.chunk.length ≤ jHdrFamChunkLenMax :=
  ⟨hf.2.2.2.1, (famParamsRange hf).2, hf.2.2.2.2.2.2⟩

/-- **EVERY PRODUCTION REQUEST HEADER MEETS THE PIN** (D113 (2)): a header map whose every header is a member of the
production family (any of the three policies, any `n` in its range, any chunk) satisfies `JHdrPinS`. -/
theorem pinS_of_fam {Hdr : Type} (hw : Hdr → ClsHdrW) (hf : ∀ h, InHdrFam (hw h)) : JHdrPinS hw := by
  intro h
  obtain ⟨p, n, hpn⟩ := hf h
  exact pinW_of_famAt hpn

/-! ## 3. The deployed configuration's header -/

/-- **The deployed configuration's exported header is the family's moderate-sexual member at `n = 55`**
(`jHdrFamExportedN`): `88`, `2,469` (the exported length at `n = 55`) and `56` bytes. -/
theorem exported_inFam : InHdrFamAt .sexual jHdrFamExportedN jDeployedHdrW := by
  obtain ⟨l1, l2, l3⟩ := hdrLensS
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · show jHdrFamShapeLenMin ≤ jHdrShapeBytes.length
    rw [l1]
    decide
  · show jHdrShapeBytes.length ≤ jHdrFamShapeLenMax
    rw [l1]
    decide
  · show jHdrParamsBytes.length = HdrPol.sexual.lenByN.getD (jHdrFamExportedN - HdrPol.sexual.nMin) 0
    rw [l2]
    decide
  · show jHdrFamChunkLenMin ≤ jHdrChunkBytes.length
    rw [l3]
    decide
  · show jHdrChunkBytes.length ≤ jHdrFamChunkLenMax
    rw [l3]
    decide

/-- **`JHdrPinS` at the deployed configuration through the family** (every run statement `R`): its one header is the
exported moderate-sexual `n = 55` member. -/
theorem pinS_deployedFam (R : ClassifyRunPublicP shieldS0) : JHdrPinS (jDeployedConfigS R).hw :=
  pinS_of_fam _ fun _ => ⟨_, _, exported_inFam⟩

/-! ## 4. A second member and the failure control -/

/-- **A header with the moderate-hate `n = 1` word lengths**: shape `88`, parameter line `2,465`, chunk `56` bytes (zero
bytes and zero digests; the pin and the family read lengths only). -/
def hateN1W : ClsHdrW where
  shape := List.replicate 88 0
  inDig := zeroDig
  pubSt := zeroDig
  params := List.replicate 2465 0
  calib := zeroDig
  sched := zeroDig
  chunk := List.replicate 56 0

/-- The moderate-hate `n = 1` header is the family's member at `(hate, 1)`. -/
theorem hateN1_inFam : InHdrFamAt .hate 1 hateN1W := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · show jHdrFamShapeLenMin ≤ (List.replicate 88 (0 : UInt8)).length
    rw [List.length_replicate]
    decide
  · show (List.replicate 88 (0 : UInt8)).length ≤ jHdrFamShapeLenMax
    rw [List.length_replicate]
    decide
  · show (List.replicate 2465 (0 : UInt8)).length = HdrPol.hate.lenByN.getD (1 - HdrPol.hate.nMin) 0
    rw [List.length_replicate]
    decide
  · show jHdrFamChunkLenMin ≤ (List.replicate 56 (0 : UInt8)).length
    rw [List.length_replicate]
    decide
  · show (List.replicate 56 (0 : UInt8)).length ≤ jHdrFamChunkLenMax
    rw [List.length_replicate]
    decide

/-- **Failure control**: a header whose parameter line has `2,473` bytes, one more than the family's longest. -/
def overW : ClsHdrW := { hateN1W with params := List.replicate 2473 0 }

/-- The `2,473`-byte header is no member of the family, at any policy and `n`. -/
theorem overW_notFam : ¬ InHdrFam overW := by
  rintro ⟨p, n, hf⟩
  have h := (famParamsRange hf).2
  change (List.replicate 2473 (0 : UInt8)).length ≤ jHdrFamParamsLenMax at h
  rw [List.length_replicate] at h
  exact absurd h (by decide)

/-- **Failure control**: the pin refuses a header with a `2,473`-byte parameter line. -/
theorem fx_params_over : ¬ JHdrPinS (fun _ : Unit => overW) := by
  intro hp
  have h := (hp ()).2.1
  change (List.replicate 2473 (0 : UInt8)).length ≤ jHdrFamParamsLenMax at h
  rw [List.length_replicate] at h
  exact absurd h (by decide)

/-! ## Non-vacuity -/

/-- The two-header fixture: header `true` is the exported moderate-sexual `n = 55` request, header `false` the
moderate-hate `n = 1` one. -/
def fxTwoHdr (b : Bool) : ClsHdrW := cond b jDeployedHdrW hateN1W

/-- Premises: the header map is the two-header fixture. Honest: each header is a family member (moderate-sexual
`n = 55`, moderate-hate `n = 1`), their parameter lines differ in length, the map satisfies `JHdrPinS`, and the pin
refuses the `2,473`-byte control. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool → ClsHdrW
  premises hw := hw true = jDeployedHdrW ∧ hw false = hateN1W
  honestAccepts hw := InHdrFamAt .sexual jHdrFamExportedN (hw true) ∧ InHdrFamAt .hate 1 (hw false)
    ∧ (hw true).params.length ≠ (hw false).params.length ∧ JHdrPinS hw ∧ ¬ JHdrPinS (fun _ : Unit => overW)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxTwoHdr, ⟨rfl, rfl⟩, exported_inFam, hateN1_inFam, ?_, ?_, fx_params_over⟩
  · show jHdrParamsBytes.length ≠ (List.replicate 2465 (0 : UInt8)).length
    rw [hdrLensS.2.1, List.length_replicate]
    decide
  · refine pinS_of_fam fxTwoHdr fun b => ?_
    cases b
    · exact ⟨_, _, hateN1_inFam⟩
    · exact ⟨_, _, exported_inFam⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.HdrFamS
