/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece O3a (OUT-C, work-order step O3): **stage OUT-C as a
ONE-PART W16R2 profile on its twin prover's transcript, its part's shape on every accepted OUT-C, and its kinds data.**

The twin `RepO.jsoRepO` outputs, after the run's operations through the blocks, W16R2's OUT-C part steps
`rtPartStps p (rtOutcData Vo seg)` (frame, head, slots, `M`, `A`, `H`, and the layout's closing window holding the empty
opening `IncV.ozk0`). `ProfI`'s one-part profile `jsoPfI hl hq p = ⟨hl, hq, [jIncPart p]⟩` and its reader, transcript
and validity lemmas are generic in `p`; they serve OUT-C at the part `jIncPart (jsoPO …)`, where `jsoPO` stores OUT-C's
single phase three operations longer (`jIncPart` subtracts them again).

* `JsoPcsA`, `JsoPcsH`: W16R2's opening contract `RtPcs` at OUT-C's `A` / `H` verifier (one index);
* `jsoPO`: OUT-C's part: single phase `11 + shapeLen` operations (stored as `14 + shapeLen`), `2 + shapeSq` squeezes,
  `M`'s count `S`, `A` of width `nA + pA.rows`, `H` of width `nH + pH.rows`, group counts `gA`, `gH`, and the unchecked
  closing window of `A`'s width with NO group vector (`gX = 0`, the empty opening's); **`jso_pO_pre`**;
* **`jso_outc_partOk`**: on every accepted J OUT-C (`jOutcVerify`) with the slot shape, `A`'s and `H`'s group counts
  and the slots' fits, OUT-C's data has the part's shape (`RtPartOk`): the single phase's counts, the group counts,
  `X`'s empty opening (`seg.closes = []` from `jOutcVerify_ok`), and every operation within `Lq ≥ 2^20` bytes (`M`, `A`,
  `H` from their acceptance, `RtPcs.tr` / `rt_mask_tr`);
* `jsoPsO`, `jsoAccO`, `jsoDO`: OUT-C's kinds data (W16R2's `rkData`): `M` at `hl + (2 + 3)`, `A` at `hl + 2`, `H` at
  `hl + (2 + (4 + 2))` of the stage geometry `ogStage`, the unchecked `X` window read as `A`'s geometry (no kind checks
  it, `Kinds2`), accumulator W16R2's OUT-C reader `rkAccOutc` at the constant `Vo`, LogUp sum claim `Vo`'s;
  **`jso_DO_valid`**: `RtKData.Valid` from the opening contracts' geometry `RkPcsAt` at `ogStage` and `M`'s counts.

Added hypotheses (facts about the parameters, none carries a conclusion): `hPm` (OUT-C's `M` verifier is W16R2's field
check at `S`), `hcnt` (OUT-C's claim counts, W16R2's `RtOutc.hcnt` restricted to `A` and `H`), `hgt`, `hgeomLO` (the slot
geometry's fits, as the stage lane's `jcspo_fitlen`), `hsh` (the decoder's slot shape, the stage lane's `hshT`), `hgA`,
`hgH` (the decoded openings' group counts, the `CoreShape` conjuncts of the stage lane's `jcspo_dec_shape`), `hk`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every OUT-C verifier and contract, `jsoPO`'s part has the single phase
`11 + shapeLen` and no closing group vector, and the empty opening's group count is `0` (`jso_pO_fix`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV IncV StageSeg)
open ZK60.J.Run (jIncPart)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_slots_len jcspo_slots_fit)
open ZK60.Circuit (gP GF)

/-! ## 1. OUT-C's part -/

/-- W16R2's opening contract at OUT-C's `A` verifier. -/
abbrev JsoPcsA (Vo : OutcV) : Type :=
  RtPcs (fun (_ : Unit) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) =>
    Vo.pcsVerify H .a root cl o t)

/-- W16R2's opening contract at OUT-C's `H` verifier. -/
abbrev JsoPcsH (Vo : OutcV) : Type :=
  RtPcs (fun (_ : Unit) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr) =>
    Vo.pcsVerify H .h root cl o t)

/-- **OUT-C's part** (stored for `ProfI`'s profile: `jIncPart` drops three of the single phase's operations): the frame,
head and slots (`11 + shapeLen` operations, `2 + shapeSq` squeezes), `M` of `S`, `A` and `H` of the contracts' widths and
index squeezes with group counts `gA`, `gH`, and the unchecked closing window of `A`'s width with no group vector. -/
def jsoPO (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsA Vo) (pH : JsoPcsH Vo) : RtPart :=
  ⟨14 + shapeLen Vo.bp 0 Vo.bp.geom.slots, 2 + shapeSq Vo.bp 0 Vo.bp.geom.slots, S, nA + pA.rows, gA, pA.m,
    nH + pH.rows, gH, pH.m, nA + pA.rows, 0, pA.m⟩

/-- **OUT-C's single phase**: `11 + shapeLen` operations. -/
theorem jso_pO_pre (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsA Vo) (pH : JsoPcsH Vo) :
    (jIncPart (jsoPO Vo S nA nH gA gH pA pH)).pre = 11 + shapeLen Vo.bp 0 Vo.bp.geom.slots := by
  show 14 + shapeLen Vo.bp 0 Vo.bp.geom.slots - 3 = 11 + shapeLen Vo.bp 0 Vo.bp.geom.slots
  omega

/-- The slot phase's squeeze count is the shape's. -/
theorem jso_slots_sq (P : Block.BlockParams) (core : Block.Core) (hsh : StageFS.SlotsShape P.geom core)
    (hgt : P.geom.slots.length = P.geom.terms.length) :
    sqN (Block.fullOps P 0 core.slots) = shapeSq P 0 P.geom.slots := by
  rw [fullOps_sq]
  refine (full_shape P 0 core.slots P.geom.slots hsh.1 (fun i sp s hsp hs => ?_)).2
  have hi : i < P.geom.slots.length := (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨tt, htt⟩ : ∃ tt, P.geom.terms[i]? = some tt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact (hsh.2 i sp s tt hsp hs htt).1

/-- **OUT-C'S DATA HAS THE PART'S SHAPE ON EVERY ACCEPTED J OUT-C**: the single phase's counts, `A`'s and `H`'s group
counts, the empty closing opening, and every operation within `Lq ≥ 2^20` bytes. -/
theorem jso_outc_partOk (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsA Vo)
    (pH : JsoPcsH Vo) (tagM : MTag) (hPm : Vo.maskVerify = maskField tagM S)
    (hcnt : ∀ (H : HIn → Dig) (core : Block.Core) (t : Tr) (ch : List Fp2) (recs : List Block.SlotRec)
      (acc : Block.Acc) (t4 : Tr), StageFS.stageSlots H Vo.bp 2 OutcV.bga core t = .ok (ch, recs, acc, t4) →
        core.slots.length = Vo.bp.geom.slots.length →
          acc.claims.a.length = nA ∧ (acc.claims.h ++ [Vo.lay.logupSumClaim]).length = nH)
    (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomLO : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ Lq
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ Lq)
    (H : HIn → Dig) (seg : StageSeg) (t : Tr) (ios : List (ZK60.J.Lane × ZK60.J.TermClaim)) (ic : List Block.ZClaim)
    (t' : Tr) (hacc : ZK60.J.Run.jOutcVerify H Vo seg t = .ok ((ios, ic), t'))
    (hsh : StageFS.SlotsShape Vo.bp.geom seg.core) (hgA : seg.core.aOpen.groupVecs.length = gA)
    (hgH : seg.core.hOpen.groupVecs.length = gH) :
    RtPartOk Lq (jIncPart (jsoPO Vo S nA nH gA gH pA pH)) (rtOutcData Vo seg) := by
  obtain ⟨hcl, -, ch, recs, accJ, accW, t4, t5, t6, hst, -, -, -, -, -, -, -, h5, -, -, h6, -, h7, -⟩ :=
    ZK60.J.Run.jOutcVerify_ok H Vo seg t ios ic t' hacc
  obtain ⟨hcA, hcH⟩ := hcnt H seg.core _ ch recs accW t4 hst hsh.1
  rw [hPm] at h5
  obtain ⟨-, hmq, hmp⟩ := rt_mask_tr tagM S H _ _ _ t4 t5 h5
  obtain ⟨-, hvA, hpA⟩ := pA.tr () H _ _ _ t5 t6 h6 nA hcA
  obtain ⟨-, hvH, hpH⟩ := pH.tr () H _ _ _ t6 t' h7 nH hcH
  have hx : seg.closes.headD IncV.ozk0 = IncV.ozk0 := by rw [hcl]; rfl
  refine ⟨?_, ?_, hgA, hgH, ?_, fun op hop => ?_⟩
  · show (rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ (StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots)).length
      = 14 + shapeLen Vo.bp 0 Vo.bp.geom.slots - 3
    rw [List.length_append, List.length_append, StageFS.stageRootOps_length, jcspo_slots_len Vo.bp seg.core hsh hgt]
    simp only [rtOutcFrame, List.length_cons, List.length_nil]
    omega
  · show sqN (rtOutcFrame Vo.stageIndex Vo.pub.wDigest
      ++ (StageFS.stageRootOps Vo.bp seg.core 2 ++ Block.fullOps Vo.bp 0 seg.core.slots))
      = 2 + shapeSq Vo.bp 0 Vo.bp.geom.slots
    rw [sqN_append, sqN_append, rt_sqN_stageRoot, jso_slots_sq Vo.bp seg.core hsh hgt]
    simp only [rtOutcFrame, sqN]
    omega
  · show (seg.closes.headD IncV.ozk0).groupVecs.length = 0
    rw [hx]
    rfl
  · rw [rtPartStps_ops] at hop
    rcases List.mem_append.mp hop with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · exact rtOutcFrame_fit _ _ Lq hL20 op h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact StageFS.stageRootOps_len Vo.bp seg.core 2 Lq (by omega) op h2
        · exact jcspo_slots_fit Vo.bp seg.core Lq (by omega) hsh hgt hgeomLO op h2
    · rw [stpsOps_append, stpsOps_append, stpsOps_append] at h
      rcases List.mem_append.mp h with h1 | h1
      · exact mStps_fit S seg.core.maskOpen hmq hmp Lq hL20 op h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact pcsStps_fit _ _ seg.core.aOpen hvA hpA Lq hL20 op h2
        · rcases List.mem_append.mp h2 with h3 | h3
          · exact pcsStps_fit _ _ seg.core.hOpen hvH hpH Lq hL20 op h3
          · have h3' : op ∈ stpsOps (pcsStps (nA + pA.rows) pA.m IncV.ozk0) := by
              rw [← hx]
              exact h3
            exact pcsStps_fit _ _ IncV.ozk0 (fun v hv => by simp [IncV.ozk0] at hv) (by simp [IncV.ozk0]) Lq hL20
              op h3'

/-! ## 2. OUT-C's kinds data -/

section Data

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **OUT-C's part data** (header of `hl` operations): `M` (count `S`, `kM` functionals) at the frame's position
`hl + (2 + 3)`; `A` (`rA` rows, `nA` claims) at `hl + 2` and `H` (`rH` rows, `nH` claims) at `hl + (2 + (4 + 2))` of the
stage geometry `ogStage`; the unchecked closing window read as `A`'s geometry; no slots and no squeeze runs. -/
def jsoPsO (hl S kM rA rH nA nH : ℕ) : RkPart K Lq :=
  ⟨S, kM, hl + (2 + 3), rkAt ogStage rA (hl + 2), rkAt ogStage rH (hl + (2 + (4 + 2))), rkAt ogStage rA (hl + 2), nA,
    nH, nA, [], [], [], [], [], []⟩

/-- **OUT-C's accumulator reader**: W16R2's `rkAccOutc` at the constant verifier `Vo`, from `hl + 2` (after the two-absorb
frame), on the header cut at the single phase's end `hl + (jIncPart p).pre`. -/
def jsoAccO (Vo : OutcV) (hl : ℕ) (p : RtPart) : ℕ → List (TItem × Dig) → Block.Acc :=
  fun _ => rkAccOutc (fun _ => Vo) (hl + 2) (hl + (jIncPart p).pre)

/-- **OUT-C'S KINDS DATA**: W16R2's `rkData` at the one-part profile, OUT-C's part data, accumulator reader and LogUp
sum claim. -/
noncomputable def jsoDO (Vo : OutcV) (hl hq : ℕ) (p : RtPart) (kM rA rH nA nH : ℕ) : RtKData K Lq :=
  rkData U tag Lq h64 key domain hs hL (jsoPfI hl hq p) (fun _ => jsoPsO Lq hl p.S kM rA rH nA nH) (jsoAccO Vo hl p)
    (fun _ => Vo.lay.logupSumClaim) 0

end Data

section Valid

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ)
  (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ Lq)

omit [DecidableEq K] in
/-- **OUT-C'S KINDS DATA IS VALID** on a valid profile, `K` of `p²` elements, `M`'s counts within `2^20`, and the `A` /
`H` contracts at the stage geometry `ogStage` (`RkPcsAt`). -/
theorem jso_DO_valid (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsA Vo) (pH : JsoPcsH Vo)
    (hIA : RkPcsAt U tag ogStage pA) (hIH : RkPcsAt U tag ogStage pH) (hl hq kM : ℕ)
    (hv : (jsoPfI hl hq (jsoPO Vo S nA nH gA gH pA pH)).Valid) (hK : Fintype.card K = gP ^ 2)
    (hk : 0 < kM ∧ kM ≤ 2 ^ 20 ∧ 2 * S + 2 ≤ 2 ^ 20) :
    (jsoDO U tag Lq h64 key domain hs hL Vo hl hq (jsoPO Vo S nA nH gA gH pA pH) kM pA.rows pH.rows nA nH).Valid
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoPfI hl hq (jsoPO Vo S nA nH gA gH pA pH)) := by
  refine rkData_valid U tag Lq h64 key domain hs hL _ hv _ _ _ 0 hK (fun i hi => ?_) (by norm_num)
  have hi0 : i = 0 := by
    rw [jsoPfI_length] at hi
    omega
  subst hi0
  have hmA : pA.m = ogStage.mI := hIA.hm U tag ogStage_ok.hm
  have hmH : pH.m = ogStage.mI := hIH.hm U tag ogStage_ok.hm
  exact
    { slCut := fun _ h => by simp [jsoPsO] at h
      slDeg := fun _ h => by simp [jsoPsO] at h
      slWin := fun k sl h => by simp [jsoPsO] at h
      mK := hk
      mS := rfl
      gA := rkAt_ok ogStage ogStage_ok _ _
      gH := rkAt_ok ogStage ogStage_ok _ _
      gX := rkAt_ok ogStage ogStage_ok _ _
      wA := ⟨rfl, hmA.symm⟩
      wH := ⟨rfl, hmH.symm⟩
      wX := ⟨rfl, hmA.symm⟩
      r0 := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩
      r1 := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩
      h0 := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩
      h1 := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩
      lu := ⟨fun _ h => by simp [jsoPsO] at h, List.Pairwise.nil⟩ }

end Valid

/-! ## 3. Non-vacuity -/

section NonVac

/-- **The part's fixture**: at every OUT-C verifier and contract, the part's single phase is `11 + shapeLen`, its
closing window has no group vector, and the empty opening has none either (so `jso_outc_partOk`'s `X` conjunct is met
exactly). -/
theorem jso_pO_fix (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsA Vo) (pH : JsoPcsH Vo) :
    (jIncPart (jsoPO Vo S nA nH gA gH pA pH)).pre = 11 + shapeLen Vo.bp 0 Vo.bp.geom.slots
      ∧ (jIncPart (jsoPO Vo S nA nH gA gH pA pH)).gX = IncV.ozk0.groupVecs.length :=
  ⟨jso_pO_pre Vo S nA nH gA gH pA pH, rfl⟩

/-- The component's non-vacuity (gate convention): `jso_pO_fix` at every OUT-C verifier. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := ∀ (Vo : OutcV) (S nA nH gA gH : ℕ) (pA : JsoPcsA Vo) (pH : JsoPcsH Vo),
    (jIncPart (jsoPO Vo S nA nH gA gH pA pH)).pre = 11 + shapeLen Vo.bp 0 Vo.bp.geom.slots
      ∧ (jIncPart (jsoPO Vo S nA nH gA gH pA pH)).gX = IncV.ozk0.groupVecs.length

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun Vo S nA nH gA gH pA pH => jso_pO_fix Vo S nA nH gA gH pA pH⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfO
