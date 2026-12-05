/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece 3: **stage IN-C as a ONE-PART W16R2 profile on the
stage prover's own transcript, and its kinds data.**

J's IN-C operations ARE W16R2's part layout: `jRtInst`'s `inOps seg = stpsOps (rtPartStps (jIncPart p) (jIncData Vi cx0
seg.1))` (JRunInst.lean), and `jInc_ops` gives `RtPartOk` of that data on every accepted IN-C. So the IN-C stage
prover's operations (the run header, `bind_root`'s two absorbs, IN-C's part, then anything) are, up to their tail, the
steps of the one-part profile `⟨hl, hq, [jIncPart p]⟩`, and W16R2's kinds machinery (RunTrKinds.lean: `rtKB`, `rtKM`,
`rtKA` on `rtTr`; RunKindsData.lean / RunEpBOpen.lean: `rkData`, `ebData`) applies to it.

* `jsoPfI`: the one-part profile; **`jsoPfI_valid`**: its `RtProf.Valid` from the part's numeric facts;
* `JsoRdOk`, `jsoRdI`: the reader of the profile's header and part data off ANY output's operations (by choice, among
  the data whose steps the operations run; the transcript does not depend on the choice); **`jso_rtTr_I`**: whenever the
  operations are `hdr0 ++ stpsOps (rtPartStps (jIncPart p) d) ++ rest` with `RtGood` of `(hdr0, [d])`, the profile's
  transcript `rtTr` IS the trace of `hdr0 ++ stpsOps (rtPartStps (jIncPart p) d)`; **`jso_opTrace_I`**: the trace of
  all the operations is that transcript followed by the trace of `rest`;
* `jsoPsI` (IN-C's part data: `M` at the frame's position `hl + 2 + 3`, `A` at `hl + 2` and `H` at `hl + 2 + 4 + m`
  of the stage code geometry `ogStage`, the input endpoint at the header's position `1` of `ogEp`, no slots and no
  squeeze runs), `jsoAccI` (IN-C's accumulator reader: W16R2's `rkAccInc` at the constant verifier `Vi`), `jsoDI` (the
  kinds data: `ebData` with the endpoint read under `abRdIn`, as W16R2's repair B), **`jso_DI_valid`**: `RtKData.Valid`
  from W16R2's IN-C contract `RtInc` (`hwA`, `hmA`, `hwH`, `hmH`, `hwX`, `hmX`) and the verifiers' geometry facts
  `RkPcsAt` at `ogStage` / `ogEp`.

Added hypotheses (all facts about parameters, none carries a conclusion): `jsoPfI_valid`'s `hl0`, `hsqs`, `hsq`,
`hlen` (the profile's own `Valid` fields, restated per part); `jso_DI_valid`'s `hk` (`M`'s counts, `RkPart.Ok.mK`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the validity premises hold at a concrete part `jsoPex` (pre `4`, every
other count `1`) and give a valid profile (`jso_pex_valid`); `JsoRdOk` holds at a concrete output whose part is all
empty data `RtData.nil` at the all-zero part `jsoP0` for every `Lq ≥ 64` (`jso_rdok_fix`), so `jso_rtTr_I`'s
premise `RtGood` is inhabited.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunInst
import ZK60Formal.RunEpBOpen
import ZK60Formal.RunStageRdRun
import ZK60Formal.RunOpenGeoTier
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (IncV StageGeom IncCtx)
open ZK60.J.Run (jIncPart)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The one-part profile -/

/-- **Stage IN-C's one-part profile**: header of `hl` operations and `hq` squeezes (the run header and `bind_root`'s
absorbs), then IN-C's part `jIncPart p`. -/
def jsoPfI (hl hq : ℕ) (p : RtPart) : RtProf := ⟨hl, hq, [jIncPart p]⟩

theorem jsoPfI_sqs (hl hq : ℕ) (p : RtPart) :
    (jsoPfI hl hq p).sqs = List.replicate hq 1 ++ (jIncPart p).sqs := by
  simp [jsoPfI, RtProf.sqs]

/-- **The profile is valid** when the header is nonempty, every squeeze run of the part is positive and at most
`2^61` wide, the squeezes number fewer than `2^64` and the operations at most `2^21`. -/
theorem jsoPfI_valid (hl hq : ℕ) (p : RtPart) (hl0 : 0 < hl)
    (hsqs : ∀ n ∈ (jIncPart p).sqs, 0 < n ∧ n ≤ 2 ^ 61) (hsq : hq + (jIncPart p).sq < 2 ^ 64)
    (hlen : hl + (jIncPart p).len ≤ 2 ^ 21) : (jsoPfI hl hq p).Valid where
  hdr := hl0
  pos n hn := by
    rw [jsoPfI_sqs, List.mem_append] at hn
    rcases hn with h | h
    · rw [List.eq_of_mem_replicate h]
      exact Nat.one_pos
    · exact (hsqs n h).1
  le n hn := by
    rw [jsoPfI_sqs, List.mem_append] at hn
    rcases hn with h | h
    · rw [List.eq_of_mem_replicate h]
      norm_num
    · exact (hsqs n h).2
  sq := by
    rw [jsoPfI_sqs, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, RtPart.sqs_sum]
    exact hsq
  len := by
    simp only [RtProf.len, jsoPfI, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact hlen

theorem jsoPfI_off0 (hl hq : ℕ) (p : RtPart) : (jsoPfI hl hq p).off 0 = hl := by
  simp [RtProf.off, jsoPfI]

theorem jsoPfI_part0 (hl hq : ℕ) (p : RtPart) : (jsoPfI hl hq p).part 0 = jIncPart p := rfl

theorem jsoPfI_length (hl hq : ℕ) (p : RtPart) : (jsoPfI hl hq p).parts.length = 1 := rfl

/-! ## 2. The reader of the stage prover's output and the profile's transcript -/

section Rd

variable (Lq hl hq : ℕ) (p : RtPart)

/-- **The operations run the profile's steps on the data `d`**: `RtGood` of the header `os.take hl` with `[d]`, and the
part's operations are the next ones. -/
def JsoRdOk (os : List Op) (d : RtData) : Prop :=
  RtGood Lq (jsoPfI hl hq p) (os.take hl, [d])
    ∧ (os.drop hl).take (jIncPart p).len = stpsOps (rtPartStps (jIncPart p) d)

/-- **The profile's reader off an output's operations**: the header `os.take hl` and a part data the operations run
(chosen), or no part data (the profile's transcript is then empty, `rtS_bad`). -/
noncomputable def jsoRdI {α : Type} (ops : α → List Op) (o : α) : List Op × List RtData :=
  haveI := Classical.propDecidable (∃ d, JsoRdOk Lq hl hq p (ops o) d)
  if h : ∃ d, JsoRdOk Lq hl hq p (ops o) d then ((ops o).take hl, [Classical.choose h]) else ((ops o).take hl, [])

/-- A part's operations number the part's count on data of the profile's shape. -/
theorem jso_part_len (d : RtData) (hd : RtPartOk Lq (jIncPart p) d) :
    (stpsOps (rtPartStps (jIncPart p) d)).length = (jIncPart p).len :=
  rtPartStps_length _ _ hd.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1

/-- The steps of the profile on a header and one part datum. -/
theorem jso_rtStps_ops (h0 : List Op) (d : RtData) :
    stpsOps (rtStps (jsoPfI hl hq p) (h0, [d])) = h0 ++ stpsOps (rtPartStps (jIncPart p) d) := by
  show stpsOps (opsStps h0 ++ (rtPartStps (jIncPart p) d ++ rtPartsStps [] [])) = _
  rw [stpsOps_append, stpsOps_opsStps, stpsOps_append]
  simp [rtPartsStps, stpsOps]

variable (key : Option Dig) (domain : List UInt8)

/-- **THE PROFILE'S TRANSCRIPT ON AN OUTPUT WHOSE OPERATIONS RUN IT**: if the output's operations are
`hdr0 ++ stpsOps (rtPartStps (jIncPart p) d) ++ rest` with `RtGood` of `(hdr0, [d])`, the profile's transcript `rtTr`
(at the reader `jsoRdI`) is the trace of `hdr0 ++ stpsOps (rtPartStps (jIncPart p) d)` (whatever datum the reader
chose: the operations determine the trace). -/
theorem jso_rtTr_I {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (d : RtData)
    (rest : List Op) (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) d) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [d])) :
    rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o
      = opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr0 ++ stpsOps (rtPartStps (jIncPart p) d)) := by
  have hl0 : hdr0.length = hl := hg.1
  have hpd : RtPartOk Lq (jIncPart p) d := by
    have h2 := hg.2.2.2
    cases h2 with
    | cons h _ => exact h
  have hpl := jso_part_len Lq p d hpd
  have htk : (ops o).take hl = hdr0 := by
    rw [hops, List.append_assoc, List.take_left' hl0]
  have hdr : ((ops o).drop hl).take (jIncPart p).len = stpsOps (rtPartStps (jIncPart p) d) := by
    rw [hops, List.append_assoc, List.drop_left' hl0, List.take_left' hpl]
  have hex : ∃ d', JsoRdOk Lq hl hq p (ops o) d' := ⟨d, by rw [htk]; exact hg, hdr⟩
  have hrd : jsoRdI Lq hl hq p ops o = ((ops o).take hl, [Classical.choose hex]) := by
    unfold jsoRdI
    split
    · rfl
    · rename_i hn
      exact absurd hex hn
  have hspec := Classical.choose_spec hex
  unfold rtTr
  rw [rtS_good Lq _ _ o (by rw [hrd]; exact hspec.1), hrd, jso_rtStps_ops, ← hspec.2, ← List.take_add, hops,
    List.take_left' (by rw [List.length_append, hl0, hpl])]

/-- **The trace of all the operations is the profile's transcript followed by the trace of the rest.** -/
theorem jso_opTrace_I {α : Type} (ops : α → List Op) (G : QB Lq → Dig) (o : α) (hdr0 : List Op) (d : RtData)
    (rest : List Op) (hops : ops o = hdr0 ++ stpsOps (rtPartStps (jIncPart p) d) ++ rest)
    (hg : RtGood Lq (jsoPfI hl hq p) (hdr0, [d])) :
    opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops o)
      = rtTr key domain Lq (jsoPfI hl hq p) (jsoRdI Lq hl hq p ops) G o
        ++ opTrace (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr0 ++ stpsOps (rtPartStps (jIncPart p) d))) rest := by
  rw [jso_rtTr_I Lq hl hq p key domain ops G o hdr0 d rest hops hg, hops, Block.opTrace_append]

end Rd

/-! ## 3. IN-C's kinds data -/

section Data

variable {K : Type} [Field K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ) (h64 : 64 ≤ Lq) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ Lq)

/-- **IN-C's part data** (header of `hl` operations, `m` head draws): `M` (mask-spec count `S`, `kM` functionals) at
the stage frame's position `hl + 2 + 3`; `A` (`rA` rows, `nA` claims) at `hl + 2` and `H` (`rH` rows, `nH` claims) at
`hl + 2 + 4 + m`, both of the stage code geometry `ogStage`; the input endpoint (`rX` rows, `nX` claims) of `ogEp`, its
root read at the header's position `1` (the classifier header's `expected-IO`); no slots and no squeeze runs (those
are the stage lane's). -/
def jsoPsI (hl m S kM rA rH rX nA nH nX : ℕ) : RkPart K Lq :=
  ⟨S, kM, hl + (2 + 3), rkAt ogStage rA (hl + 2), rkAt ogStage rH (hl + (2 + (4 + m))), rkAt ogEp rX 1, nA, nH, nX,
    [], [], [], [], [], []⟩

/-- **IN-C's accumulator reader**: W16R2's `rkAccInc` at the constant verifier `Vi`, from the stage header's start
`hl + 2` (after J's two-absorb frame), on the header cut at the part's single phase's end `hl + (jIncPart p).pre`. -/
def jsoAccI (Vi : IncV) (hl : ℕ) (p : RtPart) : ℕ → List (TItem × Dig) → Block.Acc :=
  fun _ => rkAccInc (fun _ => Vi) (hl + 2) (hl + (jIncPart p).pre)

/-- **IN-C'S KINDS DATA**: W16R2's repair-B kinds data `ebData` (the closing opening, the input endpoint, read under
`abRdIn`) at the one-part profile, IN-C's part data, IN-C's accumulator reader and IN-C's LogUp sum claim. -/
noncomputable def jsoDI (Vi : IncV) (hl hq : ℕ) (p : RtPart) (m kM rA rH rX nA nH nX : ℕ) : RtKData K Lq :=
  ebData U tag Lq h64 key domain hs hL abRdIn (jsoPfI hl hq p)
    (fun _ => jsoPsI Lq hl m p.S kM rA rH rX nA nH nX) (jsoAccI Vi hl p) (fun _ => Vi.lay.logupSumClaim) 0

end Data

section Valid

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (tag : MTag) (Lq : ℕ)
  (h64 : 64 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ Lq)

omit [DecidableEq K] in
/-- **IN-C'S KINDS DATA IS VALID** (`RtKData.Valid`, the side conditions of `rtKB`, `rtKM`, `rtKA`): on a valid
profile, `K` of `p²` elements, `M`'s counts within `2^20`, and W16R2's IN-C contract `I` (its claim counts and the
openings' widths are the part's) with its three opening verifiers at the stage geometry `ogStage` (`A`, `H`) and the
endpoint geometry `ogEp` (`RkPcsAt`). -/
theorem jso_DI_valid (Vi : IncV) (Gs : StageGeom) (hl hq : ℕ) (p : RtPart) (m kM : ℕ)
    (I : RtInc Lq (fun _ : Unit => Vi) (fun _ => Gs) p) (hIA : RkPcsAt U tag ogStage I.pA)
    (hIH : RkPcsAt U tag ogStage I.pH) (hIX : RkPcsAt U tag ogEp I.pX) (hv : (jsoPfI hl hq p).Valid)
    (hK : Fintype.card K = gP ^ 2) (hk : 0 < kM ∧ kM ≤ 2 ^ 20 ∧ 2 * p.S + 2 ≤ 2 ^ 20) :
    (jsoDI U tag Lq h64 key domain hs hL Vi hl hq p m kM I.pA.rows I.pH.rows I.pX.rows I.nA I.nH I.nIn).Valid
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) (jsoPfI hl hq p) := by
  refine ebData_valid U tag Lq h64 key domain hs hL abRdIn _ hv _ _ _ 0 hK (fun i hi => ?_) (by norm_num)
  have hi0 : i = 0 := by
    rw [jsoPfI_length] at hi
    omega
  subst hi0
  have hmA : p.mA = ogStage.mI := by rw [← I.hmA]; exact hIA.hm U tag ogStage_ok.hm
  have hmH : p.mH = ogStage.mI := by rw [← I.hmH]; exact hIH.hm U tag ogStage_ok.hm
  have hmX : p.mX = ogEp.mI := by rw [← I.hmX]; exact hIX.hm U tag ogEp_ok.hm
  exact
    { slCut := fun _ h => by simp [jsoPsI] at h
      slDeg := fun _ h => by simp [jsoPsI] at h
      slWin := fun k sl h => by simp [jsoPsI] at h
      mK := hk
      mS := rfl
      gA := rkAt_ok ogStage ogStage_ok _ _
      gH := rkAt_ok ogStage ogStage_ok _ _
      gX := rkAt_ok ogEp ogEp_ok _ _
      wA := ⟨I.hwA, hmA.symm⟩
      wH := ⟨I.hwH, hmH.symm⟩
      wX := ⟨I.hwX, hmX.symm⟩
      r0 := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩
      r1 := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩
      h0 := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩
      h1 := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩
      lu := ⟨fun _ h => by simp [jsoPsI] at h, List.Pairwise.nil⟩ }

end Valid

/-! ## 4. Non-vacuity -/

section NonVac

/-- A concrete part: single phase of `4` operations, every other count `1`. -/
def jsoPex : RtPart := ⟨4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

/-- **The validity premises hold at the concrete part and give a valid profile.** -/
theorem jso_pex_valid :
    (∀ n ∈ (jIncPart jsoPex).sqs, 0 < n ∧ n ≤ 2 ^ 61) ∧ 0 + (jIncPart jsoPex).sq < 2 ^ 64
      ∧ 1 + (jIncPart jsoPex).len ≤ 2 ^ 21 ∧ (jsoPfI 1 0 jsoPex).Valid := by
  have h1 : ∀ n ∈ (jIncPart jsoPex).sqs, 0 < n ∧ n ≤ 2 ^ 61 := by
    intro n hn
    simp only [jIncPart, jsoPex, RtPart.sqs, List.replicate, List.nil_append, List.cons_append, List.mem_cons,
      List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h2 : 0 + (jIncPart jsoPex).sq < 2 ^ 64 := by
    simp only [jIncPart, jsoPex, RtPart.sq]
    norm_num
  have h3 : 1 + (jIncPart jsoPex).len ≤ 2 ^ 21 := by
    simp only [jIncPart, jsoPex, RtPart.len, RtPart.oBX, RtPart.oX, RtPart.oBH, RtPart.oH, RtPart.oBA, RtPart.oA]
    norm_num
  exact ⟨h1, h2, h3, jsoPfI_valid 1 0 jsoPex Nat.one_pos h1 h2 h3⟩

/-- The all-zero part. -/
def jsoP0 : RtPart := ⟨3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **`jso_rtTr_I`'s premise is inhabited**: the operations of the empty data's steps (`RtData.nil`) at the all-zero
part, with an empty header, run the profile (`JsoRdOk` at `hl = 0`) for every `Lq ≥ 64`. -/
theorem jso_rdok_fix (Lq : ℕ) (hLq : 64 ≤ Lq) :
    JsoRdOk Lq 0 0 jsoP0 (stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) RtData.nil := by
  have hpd : RtPartOk Lq (jIncPart jsoP0) RtData.nil := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    have h64 : ∀ op ∈ stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil), op.len ≤ 64 := by
      simp [jIncPart, jsoP0, rtPartStps, RtData.nil, mStps, mPre, pcsStps, pcsPre, vecStps, stpsOps, opsStps,
        Stp.ops, Op.len, Block.labMaskQ, Block.labMaskProx, Block.labPcsProx]
    exact fun op h => (h64 op h).trans hLq
  refine ⟨⟨rfl, rfl, fun op h => by simp at h, List.Forall₂.cons hpd List.Forall₂.nil⟩, ?_⟩
  rw [List.drop_zero, List.take_of_length_le (le_of_eq (jso_part_len Lq jsoP0 RtData.nil hpd))]

/-- The component's non-vacuity (gate convention): at every `Lq ≥ 64` the reader's premise `JsoRdOk` holds at the
empty data (`jso_rdok_fix`), and the profile's validity premises hold at a concrete part and give a valid profile
(`jso_pex_valid`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 64 ≤ Lq
  honestAccepts Lq := JsoRdOk Lq 0 0 jsoP0 (stpsOps (rtPartStps (jIncPart jsoP0) RtData.nil)) RtData.nil
    ∧ (jsoPfI 1 0 jsoPex).Valid

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(64 : ℕ), (le_rfl : 64 ≤ 64), jso_rdok_fix 64 le_rfl, jso_pex_valid.2.2.2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
