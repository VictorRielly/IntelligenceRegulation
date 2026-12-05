/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece O2b (OUT-C, work-order step 7 (e), the transcript
half): **a stage's opening facts on a transcript follow from the same facts on any longer trace of the same
operations.**

OUT-C's stage prover `jcsRepO` and its twin `RepO.jsoRepO` have the same log (`RepO.jso_pvO_log`) and the twin's
operations are the prover's followed by OUT-C's openings (`RepO.jso_repO_ext`). The opening facts `JcsOpenOk` read the
transcript only through the stage's READINGS (`StgRd`) and, for the `H` opening's LogUp sum claim, through the root the
reading's head absorbs; both are unchanged when operations within `L` bytes are appended. So the facts on the twin's
transcript give them on the stage prover's: the event at the stage prover lies inside the event at the twin.

* `jsoOpOf`, **`jso_opTrace_ops`**, **`jso_opTrace_inj`**: a trace determines its operations;
* **`jso_rd_ext`**: a reading of a stage at the trace of `ops` is a reading at the trace of `ops ++ extra` (`extra`
  within `L` bytes); `jso_absAt_ext`: the absorbs before the end are unchanged;
* **`jso_openOk_ext`**: `JcsOpenOk` at the longer trace gives it at the shorter one; **`jso_outOk_ext`**: OUT-C's facts
  `JcsOpenOutOk` likewise.

No new premise: `extra`'s fit within `L` bytes is the readings' own condition on the operations after the slots.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a trace tells an absorb from a squeeze (`jso_trace_sep`, from
`jso_opTrace_inj`), and OUT-C's facts hold at the empty transcript, where there is no reading (`jso_outOk_nil`, the stage
lane's `jcsoe_noRd`), so `jso_outOk_ext`'s premise is inhabited at `ops = extra = []`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.TrO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenOk JcsOpenOutOk jcsoe_noRd)

/-! ## 1. A trace determines its operations -/

/-- The operation a trace item records. -/
def jsoOpOf : TItem → Op
  | .absorb l x => .absorb l x
  | .squeeze _ => .squeeze

/-- **The operations of a trace are read off its items.** -/
theorem jso_opTrace_ops (H : HIn → Dig) : ∀ (t : Tr) (ops : List Op),
    (opTrace H t ops).map (fun e => jsoOpOf e.1) = ops
  | _, [] => rfl
  | t, .absorb l x :: ops => by
    simp only [opTrace, List.map_cons]
    exact congrArg (List.cons _) (jso_opTrace_ops H _ ops)
  | t, .squeeze :: ops => by
    simp only [opTrace, List.map_cons]
    exact congrArg (List.cons _) (jso_opTrace_ops H _ ops)

/-- **Equal traces from the same transcript have equal operations.** -/
theorem jso_opTrace_inj (H : HIn → Dig) (t : Tr) (a b : List Op) (h : opTrace H t a = opTrace H t b) : a = b := by
  rw [← jso_opTrace_ops H t a, h, jso_opTrace_ops]

/-! ## 2. Readings and absorbs survive appended operations -/

section Ext

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **A reading at the trace of `ops` is a reading at the trace of `ops ++ extra`**, `extra` within `L` bytes. -/
theorem jso_rd_ext (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (G : QB L → Dig) (ops extra : List Op) (hx : ∀ op ∈ extra, op.len ≤ L)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (h : StgRd key domain L Pof m hdrLen bgaOf G (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ops) hdr core
      ch rs) :
    StgRd key domain L Pof m hdrLen bgaOf G (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops ++ extra)) hdr
      core ch rs := by
  obtain ⟨h1, h2, h3, h4, h5, T, hT, hτ⟩ := h
  have e := jso_opTrace_inj _ _ _ _ hτ
  refine ⟨h1, h2, h3, h4, h5, T ++ extra, fun op hop => ?_, ?_⟩
  · rcases List.mem_append.mp hop with h | h
    · exact hT op h
    · exact hx op h
  · rw [e]
    simp only [List.append_assoc]

/-- An absorb before the end of a trace is unchanged by appended operations. -/
theorem jso_absAt_ext (H : HIn → Dig) (t : Tr) (ops extra : List Op) (i : ℕ) (hi : i < ops.length) :
    Block.absAt (opTrace H t (ops ++ extra)) i = Block.absAt (opTrace H t ops) i := by
  have hi' : i < (opTrace H t ops).length := by rw [Block.opTrace_length]; exact hi
  unfold Block.absAt
  rw [Block.opTrace_append, List.getElem?_append_left hi']

/-- A reading's trace holds the header and the head, so it is longer than the `H` root's position. -/
theorem jso_rd_len (key : Option Dig) (domain : List UInt8) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (G : QB L → Dig) (ops : List Op)
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (h : StgRd key domain L Pof m hdrLen bgaOf G (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ops) hdr core
      ch rs) :
    hdrLen + 4 + m < ops.length := by
  obtain ⟨h1, -, -, -, -, T, -, hτ⟩ := h
  have e := congrArg List.length hτ
  rw [Block.opTrace_length, Block.opTrace_length] at e
  simp only [List.length_append, StageFS.stageRootOps_length] at e
  omega

/-- **`JcsOpenOk` at the trace of `ops ++ extra` gives it at the trace of `ops`** (`extra` within `L` bytes). -/
theorem jso_openOk_ext (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (Pof : List Fp2 → Block.BlockParams) (m hdrLen : ℕ)
    (bgaOf : List Fp2 → Fp2 × Fp2 × Fp2) (lc h Q e rA rH S : ℕ) (lsc : Block.ZClaim) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (ops extra : List Op) (hx : ∀ op ∈ extra, op.len ≤ L)
    (hok : JcsOpenOk U tag h64 key domain absOf Pof m hdrLen bgaOf lc h Q e rA rH S lsc G Lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops ++ extra))) :
    JcsOpenOk U tag h64 key domain absOf Pof m hdrLen bgaOf lc h Q e rA rH S lsc G Lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ops) := by
  obtain ⟨hAH, hM, hLs⟩ := hok
  refine ⟨fun hdr core ch rs hrd => hAH hdr core ch rs (jso_rd_ext key domain Pof m hdrLen bgaOf G ops extra hx hdr
      core ch rs hrd),
    fun hdr core ch rs hrd => hM hdr core ch rs (jso_rd_ext key domain Pof m hdrLen bgaOf G ops extra hx hdr core ch rs
      hrd), fun hdr core ch rs hrd => ?_⟩
  have h1 := hLs hdr core ch rs (jso_rd_ext key domain Pof m hdrLen bgaOf G ops extra hx hdr core ch rs hrd)
  have hab := jso_absAt_ext (liftH G) (Tr.newKeyed (liftH G) domain key) ops extra (hdrLen + 4 + m)
    (jso_rd_len key domain Pof m hdrLen bgaOf G ops hdr core ch rs hrd)
  simp only [stgCsv, stgVw, stgCuts, hab] at h1 ⊢
  exact h1

/-- **OUT-C's opening facts at the trace of `ops ++ extra` give them at the trace of `ops`.** -/
theorem jso_outOk_ext (U : K) (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) (ops extra : List Op)
    (hx : ∀ op ∈ extra, op.len ≤ L)
    (hok : JcsOpenOutOk U tag h64 key domain hs hL Vo hdrLen lc h Q e rA rH S G Lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (ops ++ extra))) :
    JcsOpenOutOk U tag h64 key domain hs hL Vo hdrLen lc h Q e rA rH S G Lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) ops) :=
  jso_openOk_ext U tag h64 key domain _ _ _ _ _ lc h Q e rA rH S _ G Lg ops extra hx hok

end Ext

/-! ## 3. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): a trace tells an absorb from a squeeze (`jso_opTrace_inj` at two
distinct one-operation lists, so its premise is refutable there), and at `ops = extra = []` OUT-C's facts hold at the
empty transcript (`jso_outOk_nil`), so `jso_outOk_ext`'s premise is inhabited. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := (HIn → Dig) × Tr
  premises x := opTrace x.1 x.2 [Op.squeeze] ≠ opTrace x.1 x.2 [Op.absorb [] []]
  honestAccepts _ := ∀ (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vo : OutcV) (G : QB 64 → Dig),
    JcsOpenOutOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vo 0 0 0 0 0 0 0 0 G []
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain none) ([] ++ []))

/-- OUT-C's facts hold at the empty transcript (no reading there, the stage lane's `jcsoe_noRd`). -/
theorem jso_outOk_nil (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ 64) (Vo : OutcV) (G : QB 64 → Dig) :
    JcsOpenOutOk (0 : GF) MTag.legacy le_rfl none domain hs hL Vo 0 0 0 0 0 0 0 0 G []
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain none) ([] ++ [])) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hdr core ch rs hrd <;> exact absurd hrd (jcsoe_noRd none domain _ _ _ _ G hdr core ch rs)

/-- A trace tells an absorb from a squeeze. -/
theorem jso_trace_sep (H : HIn → Dig) (t : Tr) : opTrace H t [Op.squeeze] ≠ opTrace H t [Op.absorb [] []] := by
  intro h
  have e := jso_opTrace_inj H t _ _ h
  simp at e

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(fun _ => zeroDig, Tr.newKeyed (fun _ => zeroDig) [] none),
    jso_trace_sep (fun _ => zeroDig) (Tr.newKeyed (fun _ => zeroDig) [] none),
    fun domain hs hL Vo G => jso_outOk_nil domain hs hL Vo G⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.TrO
