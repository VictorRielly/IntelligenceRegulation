/-
Item 4 of the J8 lane record, the truth of the claims at IN-C and OUT-C: after J's honest loop at the installed slot
data, every `A`, `H` (and IN-C `inp`) claim is `ClaimTrue` on the sample's committed rows (the `ClaimTrue` conjuncts of
`CursorJGC.HonestCursorJG3.hInDet` / `hOutDet`).

* `inQ`, `outQ`: the stage's claim predicate (`ClaimTrue` on the rows each commitment opens; `out`, and OUT-C's `inp`,
  carry no claim, see `IoClaimsJ`).
* `inQ_of`, `outQ_of`: a value equal to the stage's claim reader (`MaskTrueStagesJ.jInAssign` / `jOutAssign`) is
  `ClaimTrue` (`HonestShield.claimTrue_iff_claimSem`).
* **`inc_claimTrue`**, **`outc_claimTrue`**: `ClaimTrueJ.loop_true` at the stages' slot data.
* **`inc_claimTrue_conj`**, **`outc_claimTrue_conj`**: the cursor conjuncts, with the LogUp sum claim appended to the
  `H` list. Premises: the empty start and the sum claim's truth on the sample's `H` rows (a sampler fact, from
  `HonestShield.shdP_inc_logupSumClaim_true` / `shdP_outc_logupSumClaim_true` at the sampler); at OUT-C also that the
  sample's `H` table reads only the first two head draws (a sampler fact: `NativeWiring.outOfWitness`).

Non-vacuity: `inQ` holds at the empty claim lists; failure control: the `out` reader is the constant `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimTrueJ
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueStagesJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.ClaimTrueStagesJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.MaskTrueStagesJ (jInAssign jOutAssign)
open ZK60.Lib.SegmentRun.JHonest.ClaimTrueJ

/-! ## 1. IN-C -/

/-- IN-C's claim predicate at the sample (head draws `ch`). -/
def inQ (s : NativeWiring.NativeSample) (ch : List Fp2) : Cm → Block.ZClaim → Prop
  | .a, z => ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim z)
  | .h, z => ClaimTrue shdP_U (2 ^ 12) 12 (s.input.h ch).rows (toZClaim z)
  | .inp, z => ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim z)
  | .out, _ => True

/-- A value equal to IN-C's reader is `ClaimTrue`. -/
theorem inQ_of (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2) (hist : Hist)
    (cm : Cm) (ps : List Block.ZPart) (v : Fp2)
    (hv : v.toK shdP_U = jInAssign P s ch hist cm ⟨ps, Fp2.zero⟩) : inQ s ch cm ⟨ps, v⟩ := by
  cases cm with
  | a =>
    have e : jInAssign P s ch hist .a ⟨ps, Fp2.zero⟩ = Link.claimSem shdP_U s.input.a.rows.length 12 0
        (tabMat s.input.a.rows.length 12 s.input.a.rows) ⟨ps, v⟩ := rfl
    exact (claimTrue_iff_claimSem shdP_U _ 12 s.input.a.rows rfl ⟨ps, v⟩).mpr (hv.trans e)
  | h =>
    have e : jInAssign P s ch hist .h ⟨ps, Fp2.zero⟩ = Link.claimSem shdP_U (s.input.h ch).rows.length 12 0
        (tabMat (s.input.h ch).rows.length 12 (s.input.h ch).rows) ⟨ps, v⟩ := rfl
    exact (claimTrue_iff_claimSem shdP_U _ 12 (s.input.h ch).rows rfl ⟨ps, v⟩).mpr (hv.trans e)
  | inp =>
    have e : jInAssign P s ch hist .inp ⟨ps, Fp2.zero⟩ = Link.claimSem shdP_U s.token.rows.length 8 0
        (tabMat s.token.rows.length 8 s.token.rows) ⟨ps, v⟩ := rfl
    exact (claimTrue_iff_claimSem shdP_U _ 8 s.token.rows rfl ⟨ps, v⟩).mpr (hv.trans e)
  | out => trivial

/-- **IN-C's claims after the honest loop are true.** -/
theorem inc_claimTrue (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (h0 : AllQ (inQ s ch) cur0.acc.claims)
    (hl : proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot s ch) s.prepared .inC
      b g a 4 0 cur0 = .ok (slots, cur1)) :
    AllQ (inQ s ch) cur1.acc.claims := by
  have hD : (cfgAlgs P).inSlot s ch = csD ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel (jInAssign P s ch)
      (ConcreteSlots.scheduledPlane s.prepared .inC) s.input.m := by
    funext ix pair
    rfl
  rw [hD] at hl
  exact loop_true P.H _ _ jIncSel (jInAssign P s ch) _ s.input.m s.prepared .inC b g a (inQ s ch)
    (fun _ cm ps v hv => inQ_of P s ch _ cm ps v hv) 4 0 cur0 cur1 slots h0 hl

/-- **IN-C's `ClaimTrue` conjuncts**, the LogUp sum claim appended to `H`. -/
theorem inc_claimTrue_conj (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (hc0 : cur0.acc.claims = {})
    (hSum : ClaimTrue shdP_U (2 ^ 12) 12 (s.input.h ch).rows (toZClaim (inInstanceV P).lay.logupSumClaim))
    (hl : proveLoop P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot s ch) s.prepared .inC
      b g a 4 0 cur0 = .ok (slots, cur1)) :
    (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.input.a.rows (toZClaim c)) ∧
    (∀ c ∈ cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12 (s.input.h ch).rows (toZClaim c)) ∧
    (∀ c ∈ cur1.acc.claims.inp, ClaimTrue shdP_U (2 ^ 8) 8 s.token.rows (toZClaim c)) := by
  obtain ⟨ha, hh, hi, -⟩ := inc_claimTrue P s ch b g a cur0 cur1 slots (by rw [hc0]; exact allQ_empty _) hl
  refine ⟨ha, fun c hc => ?_, hi⟩
  rcases List.mem_append.mp hc with h | h
  · exact hh c h
  · rw [List.mem_singleton.mp h]
    exact hSum

/-! ## 2. OUT-C -/

/-- OUT-C's claim predicate at the sample (`H` at `[γ, α]`). -/
def outQ (s : NativeWiring.NativeSample) (g a : Fp2) : Cm → Block.ZClaim → Prop
  | .a, z => ClaimTrue shdP_U (2 ^ 12) 12 s.output.a.rows (toZClaim z)
  | .h, z => ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h [g, a]).rows (toZClaim z)
  | _, _ => True

/-- A value equal to OUT-C's reader at the loop's history is `ClaimTrue`. -/
theorem outQ_of (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (b g a : Fp2)
    (recs : List SlotRec) (cm : Cm) (ps : List Block.ZPart) (v : Fp2)
    (hv : v.toK shdP_U = jOutAssign P s (histOf b g a recs) cm ⟨ps, Fp2.zero⟩) : outQ s g a cm ⟨ps, v⟩ := by
  cases cm with
  | a =>
    have e : jOutAssign P s (histOf b g a recs) .a ⟨ps, Fp2.zero⟩ = Link.claimSem shdP_U s.output.a.rows.length 12
        0 (tabMat s.output.a.rows.length 12 s.output.a.rows) ⟨ps, v⟩ := rfl
    exact (claimTrue_iff_claimSem shdP_U _ 12 s.output.a.rows rfl ⟨ps, v⟩).mpr (hv.trans e)
  | h =>
    have e : jOutAssign P s (histOf b g a recs) .h ⟨ps, Fp2.zero⟩ = Link.claimSem shdP_U
        (s.output.h [g, a]).rows.length 12 0 (tabMat (s.output.h [g, a]).rows.length 12 (s.output.h [g, a]).rows)
        ⟨ps, v⟩ := rfl
    exact (claimTrue_iff_claimSem shdP_U _ 12 (s.output.h [g, a]).rows rfl ⟨ps, v⟩).mpr (hv.trans e)
  | inp => trivial
  | out => trivial

/-- **OUT-C's claims after the honest loop are true.** -/
theorem outc_claimTrue (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (h0 : AllQ (outQ s g a) cur0.acc.claims)
    (hl : proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot s) s.prepared .outC b g a 8 0 cur0 = .ok (slots, cur1)) :
    AllQ (outQ s g a) cur1.acc.claims := by
  have hD : (cfgAlgs P).outSlot s = csD (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      (jOutAssign P s) (ConcreteSlots.scheduledPlane s.prepared .outC) s.output.m := by
    funext ix pair
    rfl
  rw [hD] at hl
  exact loop_true P.H _ _ jOutcSel (jOutAssign P s) _ s.output.m s.prepared .outC b g a (outQ s g a)
    (fun recs cm ps v hv => outQ_of P s b g a recs cm ps v hv) 8 0 cur0 cur1 slots h0 hl

/-- **OUT-C's `ClaimTrue` conjuncts** at the head's draws `ch`, the LogUp sum claim appended to `H`. -/
theorem outc_claimTrue_conj (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (ch : List Fp2)
    (cur0 cur1 : SlotCursor) (slots : List SlotProof) (hc0 : cur0.acc.claims = {})
    (hHt : s.output.h [ch.getD 0 Fp2.zero, ch.getD 1 Fp2.zero] = s.output.h ch)
    (hSum : ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h ch).rows (toZClaim (outInstanceV P).lay.logupSumClaim))
    (hl : proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot s) s.prepared .outC (OutcV.bga ch).1 (OutcV.bga ch).2.1 (OutcV.bga ch).2.2 8 0 cur0 =
        .ok (slots, cur1)) :
    (∀ c ∈ cur1.acc.claims.a, ClaimTrue shdP_U (2 ^ 12) 12 s.output.a.rows (toZClaim c)) ∧
    (∀ c ∈ cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim],
      ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h ch).rows (toZClaim c)) := by
  obtain ⟨ha, hh, -, -⟩ := outc_claimTrue P s _ _ _ cur0 cur1 slots (by rw [hc0]; exact allQ_empty _) hl
  refine ⟨ha, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with h | h
  · have e := hh c h
    change ClaimTrue shdP_U (2 ^ 12) 12 (s.output.h [ch.getD 0 Fp2.zero, ch.getD 1 Fp2.zero]).rows (toZClaim c) at e
    rw [hHt] at e
    exact e
  · rw [List.mem_singleton.mp h]
    exact hSum

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a sample and head draws; `inQ` holds at the empty claim lists (the loop's start), and of
every `out` claim. Failure control: OUT-C's `H` predicate reads the table at the first two draws only, so two draw
lists with the same first two entries give the same predicate. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Fp2
  premises ch := ch = [Fp2.one, Fp2.zero, Fp2.one]
  honestAccepts ch := (∀ s : NativeWiring.NativeSample, AllQ (inQ s ch) {}) ∧
    (∀ s : NativeWiring.NativeSample, ∀ z, inQ s ch .out z) ∧ ch.getD 2 Fp2.zero ≠ ch.getD 1 Fp2.zero

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨fun s => allQ_empty _, fun _ _ => trivial, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.ClaimTrueStagesJ
