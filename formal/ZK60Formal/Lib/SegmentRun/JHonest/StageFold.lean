/-
J8's honest stage loop: the slot generator, accumulated claims and
transcript follow the same phase order as J's verifier on success.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.StageSlot

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestClassify ZK60.J ZK60.J.Run
open ZK60.Circuit (gP GF)

section HonestStageLoop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane)

/-- Ordered honest slots at the deployed per-slot widths, producing the
proof list and keeping all of the J claim records and ending state. -/
def jStSlotsProve (D : SlotData P) (b g a : Fp2) :
    ℕ → List SlotRec → ℕ → Acc → List (Lane × TermClaim) → Tr →
      Except Unit (List SlotProof × List SlotRec × Acc × List (Lane × TermClaim) × Tr)
  | 0, recs, _, acc, ios, t => .ok ([], recs, acc, ios, t)
  | m + 1, recs, s, acc, ios, t =>
    match jStSlotProve H (atLog P (elog s)) (sdAt D (elog s)) (selOf s) s (histOf b g a recs) acc t with
    | .error e => .error e
    | .ok (sp, r, acc', new, t') =>
      match jStSlotsProve D b g a m (recs ++ [r]) (s + 1) acc' (ios ++ new) t' with
      | .error e => .error e
      | .ok (sps, recs', acc'', ios', t'') => .ok (sp :: sps, recs', acc'', ios', t'')

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- The local arithmetic obligation at each reached successful producer
edge. Its continuation uses J's routed accumulator, not the legacy one. -/
def JStSlotsSum (D : SlotData P) (b g a : Fp2) :
    ℕ → List SlotRec → ℕ → Acc → List (Lane × TermClaim) → Tr → Prop
  | 0, _, _, _, _, _ => True
  | m + 1, recs, s, acc, ios, t =>
    (∀ df, P.define s (histOf b g a recs) (t.challengeFp2Vec H (P.draws s)).1 = .ok df →
      SlotSum (atLog P (elog s)) U (sdAt D (elog s)) s (histOf b g a recs) acc df
        (slotC H (atLog P (elog s)) s t))
    ∧ ∀ sp r acc' new t',
      jStSlotProve H (atLog P (elog s)) (sdAt D (elog s)) (selOf s) s (histOf b g a recs) acc t =
        .ok (sp, r, acc', new, t') →
      JStSlotsSum D b g a m (recs ++ [r]) (s + 1) acc' (ios ++ new) t'

variable (hU : U ^ 2 = algebraMap GF K 7)
include hU

/-- The installed verifier's list fold accepts the honest generated slots
and returns their exact record list, accumulator, census inputs and transcript. -/
theorem jStSlotsLoop_of_prove (D : SlotData P) (b g a : Fp2)
    (hdeg : ∀ s, s < P.geom.slots.length →
      1 ≤ slotD (atLog P (elog s)) s ∧ slotD (atLog P (elog s)) s < gP) :
    ∀ (m : ℕ) (recs : List SlotRec) (s : ℕ) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (sps : List SlotProof) (recs' : List SlotRec) (acc' : Acc) (ios' : List (Lane × TermClaim)) (t' : Tr),
      s + m ≤ P.geom.slots.length → JStSlotsSum H P elog selOf U D b g a m recs s acc ios t →
      jStSlotsProve H P elog selOf D b g a m recs s acc ios t = .ok (sps, recs', acc', ios', t') →
      jStSlotsLoop H P elog selOf b g a recs s sps acc ios t = .ok (recs', acc', ios', t')
  | 0, recs, s, acc, ios, t, sps, recs', acc', ios', t', _, _, hp => by
    simp only [jStSlotsProve, Except.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
    rfl
  | m + 1, recs, s, acc, ios, t, sps, recs', acc', ios', t', hm, hS, hp => by
    obtain ⟨hs, htail⟩ := hS
    simp only [jStSlotsProve] at hp
    split at hp
    · cases hp
    · rename_i sp r a₁ found t₁ hslot
      split at hp
      · cases hp
      · rename_i sps₁ recs₁ a₂ ios₁ t₂ hrest
        have hstep := jStSlotStep_of_prove H (atLog P (elog s)) U hU (sdAt D (elog s)) (selOf s)
          s (histOf b g a recs) acc t sp r a₁ found t₁ (hdeg s (by omega)).1 (hdeg s (by omega)).2 hs hslot
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
        simp only [jStSlotsLoop, hstep]
        exact jStSlotsLoop_of_prove D b g a hdeg m (recs ++ [r]) (s + 1) a₁ (ios ++ found) t₁
          sps₁ recs₁ a₂ ios₁ t₂ (by omega) (htail sp r a₁ found t₁ hslot) hrest

end HonestStageLoop

namespace StageFold

open StageSlot (fixtureParams fixtureHash fixtureStart fixtureData fixtureRecord)

private def fixtureRead (lane : Lane) : Option (ℕ × List (Lane × TermClaim)) :=
  match jStSlotsProve fixtureHash fixtureParams (fun _ => 0) (fun _ => some lane) fixtureData
      Fp2.zero Fp2.zero Fp2.zero 1 [] 0 {} [] fixtureStart with
  | .error _ => none
  | .ok (sps, _, _, found, _) =>
    match jStSlotsLoop fixtureHash fixtureParams (fun _ => 0) (fun _ => some lane)
        Fp2.zero Fp2.zero Fp2.zero [] 0 sps {} [] fixtureStart with
    | .error _ => none
    | .ok (_, _, actual, _) => if actual = found then some (sps.length, actual) else none

set_option maxRecDepth 4096 in
theorem fixture_accepts_output : fixtureRead .output = some (1, [(.output, fixtureRecord)]) := by decide

theorem fixture_refuses_wrong_lane : fixtureRead .input = none := by decide

/-- A real iteration, its actual verifier replay, and the record emitted
by the nonempty one-slot diagnostic stage. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Lane
  premises lane := lane = .output
  honestAccepts lane := fixtureRead lane = some (1, [(.output, fixtureRecord)])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨.output, rfl, fixture_accepts_output⟩

end StageFold

/-! ## The actual endpoint heads, before openings -/

/-- A and M are fixed before the head; the H witness can use its
challenges. There is no per-stage B root in the J endpoint head. -/
structure EndpointSlotRoots where
  a : Dig
  m : Dig
  h : List Fp2 → Dig

structure EndpointSlotHead where
  a : Dig
  m : Dig
  h : Dig
  draws : List Fp2
  beforeSlots : Tr

/-- A projection for the slot-only verifier, which reads none of the
openings. It is not a frame or an honest stage result. -/
def EndpointSlotHead.slotCore (head : EndpointSlotHead) (sp : List SlotProof) : Core :=
  ⟨head.a, head.h, head.m, sp, ⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩⟩

abbrev EndpointSlotsRun := List SlotProof × List SlotRec × Acc × List (Lane × TermClaim) × Tr

section IncStageHead

variable (H : HIn → Dig) (V : IncV)

/-- IN-C's head uses the J stage tag and public embedding digest before
the A and M roots. The slots run after H, on the resulting context. -/
def jIncSlotHead (roots : EndpointSlotRoots) (t : Tr) : EndpointSlotHead :=
  let frame := jIncFrame H V t
  let skim : EndpointSlotHead := ⟨roots.a, roots.m, roots.a, [], frame⟩
  let ch := (V.headCh H (skim.slotCore []) frame).1
  let head : EndpointSlotHead := ⟨roots.a, roots.m, roots.h ch, ch, frame⟩
  { head with beforeSlots := V.slotT H (head.slotCore []) frame }

abbrev jIncSlotParams (head : EndpointSlotHead) : BlockParams := V.bp (incCtx V.pub head.draws)

/-- The honest IN-C slot phase. A head collision refuses before it can
generate slots. The installed endpoint openings are a later phase. -/
def jIncSlotProve (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → SlotData (V.bp (incCtx V.pub ch))) (t : Tr) : Except Unit EndpointSlotsRun :=
  let head := jIncSlotHead H V roots t
  if incAlphaBad (incCtx V.pub head.draws) then .error () else
    jStSlotsProve H (jIncSlotParams V head) (incElog V.pub V.geo.bLogN) jIncSel (D head.draws)
      Fp2.zero Fp2.zero Fp2.zero V.lay.ns [] 0 {} [] head.beforeSlots

variable {K : Type} [Field K] [Algebra GF K] (U : K)

theorem jIncSlots_of_prove (hU : U ^ 2 = algebraMap GF K 7) (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → SlotData (V.bp (incCtx V.pub ch))) (t : Tr) (r : EndpointSlotsRun)
    (hns : V.lay.ns ≤ (jIncSlotParams V (jIncSlotHead H V roots t)).geom.slots.length)
    (hdeg : ∀ s, s < (jIncSlotParams V (jIncSlotHead H V roots t)).geom.slots.length →
      1 ≤ slotD (atLog (jIncSlotParams V (jIncSlotHead H V roots t)) (incElog V.pub V.geo.bLogN s)) s ∧
      slotD (atLog (jIncSlotParams V (jIncSlotHead H V roots t)) (incElog V.pub V.geo.bLogN s)) s < gP)
    (hs : JStSlotsSum H (jIncSlotParams V (jIncSlotHead H V roots t)) (incElog V.pub V.geo.bLogN) jIncSel U
      (D (jIncSlotHead H V roots t).draws) Fp2.zero Fp2.zero Fp2.zero V.lay.ns [] 0 {} []
      (jIncSlotHead H V roots t).beforeSlots)
    (hp : jIncSlotProve H V roots D t = .ok r) :
    jIncSlots H V ((jIncSlotHead H V roots t).slotCore r.1) (jIncFrame H V t) = .ok r.2 := by
  simp only [jIncSlotProve] at hp
  split at hp
  · cases hp
  · exact jStSlotsLoop_of_prove H (jIncSlotParams V (jIncSlotHead H V roots t)) (incElog V.pub V.geo.bLogN)
      jIncSel U hU (D (jIncSlotHead H V roots t).draws) Fp2.zero Fp2.zero Fp2.zero hdeg
      V.lay.ns [] 0 {} [] (jIncSlotHead H V roots t).beforeSlots r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (by simpa using hns) hs hp

end IncStageHead

section OutcStageHead

variable (H : HIn → Dig) (V : OutcV)

/-- OUT-C's stage head has γ and α at one row width. This does not
absorb the final J opening or the trailer before the endpoint slots. -/
def jOutcSlotHead (roots : EndpointSlotRoots) (t : Tr) : EndpointSlotHead :=
  let ch := ((absorbRoot H (V.frame H t) labA roots.a V.bp.aRows V.bp.logCols).absorb H labM roots.m.toList).challengeFp2Vec
    H 2
  let rootH := roots.h ch.1
  ⟨roots.a, roots.m, rootH, ch.1, absorbRoot H ch.2 labH rootH V.bp.hRows V.bp.logCols⟩

def jOutcSlotProve (roots : EndpointSlotRoots) (D : SlotData V.bp) (t : Tr) : Except Unit EndpointSlotsRun :=
  let head := jOutcSlotHead H V roots t
  let bga := OutcV.bga head.draws
  if outcAlphaBad head.draws then .error () else
    jStSlotsProve H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D bga.1 bga.2.1 bga.2.2
      V.lay.ns [] 0 {} [] head.beforeSlots

variable {K : Type} [Field K] [Algebra GF K] (U : K)

theorem jOutcSlots_of_prove (hU : U ^ 2 = algebraMap GF K 7) (roots : EndpointSlotRoots)
    (D : SlotData V.bp) (t : Tr) (r : EndpointSlotsRun)
    (hns : V.lay.ns ≤ V.bp.geom.slots.length)
    (hdeg : ∀ s, s < V.bp.geom.slots.length →
      1 ≤ slotD (atLog V.bp V.bp.endpointLogN) s ∧ slotD (atLog V.bp V.bp.endpointLogN) s < gP)
    (hs : let head := jOutcSlotHead H V roots t
      let bga := OutcV.bga head.draws
      JStSlotsSum H V.bp (fun _ => V.bp.endpointLogN) jOutcSel U D bga.1 bga.2.1 bga.2.2
        V.lay.ns [] 0 {} [] head.beforeSlots)
    (hp : jOutcSlotProve H V roots D t = .ok r) :
    jOutcSlots H V ((jOutcSlotHead H V roots t).slotCore r.1) (V.frame H t) =
      .ok ((jOutcSlotHead H V roots t).draws, r.2) := by
  simp only [jOutcSlotProve] at hp
  split at hp
  · cases hp
  · let head := jOutcSlotHead H V roots t
    let bga := OutcV.bga head.draws
    have hloop := jStSlotsLoop_of_prove H V.bp (fun _ => V.bp.endpointLogN) jOutcSel U hU D
      bga.1 bga.2.1 bga.2.2 hdeg V.lay.ns [] 0 {} [] head.beforeSlots r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (by simpa using hns) hs hp
    change (match jStSlotsLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel bga.1 bga.2.1 bga.2.2
        [] 0 r.1 {} [] head.beforeSlots with
      | .ok out => Except.ok (head.draws, out)
      | .error e => Except.error e) = Except.ok (head.draws, r.2)
    rw [hloop]

end OutcStageHead

end ZK60.Lib.SegmentRun.JHonest
