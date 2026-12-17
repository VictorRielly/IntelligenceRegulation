/-
The shared query-log model of the honest prover, part 31: the IN-C and OUT-C stage budgets.

* `loopB_bp`, `stSlotsB_bp`: the IN-C slot budgets do not read the head's context (only the slot relation does), so
  the budget is closed although the context is drawn;
* `checkTokenEpOC_bounded` and `checkTokenEpOC_one` (an accepted token schedule has exactly one claim);
* `openB_mono` (the opening phase's budget grows with the tables' row counts);
* **`incStageOC_bounded`** (`incSB`) and **`outcStageOC_bounded`** (`outcSB`): each stage asks at most its budget on
  every input and answer, when the stage tables have at most `nA` (`A`), `nH` (`H`, at every draw) and, for IN-C,
  `nTok` (token) rows.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the token schedule check on two claims refuses with no query
(`ncTok_two`, failure fixture), and the closed IN-C slot budget is the same at two different contexts (`loopB_bp`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOutC
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlockB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLStageB

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (proveLoopOC_bounded loopB)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotsLoopOC_bounded stSlotsB)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (openingChallengesOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenB (openMAHOC_bounded openB pStB pAtB pcsStoredOC_bounded pcsAtOC_bounded')
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (ebind_bounded_dep proveLoopOC_len)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (checkTokenEpOC incStageOC incShape tokShape incHeadOps)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcStageOC outShape outcHeadOps)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC_bounded)

/-! ## 1. Context-free slot budgets, the token check, the opening phase's monotonicity -/

section Parts

variable {L : ℕ}

/-- The slot budgets read only the parameters' draw counts and geometry. -/
theorem jStPB_congr (P P' : BlockParams) (hd : P.draws = P'.draws) (hg : P.geom = P'.geom) (s : ℕ) :
    QLSlot.jStPB P s = QLSlot.jStPB P' s := by
  unfold QLSlot.jStPB QLSlot.slotPB ZK60.HonestClassify.slotN slotShape
  rw [hd, hg]

theorem jcSlotB_congr (P P' : BlockParams) (hd : P.draws = P'.draws) (hg : P.geom = P'.geom) (s : ℕ) :
    ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.jcSlotB P s
      = ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.jcSlotB P' s := by
  unfold ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep.jcSlotB slotShape
  rw [hd, hg]

theorem loopB_congr (P P' : BlockParams) (elog : ℕ → ℕ) (hd : P.draws = P'.draws) (hg : P.geom = P'.geom) :
    ∀ n s, loopB P elog n s = loopB P' elog n s
  | 0, _ => rfl
  | n + 1, s => by
    rw [loopB, loopB, loopB_congr P P' elog hd hg n (s + 1),
      jStPB_congr (atLog P (elog s)) (atLog P' (elog s)) (show P.draws = P'.draws from hd)
        (show P.geom = P'.geom from hg) s]

theorem stSlotsB_congr (P P' : BlockParams) (elog : ℕ → ℕ) (hd : P.draws = P'.draws) (hg : P.geom = P'.geom) :
    ∀ s n, stSlotsB P elog s n = stSlotsB P' elog s n
  | _, 0 => rfl
  | s, n + 1 => by
    rw [stSlotsB, stSlotsB, stSlotsB_congr P P' elog hd hg (s + 1) n,
      jcSlotB_congr (atLog P (elog s)) (atLog P' (elog s)) (show P.draws = P'.draws from hd)
        (show P.geom = P'.geom from hg) s]

theorem bp_draws (V : IncV) (c : IncCtx) : (V.bp c).draws = incDraws V.pub := by
  unfold IncV.bp stageBP
  rfl

theorem bp_geom (V : IncV) (c : IncCtx) : (V.bp c).geom = V.geom := by
  unfold IncV.bp stageBP
  rfl

/-- **The IN-C owned slot budget does not read the head's context.** -/
theorem loopB_bp (V : IncV) (elog : ℕ → ℕ) (c c' : IncCtx) (n s : ℕ) :
    loopB (V.bp c) elog n s = loopB (V.bp c') elog n s :=
  loopB_congr _ _ elog ((bp_draws V c).trans (bp_draws V c').symm) ((bp_geom V c).trans (bp_geom V c').symm) n s

/-- **The IN-C verifier slot budget does not read the head's context.** -/
theorem stSlotsB_bp (V : IncV) (elog : ℕ → ℕ) (c c' : IncCtx) (s n : ℕ) :
    stSlotsB (V.bp c) elog s n = stSlotsB (V.bp c') elog s n :=
  stSlotsB_congr _ _ elog ((bp_draws V c).trans (bp_draws V c').symm) ((bp_geom V c).trans (bp_geom V c').symm) s n

/-- The token schedule check's budget. -/
theorem checkTokenEpOC_bounded (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) :
    (checkTokenEpOC (L := L) cl data n t).Bounded (1 + (data + epMaskRows + 0)) := by
  unfold checkTokenEpOC
  split
  · split
    · split
      · exact openingChallengesOC_bounded [1] _ _ t
      · trivial
    · trivial
  · trivial

/-- `AllRet` of a predicate that holds everywhere. -/
theorem allRet_of {α : Type} {P : α → Prop} (h : ∀ a, P a) (A : OC (QB L) Dig α) : AllRet P A := by
  induction A with
  | ret a => exact h a
  | ask i c ih => exact fun o => ih o

/-- **An accepted token schedule has exactly one claim.** -/
theorem checkTokenEpOC_one (cl : List Block.ZClaim) (data n : ℕ) (t : Tr) :
    AllRet (fun e => ∀ v, e = .ok v → cl.length = 1) (checkTokenEpOC (L := L) cl data n t) := by
  unfold checkTokenEpOC
  split
  · exact allRet_of (fun _ _ _ => rfl) _
  · intro v hv
    cases hv

/-- **The opening phase's budget grows with the tables' row counts.** -/
theorem openB_mono (bd ns Sv : ℕ) (oA oH : OpenGeom) (rA rH rA' rH' cA cH logN lr' q rowsA rowsH : ℕ)
    (hA : rA ≤ rA') (hH : rH ≤ rH') :
    openB bd ns Sv oA oH rA rH cA cH logN lr' q rowsA rowsH ≤ openB bd ns Sv oA oH rA' rH' cA cH logN lr' q rowsA rowsH := by
  unfold openB pStB
  omega

end Parts

/-! ## 2. The IN-C stage's budget -/

section InC

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The IN-C stage's budget**, closed in the configuration and the row counts `nA`, `nH`, `nTok`. -/
def incSB (bd : ℕ) (C : NativeConfig) (nA nH nTok lr' q elr eq : ℕ) : ℕ :=
  (2 ^ (incShape C).depth * bd + 2 ^ (incShape C).depth) + ((2 ^ 12 * bd + 2 ^ 12) + (6 +
    (incHeadDraws C.input.pub + ((2 ^ (incShape C).depth * bd + 2 ^ (incShape C).depth) + (3 +
    ((loopB (C.input.bp (incCtx C.input.pub [])) (incElog C.input.pub C.input.geo.bLogN) C.input.lay.ns 0 + 0) +
    (stSlotsB (C.input.bp (incCtx C.input.pub [])) (incElog C.input.pub C.input.geo.bLogN) 0 C.input.lay.ns +
    (0 + (openB bd C.input.lay.ns 4 (QLInC.geoA C.input) (QLInC.geoH C.input) nA nH (incShape C).checks
      (incShape C).checks C.input.lay.logN lr' q C.input.lay.aRows C.input.lay.hRows +
    ((1 + (C.input.geo.epDataRows + epMaskRows + 0)) + (pStB nTok 1 (tokShape C).checks +
    (pAtB bd C.input.pub.epLogN elr eq C.input.geo.epRows 1 + 0))))))))))))

/-- **The IN-C stage asks at most `incSB` queries**, on every input and answer, when its tables have at most `nA`,
`nH` (at every draw) and `nTok` rows. -/
theorem incStageOC_bounded (C : NativeConfig) (s : NativeSample) (lvTok : List (Array Dig)) (lr' q elr eq : ℕ)
    (nA nH nTok : ℕ) (hA : s.input.a.rows.length ≤ nA) (hH : ∀ ch, (s.input.h ch).rows.length ≤ nH)
    (hT : s.token.rows.length ≤ nTok) (before : WireRun.RunState Committed) :
    (incStageOC lo U hbij C s lvTok lr' q elr eq before).Bounded (incSB lo.bd C nA nH nTok lr' q elr eq) := by
  unfold incStageOC incSB
  refine OC.Bounded.bind (tableTreeOC_bounded lo _ _ _) fun lvA => ?_
  refine OC.Bounded.bind (tableTreeOC_bounded lo _ 12 _) fun lvM => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 6 (by simp [incHeadOps, jIncFrameOps, QLInC.rootAbsOps])) fun t1 => ?_
  refine OC.Bounded.bind (jcChVecOC_bounded _ _) fun p => ?_
  split
  · trivial
  refine OC.Bounded.bind (tableTreeOC_bounded lo _ _ _) fun lvH => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 3 (by simp [QLInC.rootAbsOps])) fun tH => ?_
  refine ebind_bounded_dep (Q := fun sr : List SlotProof × SlotCursor => sr.1.length = C.input.lay.ns)
    (OC.Bounded.mono (OC.Bounded.bind (proveLoopOC_bounded _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
      ret_bounded (I := QB L) (O := Dig) _ 0) (by rw [loopB_bp C.input _ _ (incCtx C.input.pub [])]))
    (allRet_bind (proveLoopOC_len _ _ _ _ _ _ _ _ _ _ _ _) fun e he => by
      rcases e with x | v
      · intro w hw
        cases hw
      · intro w hw
        cases hw
        exact he v rfl) fun sr hsr => ?_
  refine ebind_bounded (OC.Bounded.mono (jcStSlotsLoopOC_bounded _ _ _ _ _ _ _ _ _ _ _ _)
    (by rw [hsr, stSlotsB_bp C.input _ _ (incCtx C.input.pub [])])) fun native => ?_
  refine ebind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun r => ?_
  refine ebind_bounded (OC.Bounded.mono (openMAHOC_bounded lo U hbij _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _) (openB_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA (hH _))) fun opened => ?_
  refine ebind_bounded_dep (Q := fun _ => r.acc.claims.inp.length = 1) (checkTokenEpOC_bounded _ _ _ _)
    (checkTokenEpOC_one _ _ _ _) fun _ h1 => ?_
  refine ebind_bounded (OC.Bounded.mono (pcsStoredOC_bounded _ _ _ _ _ _) (by unfold pStB; rw [h1]; omega))
    fun close => ?_
  refine ebind_bounded (OC.Bounded.mono (pcsAtOC_bounded' lo _ _ _ _ _ _ _ _ _) (by rw [h1])) fun afterToken => ?_
  exact ret_bounded (I := QB L) (O := Dig) _ 0

end InC

/-! ## 3. The OUT-C stage's budget -/

section OutC

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The OUT-C stage's budget**, closed in the configuration and the row counts `nA`, `nH`. -/
def outcSB (bd : ℕ) (C : NativeConfig) (nA nH lr' q : ℕ) : ℕ :=
  (2 ^ (outShape C).depth * bd + 2 ^ (outShape C).depth) + ((2 ^ 12 * bd + 2 ^ 12) + (6 +
    (2 + ((2 ^ (outShape C).depth * bd + 2 ^ (outShape C).depth) + (3 +
    ((loopB C.output.bp (fun _ => C.output.bp.endpointLogN) C.output.lay.ns 0 + 0) +
    ((stSlotsB C.output.bp (fun _ => C.output.bp.endpointLogN) 0 C.output.lay.ns + 0) +
    (0 + (openB bd C.output.lay.ns 8 (QLOutC.geoA C.output) (QLOutC.geoH C.output) nA nH (outShape C).checks
      (outShape C).checks C.output.lay.logN lr' q C.output.lay.aRows C.output.lay.hRows + 0)))))))))

/-- **The OUT-C stage asks at most `outcSB` queries**, on every input and answer, when its tables have at most `nA`
and `nH` (at every draw) rows. -/
theorem outcStageOC_bounded (C : NativeConfig) (s : NativeSample) (lr' q nA nH : ℕ)
    (hA : s.output.a.rows.length ≤ nA) (hH : ∀ ch, (s.output.h ch).rows.length ≤ nH)
    (before : WireRun.RunState Committed) :
    (outcStageOC lo U hbij C s lr' q before).Bounded (outcSB lo.bd C nA nH lr' q) := by
  unfold outcStageOC outcSB
  refine OC.Bounded.bind (tableTreeOC_bounded lo _ _ _) fun lvA => ?_
  refine OC.Bounded.bind (tableTreeOC_bounded lo _ 12 _) fun lvM => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 6 (by simp [outcHeadOps, QLInC.rootAbsOps, QLOutC.outcFrameOps]))
    fun t1 => ?_
  refine OC.Bounded.bind (jcChVecOC_bounded _ _) fun p => ?_
  split
  · trivial
  refine OC.Bounded.bind (tableTreeOC_bounded lo _ _ _) fun lvH => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 3 (by simp [QLInC.rootAbsOps])) fun tH => ?_
  refine ebind_bounded_dep (Q := fun sr : List SlotProof × SlotCursor => sr.1.length = C.output.lay.ns)
    (OC.Bounded.bind (proveLoopOC_bounded _ _ _ _ _ _ _ _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0)
    (allRet_bind (proveLoopOC_len _ _ _ _ _ _ _ _ _ _ _ _) fun e he => by
      rcases e with x | v
      · intro w hw
        cases hw
      · intro w hw
        cases hw
        exact he v rfl) fun sr hsr => ?_
  refine ebind_bounded (OC.Bounded.bind (OC.Bounded.mono (jcStSlotsLoopOC_bounded _ _ _ _ _ _ _ _ _ _ _ _)
    (by rw [hsr])) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0) fun native => ?_
  refine ebind_bounded (ret_bounded (I := QB L) (O := Dig) _ 0) fun r => ?_
  refine ebind_bounded (OC.Bounded.mono (openMAHOC_bounded lo U hbij _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _) (openB_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA (hH _))) fun opened => ?_
  exact ret_bounded (I := QB L) (O := Dig) _ 0

end OutC

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure fixture**: the token schedule check on two claims refuses, with no query. -/
theorem ncTok_two (c : Block.ZClaim) (data n : ℕ) (t : Tr) :
    checkTokenEpOC (L := 64) [c, c] data n t = .ret (.error
      "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)") := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Block.ZClaim
  premises c := c = QLInC.ncTokClaim
  honestAccepts c := (∀ (data n : ℕ) (t : Tr), checkTokenEpOC (L := 64) [c, c] data n t = .ret (.error
      "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)"))
    ∧ ∀ (V : IncV) (elog : ℕ → ℕ) (n s : ℕ),
      loopB (V.bp (incCtx V.pub [])) elog n s = loopB (V.bp (incCtx V.pub [Fp2.zero])) elog n s

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨QLInC.ncTokClaim, rfl, fun data n t => ncTok_two _ data n t,
    fun V elog n s => loopB_bp V elog _ _ n s⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLStageB
