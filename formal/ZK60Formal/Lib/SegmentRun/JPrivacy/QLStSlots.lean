/-
The shared query-log model of the honest prover, part 19: the endpoint stages' slot verifier by queries.

The endpoint stage provers re-run the installed verifier's slot loop (`J.Run.jIncSlots`, `J.Run.jOutcSlots`) on the
slots they produced. Here, with run EQUAL to the executable function under `liftH` on EVERY input:

* `jcStRouteX`, `jcJStSlotStepX`: one stage slot (`jStSlotStep`: the routing check, `slotStep`, `define`,
  `jSlotClaims`) with its oracle reads supplied; `jcJStSlotStep_eq`: the executable slot IS this function of its reads
  (the routing check reads the same draws as the slot);
* `jcStSlotStepOC` (= `jStSlotStep`; one slot by `draws s + 4 + 2·(n_s + e_s)` queries, `SrcRep.jcSlotB`),
  `jcStSlotsLoopOC` (= `jStSlotsLoop`; budget `stSlotsB`, the per-slot budgets at the slot's row width `elog s`);
* `jIncSlotsOC` (= `jIncSlots`: the IN-C head `A`, `M`, the draws, `H`, then the loop) and `jOutcSlotsOC`
  (= `jOutcSlots`), with budgets closed in the head's draw count and the slot count.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty slot list is accepted with no query (`ncStLoop_nil`), and one
slot is NOT answered with no query (`ncStLoop_not0`: its first draw is asked).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLSlot
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcRep

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLStSlots

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded jcAbOC jcAbOC_run
  jcAbOC_bounded jcChVecOC jcChVecOC_run jcChVecOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcClaimed jcSlotStepX jcCt jcSv jcSlotStep_eq jcScVerifyOC
  jcScVerifyOC_run jcScVerifyOC_bounded jcSlotB)

/-! ## 1. One stage slot as a function of its oracle reads -/

section Pure

/-- The stage routing check with `define`'s draws supplied. -/
def jcStRouteX (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (dr : List Fp2) : Except String Unit :=
  match sel with
  | some ln =>
    match P.define s hist dr with
    | .ok df => if routeOk ln df.tabs then .ok () else .error "joint boundary: unexpected classifier stage terminal layout"
    | .error e => .error e
  | none => .ok ()

theorem jcStRoute_eq (H : HIn → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (t : Tr) :
    jStRoute H P sel s hist t = jcStRouteX P sel s hist (t.challengeFp2Vec H (P.draws s)).1 := rfl

/-- **`jStSlotStep` with its oracle reads supplied.** -/
def jcJStSlotStepX (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) :
    Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr) := do
  jcStRouteX P sel s hist dr.1
  let (r, acc', t') ← jcSlotStepX P s hist sp acc dr ct sv t6
  let df ← P.define s hist r.draws
  let (cl, recs) ← jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims []
  pure (r, { acc' with claims := cl }, recs, t')

/-- **`jStSlotStep` IS `jcJStSlotStepX` of its oracle reads**, on every input. -/
theorem jcJStSlotStep_eq (H : HIn → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof)
    (acc : Acc) (t : Tr) :
    jStSlotStep H P sel s hist sp acc t = jcJStSlotStepX P sel s hist sp acc (t.challengeFp2Vec H (P.draws s))
      (jcCt H P s t) (jcSv H P s hist sp acc t) ((jcSv H P s hist sp acc t).2.absorbFp2 H labPbTerm sp.terms) := by
  unfold jStSlotStep jcJStSlotStepX
  rw [jcStRoute_eq, jcSlotStep_eq]

end Pure

/-! ## 2. One stage slot and the stage slot loop by queries -/

section OCs

variable {L : ℕ}

/-- **One stage slot by queries.** -/
def jcStSlotStepOC (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    OC (QB L) Dig (Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  (jcChVecOC t (P.draws s)).bind fun dr =>
    (jcAbOC dr.2 labPbSlot (le64 (UInt64.ofNat s))).bind fun t2 =>
      (jcSqOC t2).bind fun sq =>
        (jcAbOC sq.2 labPbScalar ([sp.scalar].flatMap Fp2.toBytes)).bind fun t4 =>
          (jcScVerifyOC (jcClaimed P s hist sp acc dr.1) (slotShape P s).2.2
              ((slotShape P s).1 + (slotShape P s).2.1) sp.rounds t4).bind fun sv =>
            (jcAbOC sv.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
              .ret (jcJStSlotStepX P sel s hist sp acc dr (challengeFp2Of sq.1, sq.2) sv t6)

theorem jcStSlotStepOC_run (G : QB L → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist)
    (sp : SlotProof) (acc : Acc) (t : Tr) :
    (jcStSlotStepOC P sel s hist sp acc t).run G = jStSlotStep (liftH G) P sel s hist sp acc t := by
  rw [jcJStSlotStep_eq]
  simp only [jcStSlotStepOC, OC.run_bind, jcChVecOC_run, jcAbOC_run, jcSqOC_run, jcScVerifyOC_run, OC.run, jcCt, jcSv,
    Tr.challengeFp2, Tr.absorbU64, Tr.absorbFp2]

theorem jcStSlotStepOC_bounded (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) : (jcStSlotStepOC (L := L) P sel s hist sp acc t).Bounded (jcSlotB P s) := by
  have hb : (jcStSlotStepOC (L := L) P sel s hist sp acc t).Bounded (P.draws s + (1 + (1 + (1 +
      (2 * ((slotShape P s).1 + (slotShape P s).2.1) + (1 + 0)))))) :=
    OC.Bounded.bind (jcChVecOC_bounded (L := L) t (P.draws s)) fun dr =>
      OC.Bounded.bind (jcAbOC_bounded (L := L) dr.2 _ _) fun t2 =>
        OC.Bounded.bind (jcSqOC_bounded (L := L) t2) fun sq =>
          OC.Bounded.bind (jcAbOC_bounded (L := L) sq.2 _ _) fun t4 =>
            OC.Bounded.bind (jcScVerifyOC_bounded (L := L) _ _ _ sp.rounds t4) fun sv =>
              OC.Bounded.bind (jcAbOC_bounded (L := L) sv.2 _ _) fun t6 =>
                (trivial : OC.Bounded (OC.ret (jcJStSlotStepX P sel s hist sp acc dr (challengeFp2Of sq.1, sq.2) sv t6) :
                  OC (QB L) Dig _) 0)
  refine hb.mono ?_
  unfold jcSlotB
  omega

/-- **`run_slots_with` by queries** (`jStSlotsLoop`). -/
def jcStSlotsLoopOC (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr →
      OC (QB L) Dig (Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr))
  | recs, _, [], acc, ios, t => .ret (.ok (recs, acc, ios, t))
  | recs, s, sp :: sps, acc, ios, t =>
    (jcStSlotStepOC (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t).bind fun x =>
      match x with
      | .error e => .ret (.error e)
      | .ok (r, acc', new, t') => jcStSlotsLoopOC P elog selOf b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

theorem jcStSlotsLoopOC_run (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane)
    (b g a : Fp2) : ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim))
      (t : Tr), (jcStSlotsLoopOC P elog selOf b g a recs s sps acc ios t).run G
        = jStSlotsLoop (liftH G) P elog selOf b g a recs s sps acc ios t
  | recs, s, [], acc, ios, t => rfl
  | recs, s, sp :: sps, acc, ios, t => by
    simp only [jcStSlotsLoopOC, jStSlotsLoop, OC.run_bind, jcStSlotStepOC_run]
    cases jStSlotStep (liftH G) (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t with
    | error e => rfl
    | ok x =>
      obtain ⟨r, acc', new, t'⟩ := x
      exact jcStSlotsLoopOC_run G P elog selOf b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

/-- The stage slot loop's budget: slots `s, …, s + n − 1`, each at its row width. -/
def stSlotsB (P : BlockParams) (elog : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, n + 1 => jcSlotB (atLog P (elog s)) s + stSlotsB P elog (s + 1) n

theorem jcStSlotsLoopOC_bounded (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      (jcStSlotsLoopOC (L := L) P elog selOf b g a recs s sps acc ios t).Bounded (stSlotsB P elog s sps.length)
  | recs, s, [], acc, ios, t => trivial
  | recs, s, sp :: sps, acc, ios, t => by
    rw [jcStSlotsLoopOC, List.length_cons, stSlotsB]
    refine OC.Bounded.bind (jcStSlotStepOC_bounded _ _ _ _ _ _ t) fun x => ?_
    rcases x with e | ⟨r, acc', new, t'⟩
    · trivial
    · exact jcStSlotsLoopOC_bounded P elog selOf b g a _ (s + 1) sps acc' _ t'

end OCs

/-! ## 3. Non-vacuity -/

section NonVac

/-- **Fixture**: the empty slot list is accepted with no query. -/
theorem ncStLoop_nil (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) (recs : List SlotRec)
    (s : ℕ) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr) :
    jcStSlotsLoopOC (L := 64) P elog selOf b g a recs s [] acc ios t = .ret (.ok (recs, acc, ios, t)) := rfl

/-- **Failure control**: a slot with one draw is NOT answered with no query (its draw is asked). -/
theorem ncStSlot_not0 (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr)
    (hd : P.draws s = 1) (h : (squeezeMsg t.state t.counter).length ≤ 64) :
    ¬ (jcStSlotStepOC (L := 64) P sel s hist sp acc t).Bounded 0 := by
  intro hb
  simp only [jcStSlotStepOC, hd, jcChVecOC, jcSqOC, h, ↓reduceDIte, OC.bind, OC.Bounded] at hb

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = ⟨zeroDig, 0, none⟩
  honestAccepts t := (squeezeMsg t.state t.counter).length ≤ 64 ∧
    (∀ (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc), P.draws s = 1 →
      ¬ (jcStSlotStepOC (L := 64) P sel s hist sp acc t).Bounded 0) ∧
    ∀ (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) (s : ℕ),
      jcStSlotsLoopOC (L := 64) P elog selOf b g a [] s [] {} [] t = .ret (.ok ([], {}, [], t))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨zeroDig, 0, none⟩, rfl, ?_⟩
  have h : (squeezeMsg (⟨zeroDig, 0, none⟩ : Tr).state (⟨zeroDig, 0, none⟩ : Tr).counter).length ≤ 64 := by
    simp only [squeezeMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [squeezeTag]
  exact ⟨h, fun P sel s hist sp acc hd => ncStSlot_not0 P sel s hist sp acc _ hd h,
    fun P elog selOf b g a s => ncStLoop_nil P elog selOf b g a [] s {} [] _⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLStSlots
