/-
The shared query-log model of the honest prover, part 14: the slot prover and the owned slot loop.

At every input, with run EQUAL to the definitional function under `liftH` and a budget fixed by the slot shapes:

* `scProveOC` (`HonestClassify.scProve`, `2n` queries), `scChalOC` (`scChal`, two per round);
* `slotProveOC` (`HonestClassify.slotProve`: the draws, `pb-slot`, the CFS challenge, `pb-scalar`, the sumcheck rounds,
  the challenges re-derived as the definitional prover does, `pb-term`; budget `slotPB`);
* `jStSlotProveOC` (`JHonest.jStSlotProve`: the routing draws, then the slot; budget `jStPB`);
* `ownedSlotOC` (`OwnedSlot.proveOwnedSlot`, hence `proveFromPrepared`), `advanceOC` (`OwnedSchedule.advance`),
  **`proveLoopOC`** (`OwnedSchedule.proveLoop`; budget `loopB`).

The slot data (`SlotData`) is an input: its scalar, round strategy and terminal words are pure functions of the
challenges, so every hash the slot prover evaluates is a transcript operation asked here. The block and endpoint
stage models use `proveLoopOC` for their slot loops.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a slot with one draw asks that draw (`ncSlot_not_bounded0`: NOT bounded
by `0`), and a loop of zero slots returns its cursor with no query (`ncLoop_zero`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBase
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SrcRep
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLSlot

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (jSlotClaims routeOk)
open ZK60.HonestClassify (SlotData WProver scProve slotProve slotSP slotC slotT2 slotT4 slotRho slotN)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded jcAbOC jcAbOC_run jcAbOC_bounded
  jcChVecOC jcChVecOC_run jcChVecOC_bounded)

/-! ## 1. The sumcheck prover -/

section Sc

variable {L : ℕ}

/-- **The sumcheck prover's run** (`scProve`): per round the words' absorb and the challenge. -/
def scProveOC : (n : ℕ) → WProver n → Tr → OC (QB L) Dig (List (List Fp2) × Tr)
  | 0, _, t => .ret ([], t)
  | n + 1, p, t =>
    (jcAbOC t scLabel (p.1.flatMap Fp2.toBytes)).bind fun t1 =>
    (jcSqOC t1).bind fun r =>
    (scProveOC n (p.2 (challengeFp2Of r.1)) r.2).bind fun rest => .ret (p.1 :: rest.1, rest.2)

theorem scProveOC_run (G : QB L → Dig) : ∀ (n : ℕ) (p : WProver n) (t : Tr),
    (scProveOC n p t).run G = scProve (liftH G) n p t
  | 0, _, _ => rfl
  | n + 1, p, t => by
    simp only [scProveOC, OC.run_bind, jcAbOC_run, jcSqOC_run, scProveOC_run G n, OC.run]
    rfl

theorem scProveOC_bounded : ∀ (n : ℕ) (p : WProver n) (t : Tr), (scProveOC (L := L) n p t).Bounded (2 * n)
  | 0, _, _ => trivial
  | n + 1, p, t => by
    refine OC.Bounded.mono (q := 1 + (1 + (2 * n + 0))) ?_ (by omega)
    exact OC.Bounded.bind (jcAbOC_bounded (L := L) t _ _) fun t1 =>
      OC.Bounded.bind (jcSqOC_bounded (L := L) t1) fun r =>
        OC.Bounded.bind (scProveOC_bounded n _ r.2) fun rest => ret_bounded (I := QB L) (O := Dig) _ 0

/-- The prover returns exactly `n` rounds, on any answers. -/
theorem scProveOC_len : ∀ (n : ℕ) (p : WProver n) (t : Tr),
    AllRet (fun r : List (List Fp2) × Tr => r.1.length = n) (scProveOC (L := L) n p t)
  | 0, _, _ => rfl
  | n + 1, p, t => allRet_bind (allRet_true _) fun _ _ => allRet_bind (allRet_true _) fun _ _ =>
      allRet_bind (scProveOC_len n _ _) fun rest h => by
        show (p.1 :: rest.1).length = n + 1
        rw [List.length_cons, h]

/-- **The sumcheck challenges** (`scChal`): per round the words' absorb and the challenge. -/
def scChalOC : List (List Fp2) → Tr → OC (QB L) Dig (List Fp2 × Tr)
  | [], t => .ret ([], t)
  | s :: ss, t =>
    (jcAbOC t scLabel (s.flatMap Fp2.toBytes)).bind fun t1 =>
    (jcSqOC t1).bind fun r =>
    (scChalOC ss r.2).bind fun rest => .ret (challengeFp2Of r.1 :: rest.1, rest.2)

theorem scChalOC_run (G : QB L → Dig) : ∀ (rounds : List (List Fp2)) (t : Tr),
    (scChalOC rounds t).run G = scChal (liftH G) rounds t
  | [], _ => rfl
  | s :: ss, t => by
    simp only [scChalOC, OC.run_bind, jcAbOC_run, jcSqOC_run, scChalOC_run G ss, OC.run]
    rfl

theorem scChalOC_bounded : ∀ (rounds : List (List Fp2)) (t : Tr),
    (scChalOC (L := L) rounds t).Bounded (2 * rounds.length)
  | [], _ => trivial
  | s :: ss, t => by
    refine OC.Bounded.mono (q := 1 + (1 + (2 * ss.length + 0))) ?_ (by simp only [List.length_cons]; omega)
    exact OC.Bounded.bind (jcAbOC_bounded (L := L) t _ _) fun t1 =>
      OC.Bounded.bind (jcSqOC_bounded (L := L) t1) fun r =>
        OC.Bounded.bind (scChalOC_bounded ss r.2) fun rest => ret_bounded (I := QB L) (O := Dig) _ 0

end Sc

/-! ## 2. One slot -/

section Slot

variable {L : ℕ}

/-- The slot prover's pure tail after its oracle reads (`slotProve` past the CFS challenge's refusal). -/
def slotFin (P : BlockParams) (s : ℕ) (acc : Acc) (draws : List Fp2) (df : SlotDef) (c sc : Fp2)
    (rounds : List (List Fp2)) (rho terms : List Fp2) (t6 : Tr) : Except Unit (SlotProof × SlotRec × Acc × Tr) :=
  if (rho.drop (slotShape P s).1).any (fun x => x.isZero || decide (x = Fp2.one)) = true then .error ()
  else
    match slotDefChecks P s acc df with
    | .error _ => .error ()
    | .ok _ =>
    match hostedSum acc.scalars sc df.hosted with
    | .error _ => .error ()
    | .ok claimed =>
    match tabVals (oneMinusProd (rho.drop (slotShape P s).1)) (rho.take (slotShape P s).1) terms df.tabs 0 with
    | .error _ => .error ()
    | .ok vals =>
      .ok (⟨sc, rounds, terms⟩,
        ⟨draws, c, sc, claimed, rho.take (slotShape P s).1, rho.drop (slotShape P s).1, terms,
          scFinalExec rounds rho claimed⟩,
        slotAcc P s acc df c sc (((scFinalExec rounds rho claimed).sub (df.poly vals)).mul c.inv) rho terms, t6)

/-- **`slotProve` IS `slotFin` of its oracle reads**, on every input. -/
theorem slotProve_eq (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) :
    slotProve H P D s hist acc t =
      match P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
      | .error _ => .error ()
      | .ok df =>
        if (slotC H P s t).isZero = true then .error ()
        else slotFin P s acc (t.challengeFp2Vec H (P.draws s)).1 df (slotC H P s t)
          (D.scalar s hist acc df (slotC H P s t)) (slotSP H P D s hist acc t df).rounds
          (slotRho H P D s hist acc t df) (slotSP H P D s hist acc t df).terms
          ((scProve H (slotN P s) (D.strat s hist acc df (slotC H P s t))
            (slotT4 H P s t (D.scalar s hist acc df (slotC H P s t)))).2.absorbFp2 H labPbTerm
              (slotSP H P D s hist acc t df).terms) := by
  unfold slotProve
  cases P.define s hist (t.challengeFp2Vec H (P.draws s)).1 <;> rfl

/-- **One slot of the honest prover by queries** (`slotProve`). -/
@[irreducible] def slotProveOC (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) :
    OC (QB L) Dig (Except Unit (SlotProof × SlotRec × Acc × Tr)) :=
  (jcChVecOC t (P.draws s)).bind fun dr =>
  match P.define s hist dr.1 with
  | .error _ => .ret (.error ())
  | .ok df =>
    (jcAbOC dr.2 labPbSlot (le64 (UInt64.ofNat s))).bind fun t2 =>
    (jcSqOC t2).bind fun sq =>
    if (challengeFp2Of sq.1).isZero = true then .ret (.error ()) else
    (jcAbOC sq.2 labPbScalar ([D.scalar s hist acc df (challengeFp2Of sq.1)].flatMap Fp2.toBytes)).bind fun t4 =>
    (scProveOC (slotN P s) (D.strat s hist acc df (challengeFp2Of sq.1)) t4).bind fun pr =>
    (scChalOC pr.1 t4).bind fun ch =>
    (jcAbOC pr.2 labPbTerm ((D.terms s hist acc df (challengeFp2Of sq.1) ch.1).flatMap Fp2.toBytes)).bind fun t6 =>
    .ret (slotFin P s acc dr.1 df (challengeFp2Of sq.1) (D.scalar s hist acc df (challengeFp2Of sq.1)) pr.1 ch.1
      (D.terms s hist acc df (challengeFp2Of sq.1) ch.1) t6)

theorem slotProveOC_run (G : QB L → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc)
    (t : Tr) : (slotProveOC P D s hist acc t).run G = slotProve (liftH G) P D s hist acc t := by
  rw [slotProve_eq]
  unfold slotProveOC
  rw [OC.run_bind, jcChVecOC_run]
  cases P.define s hist (t.challengeFp2Vec (liftH G) (P.draws s)).1 with
  | error e => rfl
  | ok df =>
    dsimp only
    simp only [OC.run_bind, jcAbOC_run, jcSqOC_run, apply_ite (OC.run G), scProveOC_run, scChalOC_run, OC.run]
    rfl

/-- One slot's budget: the draws, `pb-slot`, the challenge, `pb-scalar`, the rounds twice (prover and challenge
re-derivation), `pb-term`. -/
def slotPB (P : BlockParams) (s : ℕ) : ℕ :=
  P.draws s + (1 + (1 + (1 + (2 * slotN P s + (2 * slotN P s + (1 + 0))))))

theorem slotProveOC_bounded (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) :
    (slotProveOC (L := L) P D s hist acc t).Bounded (slotPB P s) := by
  unfold slotProveOC slotPB
  refine OC.Bounded.bind (jcChVecOC_bounded (L := L) t (P.draws s)) fun dr => ?_
  split
  · trivial
  · refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t2 => ?_
    refine OC.Bounded.bind (jcSqOC_bounded (L := L) t2) fun sq => ?_
    split_ifs
    · trivial
    · refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t4 => ?_
      refine bounded_bind_dep (scProveOC_bounded _ _ t4) (scProveOC_len _ _ t4) fun pr hpr => ?_
      refine OC.Bounded.bind (OC.Bounded.mono (scChalOC_bounded (L := L) pr.1 t4) (by omega)) fun ch => ?_
      exact OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t6 => ret_bounded (I := QB L) (O := Dig) _ 0

/-- `jStRoute` with `define`'s draws supplied. -/
def jStRouteX (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (dr : List Fp2) : Except String Unit :=
  match sel with
  | some ln =>
    match P.define s hist dr with
    | .ok df => if routeOk ln df.tabs then .ok () else .error "joint boundary: unexpected classifier stage terminal layout"
    | .error e => .error e
  | none => .ok ()

theorem jStRoute_eqX (H : HIn → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (t : Tr) :
    jStRoute H P sel s hist t = jStRouteX P sel s hist (t.challengeFp2Vec H (P.draws s)).1 := rfl

/-- `jStSlotProve`'s pure tail after the slot: J's claims with the selected lane recorded. -/
def jStTail (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc) :
    Except Unit (SlotProof × SlotRec × Acc × Tr) →
      Except Unit (SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
  | .error _ => .error ()
  | .ok (sp, r, acc', t') =>
    match P.define s hist r.draws with
    | .error _ => .error ()
    | .ok df =>
      match jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims [] with
      | .error _ => .error ()
      | .ok (cl, new) => .ok (sp, r, { acc' with claims := cl }, new, t')

/-- **A J stage slot of the honest prover by queries** (`jStSlotProve`): the routing draws, then the slot. -/
@[irreducible] def jStSlotProveOC (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) : OC (QB L) Dig (Except Unit (SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  (jcChVecOC t (P.draws s)).bind fun dr =>
  match jStRouteX P sel s hist dr.1 with
  | .error _ => .ret (.error ())
  | .ok _ => (slotProveOC P D s hist acc t).bind fun x => .ret (jStTail P sel s hist acc x)

theorem jStSlotProveOC_run (G : QB L → Dig) (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) :
    (jStSlotProveOC P D sel s hist acc t).run G = jStSlotProve (liftH G) P D sel s hist acc t := by
  unfold jStSlotProveOC jStSlotProve
  rw [jStRoute_eqX, OC.run_bind, jcChVecOC_run]
  cases jStRouteX P sel s hist (t.challengeFp2Vec (liftH G) (P.draws s)).1 with
  | error e => rfl
  | ok u =>
    dsimp only
    rw [OC.run_bind, slotProveOC_run]
    cases slotProve (liftH G) P D s hist acc t with
    | error e => rfl
    | ok x =>
      obtain ⟨sp, r, acc', t'⟩ := x
      rfl

/-- A J stage slot's budget: the routing draws and the slot. -/
def jStPB (P : BlockParams) (s : ℕ) : ℕ := P.draws s + (slotPB P s + 0)

theorem jStSlotProveOC_bounded (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) : (jStSlotProveOC (L := L) P D sel s hist acc t).Bounded (jStPB P s) := by
  unfold jStSlotProveOC jStPB
  refine OC.Bounded.bind (jcChVecOC_bounded (L := L) t (P.draws s)) fun dr => ?_
  split
  · trivial
  · exact OC.Bounded.bind (slotProveOC_bounded P D s hist acc t) fun x => ret_bounded (I := QB L) (O := Dig) _ 0

end Slot

/-! ## 3. The owned slot and the slot loop -/

section Owned

open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (ownSlotData checkSelected OwnedRun proveOwnedSlot sourcePlane)
open private orRefuse from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot

variable {L : ℕ}

/-- **The owned slot by queries** (`proveOwnedSlot`): the pair, the J stage slot on the owned data, the selected
check and the census push (pure). -/
@[irreducible] def ownedSlotOC (P : BlockParams) (D : Fp2 → SlotData P) (plane : List Fp) (stage : Stage) (lane : Lane)
    (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) :
    OC (QB L) Dig (Except Unit OwnedRun) :=
  match pairs.take stage lane with
  | none => .ret (.error ())
  | some (pair, next) =>
    (jStSlotProveOC P (ownSlotData P D lane plane pair) (some lane) s hist acc tr).bind fun x =>
      .ret (do
        let r ← x
        let checked ← checkSelected P plane pair lane s hist r
        let c ← orRefuse (pushAll census stage r.2.2.2.1)
        .ok ⟨r, checked, next, c⟩)

theorem ownedSlotOC_run (G : QB L → Dig) (P : BlockParams) (D : Fp2 → SlotData P) (plane : List Fp) (stage : Stage)
    (lane : Lane) (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) :
    (ownedSlotOC P D plane stage lane s hist acc tr pairs census).run G
      = proveOwnedSlot (liftH G) P D plane stage lane s hist acc tr pairs census := by
  unfold ownedSlotOC proveOwnedSlot
  cases pairs.take stage lane with
  | none => rfl
  | some pn =>
    obtain ⟨pair, next⟩ := pn
    dsimp only
    rw [OC.run_bind, jStSlotProveOC_run]
    rfl

theorem ownedSlotOC_bounded (P : BlockParams) (D : Fp2 → SlotData P) (plane : List Fp) (stage : Stage) (lane : Lane)
    (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) :
    (ownedSlotOC (L := L) P D plane stage lane s hist acc tr pairs census).Bounded (jStPB P s + 0) := by
  unfold ownedSlotOC
  split
  · trivial
  · exact OC.Bounded.bind (jStSlotProveOC_bounded _ _ _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0

end Owned

section Loop

open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor advance proveLoop)
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

variable {L : ℕ} (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

/-- **One step of the owned slot loop by queries** (`OwnedSchedule.advance`). -/
@[irreducible] def advanceOC (s : ℕ) (before : SlotCursor) : OC (QB L) Dig (Except Unit (SlotProof × SlotCursor)) :=
  match sel s with
  | none =>
    (jStSlotProveOC (atLog P (elog s)) (D s Fp2.zero) none s (histOf beta gamma alpha before.recs) before.acc
      before.tr).bind fun x => .ret (x.map fun r => appendSlot before r before.pairs before.census)
  | some lane =>
    (ownedSlotOC (atLog P (elog s)) (D s) (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s
      (histOf beta gamma alpha before.recs) before.acc before.tr before.pairs before.census).bind fun x =>
        .ret (x.map fun r => appendSlot before r.slot r.pairs r.census)

theorem advanceOC_run (G : QB L → Dig) (s : ℕ) (before : SlotCursor) :
    (advanceOC P elog sel D prepared stage beta gamma alpha s before).run G
      = advance (liftH G) P elog sel D prepared stage beta gamma alpha s before := by
  unfold advanceOC advance
  cases sel s with
  | none =>
    dsimp only
    rw [OC.run_bind, jStSlotProveOC_run]
    rfl
  | some lane =>
    dsimp only
    rw [OC.run_bind, ownedSlotOC_run]
    rfl

theorem advanceOC_bounded (s : ℕ) (before : SlotCursor) :
    (advanceOC (L := L) P elog sel D prepared stage beta gamma alpha s before).Bounded
      (jStPB (atLog P (elog s)) s + 0) := by
  unfold advanceOC
  split
  · exact OC.Bounded.bind (jStSlotProveOC_bounded _ _ _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
  · exact (OC.Bounded.bind (ownedSlotOC_bounded _ _ _ _ _ _ _ _ _ _ _) fun _ =>
      ret_bounded (I := QB L) (O := Dig) _ 0).mono (by omega)

/-- **The owned slot loop by queries** (`OwnedSchedule.proveLoop`). -/
def proveLoopOC : ℕ → ℕ → SlotCursor → OC (QB L) Dig (Except Unit (List SlotProof × SlotCursor))
  | 0, _, st => .ret (.ok ([], st))
  | m + 1, s, st => ebind (advanceOC P elog sel D prepared stage beta gamma alpha s st) fun pn =>
      ebind (proveLoopOC m (s + 1) pn.2) fun tl => .ret (.ok (pn.1 :: tl.1, tl.2))

theorem proveLoopOC_run (G : QB L → Dig) : ∀ (m s : ℕ) (st : SlotCursor),
    (proveLoopOC P elog sel D prepared stage beta gamma alpha m s st).run G
      = proveLoop (liftH G) P elog sel D prepared stage beta gamma alpha m s st
  | 0, s, st => by
    rw [proveLoopOC]
    rfl
  | m + 1, s, st => by
    rw [proveLoopOC, ebind_run, advanceOC_run]
    simp only [proveLoop]
    cases advance (liftH G) P elog sel D prepared stage beta gamma alpha s st with
    | error e => rfl
    | ok pn =>
      obtain ⟨p, nx⟩ := pn
      show (ebind (proveLoopOC P elog sel D prepared stage beta gamma alpha m (s + 1) nx) _).run G = _
      rw [ebind_run, proveLoopOC_run G m (s + 1) nx]
      rfl

/-- The loop's budget: slots `s, s + 1, …, s + m − 1`, each a J stage slot at its row width. -/
def loopB (P : BlockParams) (elog : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, s => jStPB (atLog P (elog s)) s + loopB P elog m (s + 1)

theorem proveLoopOC_bounded : ∀ (m s : ℕ) (st : SlotCursor),
    (proveLoopOC (L := L) P elog sel D prepared stage beta gamma alpha m s st).Bounded (loopB P elog m s)
  | 0, s, st => by
    rw [proveLoopOC]
    trivial
  | m + 1, s, st => by
    rw [proveLoopOC]
    refine OC.Bounded.mono (ebind_bounded (advanceOC_bounded P elog sel D prepared stage beta gamma alpha s st)
      fun pn => ebind_bounded (proveLoopOC_bounded m (s + 1) pn.2) fun tl =>
        ret_bounded (I := QB L) (O := Dig) _ 0) ?_
    simp only [loopB]
    omega

end Loop

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor proveLoop)

/-- **Failure fixture**: the challenge vector of one draw is NOT free (its squeeze is asked). -/
theorem ncChVec_not_bounded0 (t : Tr) (h : (squeezeMsg t.state t.counter).length ≤ 64) :
    ¬ (jcChVecOC (L := 64) t 1).Bounded 0 := by
  intro hb
  simp only [jcChVecOC, jcSqOC, h, ↓reduceDIte, OC.bind, OC.Bounded] at hb

/-- **Fixture**: a loop of zero slots returns its cursor with no query, on every oracle. -/
theorem ncLoop_zero (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (s : ℕ) (st : SlotCursor) (G : QB 64 → Dig) :
    (proveLoopOC (L := 64) P elog sel D prepared stage beta gamma alpha 0 s st).run G = .ok ([], st) := by
  rw [proveLoopOC_run]
  rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = ⟨zeroDig, 0, none⟩
  honestAccepts t := (squeezeMsg t.state t.counter).length ≤ 64 ∧ ¬ (jcChVecOC (L := 64) t 1).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨zeroDig, 0, none⟩, rfl, ?_⟩
  have h : (squeezeMsg (⟨zeroDig, 0, none⟩ : Tr).state (⟨zeroDig, 0, none⟩ : Tr).counter).length ≤ 64 := by
    simp only [squeezeMsg, List.length_append, le64_length, List.Vector.toList_length]
    simp [squeezeTag]
  exact ⟨h, ncChVec_not_bounded0 _ h⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLSlot
