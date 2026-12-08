/-
FINDING 21 (a), the tower operation record, part 1: **writer twins of the transcript primitives**. A twin of an oracle
computation `A : OC (QB L) Dig α` is `AT : OC (QB L) Dig (α × List Op)` that makes the same queries in the same order and
also returns the operations it applied to the transcript it was handed. The tie between the two is ONE equation of
oracle computations, `prj AT = A` (`prj` keeps the first component); it gives the same value and the same log at every
oracle (`prj_run`, `prj_log`, as `VLogF.runLog_bindRet`).

* combinators: `prj`, `wRet`, `wLift` (a computation that touches no recorded transcript, recorded as `[]`), `wBind`
  (operations concatenated), `wOBind` / `wOGuard` (the twins of `TermReplay.jcOBind` / `jcOGuard`), `wOps` (the twin of
  `jOpsOC`), with `prj_wRet`, `prj_wLift`, `prj_wBind`, `prj_wOBind`, `prj_wOGuard`, `prj_wOps`;
* the transcript primitives used on a block's tower transcript: `jcAbOCT`, `jcSqOCT`, `jcChFp2OCT`, `jcDrawFieldOCT`,
  `jcAdvanceOCT`, `jcFoldRoundsOCT`, `jcIdxLoopOCT`, `jcChIdxOCT`, `jcDrawStepOCT`, `jcDrawFoldOCT`, `jcDrawsOCT`,
  `jcFirstT0OCT` (the fresh start is not recorded: the record is the operations AFTER the start), each with its `prj_`
  equation.

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the twin of one squeeze records `[squeeze]` and has the
squeeze's log; failure fixture: the same squeeze lifted with `wLift` records `[]`, so the record is not a constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VLogF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcChFp2OC jcFirstT0OC jcFirstT0Ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (ocBind_assoc ocBind_ret runLog_bindRet)

/-! ## 1. The writer combinators -/

section W

variable {I O α β : Type}

/-- **The projection of a twin**: its value without the record. -/
def prj (A : OC I O (α × List Op)) : OC I O α := A.bind fun p => OC.ret p.1

/-- A value with the empty record. -/
def wRet (a : α) : OC I O (α × List Op) := OC.ret (a, [])

/-- **A computation off the recorded transcript**: same queries, empty record. -/
def wLift (A : OC I O α) : OC I O (α × List Op) := A.bind fun a => OC.ret (a, [])

/-- **Sequencing**: the records concatenated in order. -/
def wBind (A : OC I O (α × List Op)) (k : α → OC I O (β × List Op)) : OC I O (β × List Op) :=
  A.bind fun p => (k p.1).bind fun q => OC.ret (q.1, p.2 ++ q.2)

theorem ocRet_bind {γ : Type} (a : α) (f : α → OC I O γ) : (OC.ret a : OC I O α).bind f = f a := rfl

theorem prj_wRet (a : α) : prj (wRet (I := I) (O := O) a) = OC.ret a := rfl

theorem prj_wLift (A : OC I O α) : prj (wLift A) = A := by
  unfold prj wLift
  rw [ocBind_assoc]
  exact ocBind_ret A

theorem prj_wBind (A : OC I O (α × List Op)) (k : α → OC I O (β × List Op)) :
    prj (wBind A k) = (prj A).bind fun a => prj (k a) := by
  unfold prj wBind
  simp only [ocBind_assoc, ocRet_bind]

/-- **Same value** at every oracle. -/
theorem prj_run (G : I → O) (A : OC I O (α × List Op)) : (A.run G).1 = (prj A).run G := by
  unfold prj
  rw [OC.run_bind]
  rfl

/-- **Same log** at every oracle. -/
theorem prj_log (G : I → O) (A : OC I O (α × List Op)) : (A.runLog G).2 = ((prj A).runLog G).2 := by
  unfold prj
  rw [runLog_bindRet]

/-- A twin's log is its projection's: the form used to port (`A` given by its projection). -/
theorem log_of_prj (G : I → O) (A : OC I O (α × List Op)) (B : OC I O α) (h : prj A = B) :
    (A.runLog G).2 = (B.runLog G).2 := by
  rw [prj_log, h]

theorem run_of_prj (G : I → O) (A : OC I O (α × List Op)) (B : OC I O α) (h : prj A = B) :
    (A.run G).1 = B.run G := by
  rw [prj_run, h]

end W

section WL

variable {L : ℕ} {α β : Type}

/-- **The twin of `jcOBind`.** -/
def wOBind (A : OC (QB L) Dig (Option α × List Op)) (k : α → OC (QB L) Dig (Option β × List Op)) :
    OC (QB L) Dig (Option β × List Op) :=
  wBind A fun x =>
    match x with
    | none => wRet none
    | some a => k a

/-- **The twin of `jcOGuard`.** -/
def wOGuard (p : Prop) [Decidable p] (k : OC (QB L) Dig (Option β × List Op)) : OC (QB L) Dig (Option β × List Op) :=
  if p then k else wRet none

theorem prj_wOBind (A : OC (QB L) Dig (Option α × List Op)) (k : α → OC (QB L) Dig (Option β × List Op)) :
    prj (wOBind A k) = jcOBind (prj A) fun a => prj (k a) := by
  unfold wOBind jcOBind
  rw [prj_wBind]
  refine congrArg _ (funext fun x => ?_)
  cases x <;> rfl

theorem prj_wOGuard (p : Prop) [Decidable p] (k : OC (QB L) Dig (Option β × List Op)) :
    prj (wOGuard p k) = jcOGuard p (prj k) := by
  unfold wOGuard jcOGuard
  split_ifs <;> rfl

/-- **The twin of `jOpsOC`**: the replayed operations are the record. -/
def wOps (t : Tr) (ops : List Op) : OC (QB L) Dig (Tr × List Op) := (jOpsOC t ops).bind fun t' => OC.ret (t', ops)

theorem prj_wOps (t : Tr) (ops : List Op) : prj (wOps (L := L) t ops) = jOpsOC t ops := by
  unfold prj wOps
  rw [ocBind_assoc]
  exact ocBind_ret _

end WL

/-! ## 2. The transcript primitives -/

section Prim

variable {L : ℕ}

/-- One absorb. -/
def jcAbOCT (t : Tr) (l x : List UInt8) : OC (QB L) Dig (Tr × List Op) := wOps t [.absorb l x]

theorem prj_jcAbOCT (t : Tr) (l x : List UInt8) : prj (jcAbOCT (L := L) t l x) = jcAbOC t l x :=
  prj_wOps t _

/-- One squeeze. -/
def jcSqOCT (t : Tr) : OC (QB L) Dig ((Dig × Tr) × List Op) := (jcSqOC t).bind fun r => OC.ret (r, [.squeeze])

theorem prj_jcSqOCT (t : Tr) : prj (jcSqOCT (L := L) t) = jcSqOC t := by
  unfold prj jcSqOCT
  rw [ocBind_assoc]
  exact ocBind_ret _

/-- `challenge_fp2`. -/
def jcChFp2OCT (t : Tr) : OC (QB L) Dig ((Fp2 × Tr) × List Op) :=
  wBind (jcSqOCT t) fun r => wRet (challengeFp2Of r.1, r.2)

theorem prj_jcChFp2OCT (t : Tr) : prj (jcChFp2OCT (L := L) t) = jcChFp2OC t := by
  rw [jcChFp2OCT, prj_wBind, prj_jcSqOCT]
  rfl

/-- One field draw. -/
def jcDrawFieldOCT (t : Tr) (z : Bool) : OC (QB L) Dig (Option (Fp2 × Tr) × List Op) :=
  wBind (jcSqOCT t) fun r =>
    wRet (if !z && (challengeFp2Of r.1).isZero then none else some (challengeFp2Of r.1, r.2))

theorem prj_jcDrawFieldOCT (t : Tr) (z : Bool) : prj (jcDrawFieldOCT (L := L) t z) = jcDrawFieldOC t z := by
  rw [jcDrawFieldOCT, prj_wBind, prj_jcSqOCT]
  rfl

/-- One fold round. -/
def jcAdvanceOCT (m : Fp2 × Fp2) (target : Fp2) (t : Tr) : OC (QB L) Dig (Option (Fp2 × Fp2 × Tr) × List Op) :=
  if canon m.1 && canon m.2 then
    wBind (jcAbOCT t (ascii "b6b-source-fold-round") ([m.1, m.2].flatMap Fp2.toBytes)) fun t1 =>
      wBind (jcSqOCT t1) fun r => wRet (jcAdvTail m target (challengeFp2Of r.1, r.2))
  else wRet none

theorem prj_jcAdvanceOCT (m : Fp2 × Fp2) (target : Fp2) (t : Tr) :
    prj (jcAdvanceOCT (L := L) m target t) = jcAdvanceOC m target t := by
  unfold jcAdvanceOCT jcAdvanceOC
  split_ifs
  · rw [prj_wBind, prj_jcAbOCT]
    refine congrArg _ (funext fun t1 => ?_)
    rw [prj_wBind, prj_jcSqOCT]
    rfl
  · rfl

/-- The fold rounds. -/
def jcFoldRoundsOCT :
    List (Fp2 × Fp2) → List Fp2 → Fp2 → Tr → List Fp2 →
      OC (QB L) Dig (Option (List Fp2 × Fp2 × Tr × List Fp2) × List Op)
  | [], pt, tgt, t, c => wRet (some (pt, tgt, t, c))
  | m :: ms, pt, tgt, t, c => wBind (jcAdvanceOCT m tgt t) fun o =>
    match o with
    | some (x, tgt', t') => jcFoldRoundsOCT ms (pt ++ [x]) tgt' t' (shrink c x)
    | none => wRet none

theorem prj_jcFoldRoundsOCT : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2),
    prj (jcFoldRoundsOCT (L := L) ms pt tgt t c) = jcFoldRoundsOC ms pt tgt t c
  | [], _, _, _, _ => rfl
  | m :: ms, pt, tgt, t, c => by
    rw [jcFoldRoundsOCT, jcFoldRoundsOC, prj_wBind, prj_jcAdvanceOCT]
    refine congrArg _ (funext fun o => ?_)
    rcases o with _ | ⟨x, tgt', t'⟩
    · rfl
    · exact prj_jcFoldRoundsOCT ms _ _ _ _

/-- The index loop. -/
def jcIdxLoopOCT (bound : ℕ) : ℕ → Tr → ℕ → List ℕ → OC (QB L) Dig ((List ℕ × Tr) × List Op)
  | 0, t, _, acc => wRet (acc, t)
  | fuel + 1, t, rem, acc =>
    if rem = 0 then wRet (acc, t)
    else wBind (jcSqOCT t) fun r =>
      if rem ≤ 4 then wRet (acc ++ ((chunks8 r.1).map (fun c => leNat c &&& (bound - 1))).take rem, r.2)
      else jcIdxLoopOCT bound fuel r.2 (rem - 4) (acc ++ (chunks8 r.1).map (fun c => leNat c &&& (bound - 1)))

theorem prj_jcIdxLoopOCT (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    prj (jcIdxLoopOCT (L := L) bound fuel t rem acc) = jcIdxLoopOC bound fuel t rem acc
  | 0, _, _, _ => rfl
  | fuel + 1, t, rem, acc => by
    rw [jcIdxLoopOCT, jcIdxLoopOC]
    split_ifs
    · rfl
    · rw [prj_wBind, prj_jcSqOCT]
      rfl
    · rw [prj_wBind, prj_jcSqOCT]
      exact congrArg _ (funext fun r => prj_jcIdxLoopOCT bound fuel _ _ _)

/-- The challenge indices. -/
def jcChIdxOCT (t : Tr) (n bound : ℕ) : OC (QB L) Dig (Option (List ℕ × Tr) × List Op) :=
  if isPow2 bound then wBind (jcIdxLoopOCT bound n t n []) fun r => wRet (some r) else wRet none

theorem prj_jcChIdxOCT (t : Tr) (n bound : ℕ) : prj (jcChIdxOCT (L := L) t n bound) = jcChIdxOC t n bound := by
  unfold jcChIdxOCT jcChIdxOC
  split_ifs
  · rw [prj_wBind, prj_jcIdxLoopOCT]
    rfl
  · rfl

/-- One batching step. -/
def jcDrawStepOCT (z : Bool) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (g : ℕ × Fp2 × Fp2) :
    OC (QB L) Dig (Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr) × List Op) :=
  match acc with
  | some (tg, ps, t) =>
    wBind (jcDrawFieldOCT t z) fun o =>
      match o with
      | some (a, t) =>
        wBind (jcDrawFieldOCT t z) fun o2 =>
          match o2 with
          | some (u, t) => wRet (some ((tg.add (a.mul g.2.1)).add (u.mul g.2.2), ps ++ [(g.1, a, u)], t))
          | none => wRet none
      | none => wRet none
  | none => wRet none

theorem prj_jcDrawStepOCT (z : Bool) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (g : ℕ × Fp2 × Fp2) :
    prj (jcDrawStepOCT (L := L) z acc g) = jcDrawStepOC z acc g := by
  rcases acc with _ | ⟨tg, ps, t⟩
  · rfl
  · rw [jcDrawStepOCT, jcDrawStepOC, prj_wBind, prj_jcDrawFieldOCT]
    refine congrArg _ (funext fun o => ?_)
    rcases o with _ | ⟨a, t1⟩
    · rfl
    · dsimp only
      rw [prj_wBind, prj_jcDrawFieldOCT]
      refine congrArg _ (funext fun o2 => ?_)
      rcases o2 with _ | ⟨u, t2⟩ <;> rfl

/-- The batching fold. -/
def jcDrawFoldOCT (z : Bool) :
    Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr) → List (ℕ × Fp2 × Fp2) →
      OC (QB L) Dig (Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr) × List Op)
  | acc, [] => wRet acc
  | acc, g :: gs => wBind (jcDrawStepOCT z acc g) fun acc' => jcDrawFoldOCT z acc' gs

theorem prj_jcDrawFoldOCT (z : Bool) : ∀ (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr))
    (gs : List (ℕ × Fp2 × Fp2)), prj (jcDrawFoldOCT (L := L) z acc gs) = jcDrawFoldOC z acc gs
  | _, [] => rfl
  | acc, g :: gs => by
    rw [jcDrawFoldOCT, jcDrawFoldOC, prj_wBind, prj_jcDrawStepOCT]
    exact congrArg _ (funext fun acc' => prj_jcDrawFoldOCT z acc' gs)

/-- The batching draws. -/
def jcDrawsOCT (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) :
    OC (QB L) Dig (Option (Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) × List Op) :=
  wBind (jcAbOCT t label (ascii "scalar,ordered-source-and-u")) fun t1 =>
    wBind (jcDrawFieldOCT t1 z) fun o =>
      match o with
      | some (sc, t2) => wBind (jcDrawFoldOCT z (some (target.mul sc, [], t2)) gens) fun r =>
          wRet (r.map fun x => (sc, x.1, x.2.1, x.2.2))
      | none => wRet none

theorem prj_jcDrawsOCT (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) :
    prj (jcDrawsOCT (L := L) t label target gens z) = jcDrawsOC t label target gens z := by
  rw [jcDrawsOCT, jcDrawsOC, prj_wBind, prj_jcAbOCT]
  refine congrArg _ (funext fun t1 => ?_)
  rw [prj_wBind, prj_jcDrawFieldOCT]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | ⟨sc, t2⟩
  · rfl
  · dsimp only
    rw [prj_wBind, prj_jcDrawFoldOCT]
    rfl

/-- **The first rung's transcript start**: the fresh start (not recorded), then the five absorbs (recorded). -/
def jcFirstT0OCT (kOpen : Dig) (G : FirstGeo) (parent : Dig) : OC (QB L) Dig (Tr × List Op) :=
  wBind (wLift (jcNewOC (ascii firstOpeningProfile) (some kOpen))) fun t => wOps t (jcFirstT0Ops G parent)

theorem prj_jcFirstT0OCT (kOpen : Dig) (G : FirstGeo) (parent : Dig) :
    prj (jcFirstT0OCT (L := L) kOpen G parent) = jcFirstT0OC kOpen G parent := by
  rw [jcFirstT0OCT, prj_wBind, prj_wLift]
  exact congrArg _ (funext fun t => prj_wOps t _)

/-- The start's record is its five absorbs, at every oracle. -/
theorem jcFirstT0OCT_rec (Gr : QB L → Dig) (kOpen : Dig) (G : FirstGeo) (parent : Dig) :
    ((jcFirstT0OCT (L := L) kOpen G parent).run Gr).2 = jcFirstT0Ops G parent := by
  unfold jcFirstT0OCT wBind wLift wOps
  simp only [ocBind_assoc, ocRet_bind, OC.run_bind, OC.run, List.nil_append]

end Prim

/-! ## Non-vacuity -/

section NonVac

/-- The twin of one squeeze records `[squeeze]`. -/
theorem ncSqT_rec (G : QB 256 → Dig) (t : Tr) : ((jcSqOCT (L := 256) t).run G).2 = [Op.squeeze] := by
  unfold jcSqOCT
  rw [OC.run_bind]
  rfl

/-- **Failure fixture**: the same squeeze lifted off the record records `[]`. -/
theorem ncSqLift_rec (G : QB 256 → Dig) (t : Tr) : ((wLift (jcSqOC (L := 256) t)).run G).2 = [] := by
  unfold wLift
  rw [OC.run_bind]
  rfl

/-- The component's non-vacuity (gate convention): at a concrete transcript the twin of a squeeze has the squeeze's
log, which is one query, and records `[squeeze]`, while the lifted squeeze records `[]`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := ∀ G : QB 256 → Dig, ((jcSqOCT (L := 256) t).runLog G).2 = ((jcSqOC (L := 256) t).runLog G).2
  honestAccepts t := (∀ G : QB 256 → Dig, ((jcSqOCT (L := 256) t).run G).2 = [Op.squeeze])
    ∧ (∀ G : QB 256 → Dig, ((wLift (jcSqOC (L := 256) t)).run G).2 = [])
    ∧ ([Op.squeeze] : List Op) ≠ []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨zeroDig, 0, none⟩, fun G => log_of_prj G _ _ (prj_jcSqOCT _), fun G => ncSqT_rec G _, fun G => ncSqLift_rec G _,
    by simp⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
