/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the per-block replay R2c (part 2c): **`verify_base` and the
later chain as oracle computations**: `jcVerifyBaseOC` (run = `verifyBase` under `liftH` on EVERY input; budget
`jcBaseB s` fixed by the BASE shape: four absorbs, `λ`, two absorbs, `checks` squeezes, two Merkle checks of
`2 + codeLog` per opened position) and `jcLaterChainOC` (two `jcReplayOC`, then `jcVerifyBaseOC`; run = `laterChain`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a BASE shape whose role is not `w4` is refused by the mirror with no
query (`ncBase_refuses`), and the BASE budget at the zero shape is `7`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermReplay
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay

section Base

variable {L : ℕ}

/-- One BASE position with its two Merkle verdicts supplied (`verifyBase`'s loop body). -/
def jcBaseStep (s : Shp) (lam : Fp2) (msg pads : List Fp2) (x : ℕ × BaseCol) (ok1 ok2 : Bool) : Option Unit :=
  if x.1 = x.2.pos then
    if ok1 = true then
      if ok2 = true then
        match generatorAt msg pads s.codeLog x.1 with
        | some r =>
          if ((⟨x.2.data.words.getD 0 Fp.zero, x.2.data.words.getD 1 Fp.zero⟩ : Fp2).mul lam).add
              ⟨x.2.mask.words.getD 0 Fp.zero, x.2.mask.words.getD 1 Fp.zero⟩ = r then some () else none
        | none => none
      else none
    else none
  else none

/-- The BASE loop body as the code writes it. -/
def jcBaseBody (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ℕ × BaseCol → Option Unit := fun (q, c) => do
  guard (q = c.pos)
  guard (authenticate H tags s root q c.data = true)
  guard (authenticate H tags (s.withRole .baseMask) maskRoot q c.mask = true)
  let d : Fp2 := ⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩
  let m : Fp2 := ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩
  let r ← generatorAt msg pads s.codeLog q
  guard ((d.mul lam).add m = r)
  pure ()

theorem jcBaseBody_eq (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) (x : ℕ × BaseCol) :
    jcBaseBody H tags s root lam maskRoot msg pads x = jcBaseStep s lam msg pads x
      (authenticate H tags s root x.1 x.2.data) (authenticate H tags (s.withRole .baseMask) maskRoot x.1 x.2.mask) := by
  obtain ⟨q, c⟩ := x
  unfold jcBaseBody jcBaseStep
  dsimp only
  by_cases h1 : q = c.pos
  · rw [jcOG_pos _ h1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : authenticate H tags s root q c.data = true
    · rw [jcOG_pos _ h2, ite_eq_left_of_eq_true _ _ (eq_true h2)]
      by_cases h3 : authenticate H tags (s.withRole .baseMask) maskRoot q c.mask = true
      · rw [jcOG_pos _ h3, ite_eq_left_of_eq_true _ _ (eq_true h3)]
        cases generatorAt msg pads s.codeLog q with
        | none => rfl
        | some r =>
          rw [jcOB_some]
          by_cases h4 : ((⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩ : Fp2).mul lam).add
              ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩ = r
          · rw [jcOG_pos _ h4]
            exact (ite_eq_left_of_eq_true _ _ (eq_true h4)).symm
          · rw [jcOG_neg _ h4]
            exact (ite_eq_right_of_eq_false _ _ (eq_false h4)).symm
      · rw [jcOG_neg _ h3, ite_eq_right_of_eq_false _ _ (eq_false h3)]
    · rw [jcOG_neg _ h2, ite_eq_right_of_eq_false _ _ (eq_false h2)]
  · rw [jcOG_neg _ h1, ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- **The BASE loop**, both Merkle checks of each position asked. -/
def jcBaseColsOC (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig) (msg pads : List Fp2) :
    List (ℕ × BaseCol) → OC (QB L) Dig (Option (List Unit))
  | [] => .ret (some [])
  | x :: xs =>
    (jcAuthOC tags s root x.1 x.2.data).bind fun ok1 =>
      (jcAuthOC tags (s.withRole .baseMask) maskRoot x.1 x.2.mask).bind fun ok2 =>
        match jcBaseStep s lam msg pads x ok1 ok2 with
        | none => .ret none
        | some y => (jcBaseColsOC tags s root lam maskRoot msg pads xs).bind fun r => .ret (r.map (y :: ·))

theorem jcBaseColsOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ∀ (xs : List (ℕ × BaseCol)), (jcBaseColsOC tags s root lam maskRoot msg pads xs).run G
      = xs.mapM (jcBaseBody (liftH G) tags s root lam maskRoot msg pads)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, jcBaseBody_eq, jcBaseColsOC, OC.run_bind, jcAuthOC_run, OC.run_bind, jcAuthOC_run]
    rcases jcBaseStep s lam msg pads x (authenticate (liftH G) tags s root x.1 x.2.data)
      (authenticate (liftH G) tags (s.withRole .baseMask) maskRoot x.1 x.2.mask) with _ | y
    · rfl
    · rw [jcOB_some, OC.run_bind, jcBaseColsOC_run G tags s root lam maskRoot msg pads xs, jcRet_run]
      rcases xs.mapM (jcBaseBody (liftH G) tags s root lam maskRoot msg pads) with _ | r
      · rfl
      · rfl

theorem jcBaseColsOC_bounded (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ∀ (xs : List (ℕ × BaseCol)),
      (jcBaseColsOC (L := L) tags s root lam maskRoot msg pads xs).Bounded ((2 * (2 + s.codeLog)) * xs.length)
  | [] => trivial
  | x :: xs => by
    refine OC.Bounded.mono (q := (2 + s.codeLog) + ((2 + s.codeLog) + (2 * (2 + s.codeLog)) * xs.length)) ?_
      (by simp only [List.length_cons, Nat.mul_succ]; omega)
    refine OC.Bounded.bind (jcAuthOC_bounded (L := L) tags s root x.1 x.2.data) fun ok1 => ?_
    refine OC.Bounded.bind (jcAuthOC_bounded (L := L) tags (s.withRole .baseMask) maskRoot x.1 x.2.mask)
      fun ok2 => ?_
    rcases jcBaseStep s lam msg pads x ok1 ok2 with _ | y
    · trivial
    · exact OC.Bounded.mono (OC.Bounded.bind (jcBaseColsOC_bounded tags s root lam maskRoot msg pads xs) fun r =>
        jcRetB _) (by omega)

/-- **`verify_base` as an oracle computation.** -/
def jcVerifyBaseOC (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : OC (QB L) Dig (Option Tr) :=
  jcOGuard (s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width) <|
  jcOGuard (canon p.maskTarget = true) <|
  (jOpsOC b.tr [.absorb (ascii "b6b-base-geometry") s.bytes, .absorb (ascii "b6b-base-data-root") root.toList,
    .absorb (ascii "b6b-base-independent-mask-root") p.maskRoot.toList,
    .absorb (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes)]).bind fun t1 =>
  jcOBind (jcDrawFieldOC t1 b.allowZero) fun r1 =>
  jcOGuard (p.msg.length = s.width ∧ p.pads.length = s.pads) <|
  jcOGuard ((p.msg ++ p.pads).all canon = true) <|
  (jOpsOC r1.2 [.absorb (ascii "b6b-base-masked-message") (p.msg.flatMap Fp2.toBytes),
    .absorb (ascii "b6b-base-masked-pads") (p.pads.flatMap Fp2.toBytes)]).bind fun t2 =>
  jcOBind (jcChIdxOC t2 s.checks s.domain) fun r3 =>
  jcOGuard (r3.1.length = p.cols.length) <|
  jcOGuard (p.maskTarget.add (b.target.mul r1.1) = dot b.weights p.msg) <|
  jcOGuard (r3.1.length ≤ s.checks) <|
  jcOBind (jcBaseColsOC tags s root r1.1 p.maskRoot p.msg p.pads (List.zip r3.1 p.cols)) fun _ =>
  .ret (some r3.2)

theorem jcVerifyBase_mapM (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (p : BaseP)
    (pos : List ℕ) : ((List.zip pos p.cols).mapM fun (q, c) => do
      guard (q = c.pos)
      guard (authenticate H tags s root q c.data = true)
      guard (authenticate H tags (s.withRole .baseMask) p.maskRoot q c.mask = true)
      let d : Fp2 := ⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩
      let m : Fp2 := ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩
      let r ← generatorAt p.msg p.pads s.codeLog q
      guard ((d.mul lam).add m = r)
      pure ())
      = (List.zip pos p.cols).mapM (jcBaseBody H tags s root lam p.maskRoot p.msg p.pads) := rfl

theorem jcVerifyBaseOC_run (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    (jcVerifyBaseOC tags s root b p).run G = verifyBase (liftH G) tags s root b p := by
  unfold jcVerifyBaseOC verifyBase
  by_cases g1 : s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width
  swap
  · rw [jcOGuard_neg _ g1, jcOG_neg _ g1]
    rfl
  rw [jcOGuard_pos _ g1, jcOG_pos _ g1]
  by_cases g2 : canon p.maskTarget = true
  swap
  · rw [jcOGuard_neg _ g2, jcOG_neg _ g2]
    rfl
  rw [jcOGuard_pos _ g2, jcOG_pos _ g2, OC.run_bind, jOpsOC_run, jcOBind_run, jcDrawFieldOC_run]
  simp only [runOps, Tr.absorbFp2]
  cases drawField (liftH G) ((((b.tr.absorb (liftH G) (ascii "b6b-base-geometry") s.bytes).absorb (liftH G)
      (ascii "b6b-base-data-root") root.toList).absorb (liftH G) (ascii "b6b-base-independent-mask-root")
      p.maskRoot.toList).absorb (liftH G) (ascii "b6b-base-targets") ([b.target, p.maskTarget].flatMap Fp2.toBytes))
      b.allowZero with
  | none => simp only [jcOB_none]
  | some r1 =>
    obtain ⟨lam, t1⟩ := r1
    simp only [jcOB_some]
    by_cases g3 : p.msg.length = s.width ∧ p.pads.length = s.pads
    swap
    · rw [jcOGuard_neg _ g3, jcOG_neg _ g3]
      rfl
    rw [jcOGuard_pos _ g3, jcOG_pos _ g3]
    by_cases g4 : (p.msg ++ p.pads).all canon = true
    swap
    · rw [jcOGuard_neg _ g4, jcOG_neg _ g4]
      rfl
    rw [jcOGuard_pos _ g4, jcOG_pos _ g4, OC.run_bind, jOpsOC_run, jcOBind_run, jcChIdxOC_run]
    simp only [runOps]
    cases hc : ((t1.absorb (liftH G) (ascii "b6b-base-masked-message") (p.msg.flatMap Fp2.toBytes)).absorb (liftH G)
        (ascii "b6b-base-masked-pads") (p.pads.flatMap Fp2.toBytes)).challengeIndices (liftH G) s.checks s.domain with
    | none => simp only [jcOB_none]
    | some r3 =>
      obtain ⟨pos, t3⟩ := r3
      have hpl := jcChIdx_length _ _ _ _ _ _ hc
      simp only [jcOB_some]
      by_cases g5 : pos.length = p.cols.length
      swap
      · rw [jcOGuard_neg _ g5, jcOG_neg _ g5]
        rfl
      rw [jcOGuard_pos _ g5, jcOG_pos _ g5]
      by_cases g6 : p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg
      swap
      · rw [jcOGuard_neg _ g6, jcOG_neg _ g6]
        rfl
      rw [jcOGuard_pos _ g6, jcOG_pos _ g6, jcOGuard_pos _ hpl, jcOBind_run, jcBaseColsOC_run, jcVerifyBase_mapM]
      cases (List.zip pos p.cols).mapM (jcBaseBody (liftH G) tags s root lam p.maskRoot p.msg p.pads) with
      | none => rfl
      | some u => rfl

/-- **The BASE budget.** -/
def jcBaseB (s : Shp) : ℕ := 4 + (1 + (2 + (s.checks + ((2 * (2 + s.codeLog)) * s.checks + 0))))

theorem jcVerifyBaseOC_bounded (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    (jcVerifyBaseOC (L := L) tags s root b p).Bounded (jcBaseB s) := by
  unfold jcVerifyBaseOC jcBaseB
  refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 4 (by simp)) fun t1 => ?_
  refine jcOBind_bounded (jcDrawFieldOC_bounded (L := L) t1 b.allowZero) fun r1 => ?_
  refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => ?_
  refine OC.Bounded.bind (jOpsOC_bounded _ _ 2 (by simp)) fun t2 => ?_
  refine jcOBind_bounded (jcChIdxOC_bounded (L := L) t2 s.checks s.domain) fun r3 => ?_
  refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun hpl => ?_
  refine jcOBind_bounded (q := (2 * (2 + s.codeLog)) * s.checks) ?_ fun _ => jcRetB _
  refine (jcBaseColsOC_bounded (L := L) tags s root r1.1 p.maskRoot p.msg p.pads _).mono ?_
  rw [List.length_zip]
  exact Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hpl)

/-- **The later chain**: W2 → W3, W3 → BASE, BASE. -/
def jcLaterChainOC (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) :
    OC (QB L) Dig (Option Tr) :=
  jcOBind (jcReplayOC tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second) fun b3 =>
    jcOBind (jcReplayOC tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third) fun b4 =>
      jcVerifyBaseOC tags Gm.w4 p.third.nextRoot b4 p.base

theorem jcLaterChainOC_run (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig)
    (b2 : Batch) (p : LaterTail) :
    (jcLaterChainOC tags nttLog Gm w2Root b2 p).run G = laterChain (liftH G) tags nttLog Gm w2Root b2 p := by
  unfold jcLaterChainOC laterChain
  rw [jcOBind_run, jcReplayOC_run]
  cases replay (liftH G) tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second with
  | none => rfl
  | some b3 =>
    rw [jcOB_some, jcOB_some, jcOBind_run, jcReplayOC_run]
    cases replay (liftH G) tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third with
    | none => rfl
    | some b4 => rw [jcOB_some, jcOB_some, jcVerifyBaseOC_run]

/-- The later chain's budget. -/
def jcChainB (Gm : LaterGeo) : ℕ := jcReplayB ⟨Gm.w2, Gm.w3⟩ + (jcReplayB ⟨Gm.w3, Gm.w4⟩ + jcBaseB Gm.w4)

theorem jcLaterChainOC_bounded (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (p : LaterTail) : (jcLaterChainOC (L := L) tags nttLog Gm w2Root b2 p).Bounded (jcChainB Gm) :=
  jcOBind_bounded (jcReplayOC_bounded _ _ _ _ _ _) fun _ =>
    jcOBind_bounded (jcReplayOC_bounded _ _ _ _ _ _) fun _ => jcVerifyBaseOC_bounded _ _ _ _ _

end Base

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's BASE shape: role `w2` (not BASE's `w4`), zero sizes. -/
def ncBaseShp : Shp := ⟨.w2, 0, 0, 0, 0, 0⟩

/-- **Failure fixture**: a BASE shape whose role is not `w4` is refused with no query. -/
theorem ncBase_refuses (b : Batch) (p : BaseP) (G : QB 256 → Dig) :
    (jcVerifyBaseOC (L := 256) (fun _ => MTag.legacy) ncBaseShp zeroDig b p).run G = none
    ∧ (jcVerifyBaseOC (L := 256) (fun _ => MTag.legacy) ncBaseShp zeroDig b p).Bounded 0 := by
  have h : ¬ (ncBaseShp.role = .w4 ∧ ncBaseShp.rows = 1 ∧ b.rows = 1 ∧ b.width = ncBaseShp.width
      ∧ b.weights.length = ncBaseShp.width) := by
    simp [ncBaseShp]
  simp only [jcVerifyBaseOC]
  rw [jcOGuard_neg _ h]
  exact ⟨rfl, trivial⟩

/-- The component's non-vacuity (gate convention): a non-BASE role is refused with no query, and the BASE budget at
the zero shape is `7` (`4 + 1 + 2`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Batch × BaseP
  premises _ := True
  honestAccepts x :=
    (∀ G : QB 256 → Dig, (jcVerifyBaseOC (L := 256) (fun _ => MTag.legacy) ncBaseShp zeroDig x.1 x.2).run G = none)
    ∧ jcBaseB ncBaseShp = 7

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨0, 0, [], Fp2.zero, ⟨zeroDig, 0, none⟩, true⟩, ⟨zeroDig, Fp2.zero, [], [], []⟩), trivial,
    fun G => (ncBase_refuses _ _ G).1, by simp [jcBaseB, ncBaseShp]⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
