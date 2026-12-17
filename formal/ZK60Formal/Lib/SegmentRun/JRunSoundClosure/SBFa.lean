/-
Profile J v2 (D109), lane J7b, the census data `co` at S, toward `hposE` / `hrep`: **the recording joint
verification's record is faithful on EVERY run**: the entries of its log under a transcript key (`Ks`) are exactly
the log of replaying its record from the child transcript (`jOpsOC child record`), accepted or refused.

* **`RecW Ks H A t out`**: `fKs Ks (A's log) = jOpsOC t (A's record)`'s log, and a transcript `out` reads off the
  value is the replay's end transcript; `recW_ret`, `recW_ops`, `recW_lift`, `recW_liftO`, **`recW_bind`**,
  `recW_bindT`, **`recW_bindO`**, `recW_oBindT`, `recW_oGuard`, `recW_key`;
* the recording transcript primitives: `recW_sq`, `recW_ab`, `recW_drawField`, `recW_adv`, `recW_fold`,
  `recW_idxLoop`, `recW_chIdx`, `recW_drawStep`, `foldNone`, `recW_drawFold`, `recW_draws`;
* the columns ask only outside `Ks` when the authenticator does (`AuK`): `allQ_srcCols`, `allQ_laterCols`,
  `allQ_baseCols`;
* **`recW_fjT`** (the recording joint first rung), **`recW_rpT`** (a recording later rung), **`recW_bsT`** (BASE),
  **`recW_chT`** (the later chain), **`recW_jVerT`** (the recording joint verification), **`fKs_jVerT`**.

Premises: the authenticator asks only outside `Ks` (`AuK Ks au tags`, at S from the leaf rule's key
separation), the child transcript's key is in `Ks`. No premise carries a conclusion. No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBZc`'s (a two-run step list parses under `WfC [2, 1]`; failure
control: under `WfC [1, 1]` it is not whole-stepped).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBOk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TailRep
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFa

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jOpsOC_log_app jOpsOC_run_app repP_sq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (runOps_key4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcAdvTail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcBatTail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_ret allQ_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs (fKs fKs_append fKs_jOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC jcLaterColsOCA jcBaseColsOCA jcReplayOCT jcVerifyBaseOCT
  jcLaterChainOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ (jcSrcColsOCA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT (firstJointOCAT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (jVerT JRec)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J)

/-! ## 1. Faithful records -/

section Rec

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig)

/-- **A FAITHFUL RECORD from `t`**: the `Ks`-keyed entries of the log are the replay of the record from `t`, and a
transcript read off the value by `out` is the replay's end transcript. -/
def RecW {β : Type} (A : OC (QB L) Dig (β × List Op)) (t : Tr) (out : β → Option Tr) : Prop :=
  fKs Ks (A.runLog H).2 = ((jOpsOC t (A.run H).2).runLog H).2
    ∧ ∀ t', out (A.run H).1 = some t' → t' = (jOpsOC t (A.run H).2).run H

theorem wBindLog {α β : Type} (x : OC (QB L) Dig (α × List Op)) (f : α → OC (QB L) Dig (β × List Op)) :
    ((wBind x f).runLog H).2 = (x.runLog H).2 ++ ((f (x.run H).1).runLog H).2 := by
  unfold wBind
  rw [OC.runLog_bind]
  exact congrArg _ (runLog_bindRet H (f (x.run H).1) (fun q => (q.1, (x.run H).2 ++ q.2)))

theorem recW_key {β : Type} {A : OC (QB L) Dig (β × List Op)} {t : Tr} {out : β → Option Tr}
    (hA : RecW Ks H A t out) {t' : Tr} (h : out (A.run H).1 = some t') : t'.key = t.key := by
  rw [hA.2 t' h, jOpsOC_run, runOps_key4]

theorem recW_ret {β : Type} (a : β) (t : Tr) (out : β → Option Tr) (h : ∀ t', out a = some t' → t' = t) :
    RecW Ks H (wRet (I := QB L) (O := Dig) a) t out :=
  ⟨rfl, h⟩

theorem recW_ops (t : Tr) (ops : List Op) (hK : Ks t.key) :
    RecW Ks H (wOps (L := L) t ops) t (fun t' => some t') := by
  have hr : (wOps (L := L) t ops).run H = ((jOpsOC t ops).run H, ops) := by
    unfold wOps
    rw [OC.run_bind]
    rfl
  have hl : ((wOps (L := L) t ops).runLog H).2 = ((jOpsOC t ops).runLog H).2 := by
    unfold wOps
    rw [OC.runLog_bind]
    exact List.append_nil _
  refine ⟨?_, fun t' h => ?_⟩
  · rw [hl, hr]
    exact fKs_jOps Ks H t hK ops
  · rw [hr] at h ⊢
    exact (Option.some.inj h).symm

theorem recW_lift {α : Type} (A : OC (QB L) Dig α) (hA : AllQ (fun z : QB L => ¬ Ks z.1) A) (t : Tr)
    (out : α → Option Tr) (h : ∀ a t', out a = some t' → t' = t) : RecW Ks H (wLift A) t out := by
  have hr : (wLift A).run H = (A.run H, []) := by
    unfold wLift
    rw [OC.run_bind]
    rfl
  have hl : ((wLift A).runLog H).2 = (A.runLog H).2 := by
    unfold wLift
    rw [OC.runLog_bind]
    exact List.append_nil _
  refine ⟨?_, fun t' h' => ?_⟩
  · rw [hl, hr]
    refine List.filter_eq_nil_iff.mpr fun e he => ?_
    simp only [decide_eq_true_eq]
    exact allQ_log H hA e he
  · rw [hr] at h' ⊢
    exact h _ t' h'

theorem recW_liftO {γ : Type} (A : OC (QB L) Dig (Option γ)) (hA : AllQ (fun z : QB L => ¬ Ks z.1) A) (t : Tr) :
    RecW Ks H (wLift A) t (fun o => o.map (fun _ => t)) :=
  recW_lift Ks H A hA t _ (fun a t' h => by
    cases a with
    | none => cases h
    | some g => exact (Option.some.inj h).symm)

/-- **Sequencing.** -/
theorem recW_bind {α β : Type} {A : OC (QB L) Dig (α × List Op)} {k : α → OC (QB L) Dig (β × List Op)} {t : Tr}
    {outA : α → Option Tr} {outB : β → Option Tr} (hA : RecW Ks H A t outA)
    (hk : ∀ t1, outA (A.run H).1 = some t1 → RecW Ks H (k (A.run H).1) t1 outB)
    (hn : outA (A.run H).1 = none → fKs Ks ((k (A.run H).1).runLog H).2 = [] ∧ ((k (A.run H).1).run H).2 = []
      ∧ outB ((k (A.run H).1).run H).1 = none) :
    RecW Ks H (wBind A k) t outB := by
  have hr := SWTwA.run_wBind L A k H
  unfold RecW
  rw [hr, wBindLog H, fKs_append, hA.1]
  dsimp only
  cases h : outA (A.run H).1 with
  | none =>
    obtain ⟨h1, h2, h3⟩ := hn h
    rw [h1, h2, List.append_nil, List.append_nil, h3]
    exact ⟨rfl, fun t' ht' => by cases ht'⟩
  | some t1 =>
    have e := hA.2 t1 h
    obtain ⟨k1, k2⟩ := hk t1 h
    rw [k1, jOpsOC_log_app, jOpsOC_run_app, ← e]
    exact ⟨rfl, k2⟩

/-- Sequencing after a step that always returns a transcript. -/
theorem recW_bindT {α β : Type} {A : OC (QB L) Dig (α × List Op)} {k : α → OC (QB L) Dig (β × List Op)} {t : Tr}
    {f : α → Tr} {outB : β → Option Tr} (hA : RecW Ks H A t (fun a => some (f a))) (hK : Ks t.key)
    (hk : ∀ a, Ks (f a).key → RecW Ks H (k a) (f a) outB) : RecW Ks H (wBind A k) t outB :=
  recW_bind Ks H hA (fun t1 h1 => by
      obtain rfl : f (A.run H).1 = t1 := Option.some.inj h1
      refine hk _ ?_
      rw [recW_key Ks H hA (t' := f (A.run H).1) rfl]
      exact hK)
    (fun h => by cases h)

/-- **Sequencing on an optional value** (the refusal continues with the empty record). -/
theorem recW_bindO {α β : Type} {A : OC (QB L) Dig (Option α × List Op)}
    {k : Option α → OC (QB L) Dig (Option β × List Op)} {t : Tr} {outA : α → Tr} {outB : β → Tr}
    (hA : RecW Ks H A t (fun o => o.map outA)) (hK : Ks t.key)
    (hk : ∀ a, Ks (outA a).key → RecW Ks H (k (some a)) (outA a) (fun o => o.map outB))
    (hn : k none = wRet none) :
    RecW Ks H (wBind A k) t (fun o => o.map outB) := by
  refine recW_bind Ks H hA (fun t1 h1 => ?_) (fun h0 => ?_)
  · revert h1
    cases ha : (A.run H).1 with
    | none => intro h1; cases h1
    | some a =>
      intro h1
      obtain rfl : outA a = t1 := Option.some.inj h1
      refine hk a ?_
      rw [recW_key Ks H hA (t' := outA a) (by rw [ha]; rfl)]
      exact hK
  · revert h0
    cases ha : (A.run H).1 with
    | none => intro _; rw [hn]; exact ⟨rfl, rfl, rfl⟩
    | some a => intro h0; cases h0

theorem recW_oBindT {α β : Type} {A : OC (QB L) Dig (Option α × List Op)}
    {k : α → OC (QB L) Dig (Option β × List Op)} {t : Tr} {outA : α → Tr} {outB : β → Tr}
    (hA : RecW Ks H A t (fun o => o.map outA)) (hK : Ks t.key)
    (hk : ∀ a, Ks (outA a).key → RecW Ks H (k a) (outA a) (fun o => o.map outB)) :
    RecW Ks H (wOBind A k) t (fun o => o.map outB) := by
  unfold wOBind
  exact recW_bindO Ks H hA hK hk rfl

theorem recW_oGuard {β : Type} (p : Prop) [Decidable p] {k : OC (QB L) Dig (Option β × List Op)} {t : Tr}
    {out : β → Tr} (hk : p → RecW Ks H k t (fun o => o.map out)) :
    RecW Ks H (wOGuard p k) t (fun o => o.map out) := by
  unfold wOGuard
  split_ifs with hp
  · exact hk hp
  · exact recW_ret Ks H none t _ (fun _ h => by cases h)

end Rec

/-! ## 2. The recording transcript primitives -/

section Prim

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig)

theorem recW_sq (t : Tr) (hK : Ks t.key) : RecW Ks H (jcSqOCT (L := L) t) t (fun r => some r.2) := by
  obtain ⟨h1, h2⟩ := (repP_sq H t).full trivial
  have hr : (jcSqOCT (L := L) t).run H = ((jcSqOC t).run H, [Op.squeeze]) := by
    unfold jcSqOCT
    rw [OC.run_bind]
    rfl
  have hl : ((jcSqOCT (L := L) t).runLog H).2 = ((jcSqOC (L := L) t).runLog H).2 := by
    unfold jcSqOCT
    rw [OC.runLog_bind]
    exact List.append_nil _
  refine ⟨?_, fun t' h => ?_⟩
  · rw [hl, hr, h1]
    exact fKs_jOps Ks H t hK _
  · rw [hr] at h ⊢
    exact (Option.some.inj h).symm.trans h2

theorem recW_ab (t : Tr) (l x : List UInt8) (hK : Ks t.key) :
    RecW Ks H (jcAbOCT (L := L) t l x) t (fun t' => some t') :=
  recW_ops Ks H t _ hK

theorem recW_drawField (t : Tr) (z : Bool) (hK : Ks t.key) :
    RecW Ks H (jcDrawFieldOCT (L := L) t z) t (fun o => o.map Prod.snd) := by
  unfold jcDrawFieldOCT
  refine recW_bindT Ks H (recW_sq Ks H t hK) hK (fun r _ => recW_ret Ks H _ _ _ (fun t' h => ?_))
  split_ifs at h
  · cases h
  · exact (Option.some.inj h).symm

theorem recW_adv (m : Fp2 × Fp2) (target : Fp2) (t : Tr) (hK : Ks t.key) :
    RecW Ks H (jcAdvanceOCT (L := L) m target t) t (fun o => o.map (fun r => r.2.2)) := by
  unfold jcAdvanceOCT
  split_ifs
  · refine recW_bindT Ks H (recW_ab Ks H t _ _ hK) hK (fun t1 hK1 => ?_)
    refine recW_bindT Ks H (recW_sq Ks H t1 hK1) hK1 (fun r _ => recW_ret Ks H _ _ _ (fun t' h => ?_))
    unfold jcAdvTail at h
    split_ifs at h
    · exact (Option.some.inj h).symm
    · cases h
  · exact recW_ret Ks H none t _ (fun _ h => by cases h)

theorem recW_fold : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2), Ks t.key →
    RecW Ks H (jcFoldRoundsOCT (L := L) ms pt tgt t c) t (fun o => o.map (fun r => r.2.2.1))
  | [], pt, tgt, t, c, _ => recW_ret Ks H _ t _ (fun t' h => (Option.some.inj h).symm)
  | m :: ms, pt, tgt, t, c, hK => by
    rw [jcFoldRoundsOCT]
    refine recW_bindO Ks H (recW_adv Ks H m tgt t hK) hK (fun a hKa => ?_) rfl
    obtain ⟨x, tgt', t'⟩ := a
    exact recW_fold ms _ tgt' t' _ hKa

theorem recW_idxLoop (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ), Ks t.key →
    RecW Ks H (jcIdxLoopOCT (L := L) bound fuel t rem acc) t (fun r => some r.2)
  | 0, t, _, acc, _ => recW_ret Ks H _ t _ (fun t' h => (Option.some.inj h).symm)
  | fuel + 1, t, rem, acc, hK => by
    rw [jcIdxLoopOCT]
    split_ifs with h0 h4
    · exact recW_ret Ks H _ t _ (fun t' h => (Option.some.inj h).symm)
    · exact recW_bindT Ks H (recW_sq Ks H t hK) hK
        (fun r _ => recW_ret Ks H _ _ _ (fun t' h => (Option.some.inj h).symm))
    · exact recW_bindT Ks H (recW_sq Ks H t hK) hK (fun r hr => recW_idxLoop bound fuel r.2 (rem - 4) _ hr)

theorem recW_chIdx (t : Tr) (n bound : ℕ) (hK : Ks t.key) :
    RecW Ks H (jcChIdxOCT (L := L) t n bound) t (fun o => o.map Prod.snd) := by
  unfold jcChIdxOCT
  split_ifs
  · exact recW_bindT Ks H (recW_idxLoop Ks H bound n t n [] hK) hK
      (fun r _ => recW_ret Ks H _ _ _ (fun t' h => (Option.some.inj h).symm))
  · exact recW_ret Ks H none t _ (fun _ h => by cases h)

theorem recW_drawStep (z : Bool) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr) (g : ℕ × Fp2 × Fp2)
    (hK : Ks t.key) :
    RecW Ks H (jcDrawStepOCT (L := L) z (some (tg, ps, t)) g) t (fun o => o.map (fun r => r.2.2)) := by
  unfold jcDrawStepOCT
  refine recW_bindO Ks H (recW_drawField Ks H t z hK) hK (fun a hKa => ?_) rfl
  obtain ⟨a, t1⟩ := a
  refine recW_bindO Ks H (recW_drawField Ks H t1 z hKa) hKa (fun u _ => ?_) rfl
  obtain ⟨u, t2⟩ := u
  exact recW_ret Ks H _ _ _ (fun t' h => (Option.some.inj h).symm)

theorem foldNone (z : Bool) : ∀ gs : List (ℕ × Fp2 × Fp2),
    (jcDrawFoldOCT (L := L) z none gs).run H = (none, []) ∧ ((jcDrawFoldOCT (L := L) z none gs).runLog H).2 = []
  | [] => ⟨rfl, rfl⟩
  | g :: gs => by
    rw [jcDrawFoldOCT]
    obtain ⟨h1, h2⟩ := foldNone z gs
    refine ⟨?_, ?_⟩
    · rw [SWTwA.run_wBind]
      exact Prod.ext (congrArg Prod.fst h1) (by
        show [] ++ ((jcDrawFoldOCT (L := L) z none gs).run H).2 = []
        rw [h1]
        rfl)
    · rw [wBindLog]
      exact h2

theorem recW_drawFold (z : Bool) : ∀ (gs : List (ℕ × Fp2 × Fp2)) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr))
    (t : Tr), (∀ a, acc = some a → a.2.2 = t) → Ks t.key →
    RecW Ks H (jcDrawFoldOCT (L := L) z acc gs) t (fun o => o.map (fun r => r.2.2))
  | [], acc, t, hacc, _ => recW_ret Ks H _ t _ (fun t' h => by
      cases acc with
      | none => cases h
      | some a => exact (Option.some.inj h).symm.trans (hacc a rfl))
  | g :: gs, acc, t, hacc, hK => by
    rw [jcDrawFoldOCT]
    have hS : RecW Ks H (jcDrawStepOCT (L := L) z acc g) t (fun o => o.map (fun r => r.2.2)) := by
      cases acc with
      | none => exact recW_ret Ks H none t _ (fun _ h => by cases h)
      | some a =>
        obtain ⟨tg, ps, t0⟩ := a
        obtain rfl : t0 = t := hacc _ rfl
        exact recW_drawStep Ks H z tg ps t0 g hK
    refine recW_bind Ks H hS (fun t1 h1 => ?_) (fun h0 => ?_)
    · have hK1 : Ks t1.key := by
        rw [recW_key Ks H hS h1]
        exact hK
      refine recW_drawFold z gs _ t1 (fun a ha => ?_) hK1
      rw [ha] at h1
      exact Option.some.inj h1
    · have e : ((jcDrawStepOCT (L := L) z acc g).run H).1 = none := by
        revert h0
        cases ((jcDrawStepOCT (L := L) z acc g).run H).1 with
        | none => intro _; rfl
        | some a => intro h0; cases h0
      rw [e]
      obtain ⟨h1, h2⟩ := foldNone H z gs
      rw [h1, h2]
      exact ⟨rfl, rfl, rfl⟩

theorem recW_draws (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool)
    (hK : Ks t.key) :
    RecW Ks H (jcDrawsOCT (L := L) t label target gens z) t (fun o => o.map (fun x => x.2.2.2)) := by
  unfold jcDrawsOCT
  refine recW_bindT Ks H (recW_ab Ks H t _ _ hK) hK (fun t1 hK1 => ?_)
  refine recW_bindO Ks H (recW_drawField Ks H t1 z hK1) hK1 (fun a hKa => ?_) rfl
  obtain ⟨sc, t2⟩ := a
  refine recW_bind Ks H (recW_drawFold Ks H z gens (some (target.mul sc, [], t2)) t2
    (fun a h => by cases h; rfl) hKa) (fun t3 h3 => recW_ret Ks H _ _ _ (fun t' h => ?_)) (fun h0 => ?_)
  · revert h3 h
    generalize ((jcDrawFoldOCT (L := L) z (some (target.mul sc, [], t2)) gens).run H).1 = r
    rcases r with _ | x
    · intro h3
      cases h3
    · intro h3 h
      exact (Option.some.inj h).symm.trans (Option.some.inj h3)
  · refine ⟨rfl, rfl, ?_⟩
    revert h0
    generalize ((jcDrawFoldOCT (L := L) z (some (target.mul sc, [], t2)) gens).run H).1 = r
    rcases r with _ | x
    · intro _
      rfl
    · intro h0
      cases h0

end Prim

/-! ## 3. The columns ask outside the transcript keys -/

section Cols

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks]

/-- **The authenticator asks only outside `Ks`.** -/
def AuK (au : AuOC L) (tags : Role → MTag) : Prop :=
  ∀ s root pos c, AllQ (fun z : QB L => ¬ Ks z.1) (au tags s root pos c)

theorem allQ_srcCols (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (root : Dig) (point : List Fp2) :
    ∀ xs, AllQ (fun z : QB L => ¬ Ks z.1) (jcSrcColsOCA au tags root point xs)
  | [] => allQ_ret _ _
  | x :: xs => by
    rw [jcSrcColsOCA]
    refine allQ_bind (hau _ _ _ _) fun ok => ?_
    split
    · exact allQ_ret _ _
    · exact allQ_bind (allQ_srcCols au tags hau root point xs) fun _ => allQ_ret _ _

theorem allQ_laterCols (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (T : Trans) (root : Dig)
    (point : List Fp2) : ∀ xs, AllQ (fun z : QB L => ¬ Ks z.1) (jcLaterColsOCA au tags T root point xs)
  | [] => allQ_ret _ _
  | x :: xs => by
    rw [jcLaterColsOCA]
    refine allQ_bind (hau _ _ _ _) fun ok => ?_
    split
    · exact allQ_ret _ _
    · exact allQ_bind (allQ_laterCols au tags hau T root point xs) fun _ => allQ_ret _ _

theorem allQ_baseCols (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (s : Shp) (root : Dig) (lam : Fp2)
    (maskRoot : Dig) (msg pads : List Fp2) :
    ∀ xs, AllQ (fun z : QB L => ¬ Ks z.1) (jcBaseColsOCA au tags s root lam maskRoot msg pads xs)
  | [] => allQ_ret _ _
  | x :: xs => by
    rw [jcBaseColsOCA]
    refine allQ_bind (hau _ _ _ _) fun ok1 => allQ_bind (hau _ _ _ _) fun ok2 => ?_
    split
    · exact allQ_ret _ _
    · exact allQ_bind (allQ_baseCols au tags hau s root lam maskRoot msg pads xs) fun _ => allQ_ret _ _

end Cols

/-! ## 4. The recording joint verification -/

section Ver

variable {L : ℕ} (Ks : Option Dig → Prop) [DecidablePred Ks] (H : QB L → Dig)

theorem mapTr {γ : Type} (o : Option γ) (f : γ → Batch) (t0 t' : Tr) (hf : ∀ g, (f g).tr = t0)
    (h : (o.map f).map Batch.tr = some t') : t' = t0 := by
  cases o with
  | none => cases h
  | some g => exact (Option.some.inj h).symm.trans (hf g)

/-- **THE RECORDING JOINT FIRST RUNG'S RECORD IS FAITHFUL** from the child transcript, on every run. -/
theorem recW_fjT (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (C : JointCfg)
    (sites : List SiteJ) (child : Tr) (hK : Ks child.key) (ws : List Fp2) (root : Dig) (fr : LaterP) :
    RecW Ks H (firstJointOCAT au tags C sites child ws root fr) child (fun o => o.map Batch.tr) := by
  unfold firstJointOCAT
  refine recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => ?_
  split
  · exact recW_ret Ks H none child _ (fun _ h => by cases h)
  refine recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => ?_
  refine recW_bindT Ks H (recW_ops Ks H child _ hK) hK (fun t0 hK0 => ?_)
  refine recW_oBindT Ks H (recW_drawField Ks H t0 true hK0) hK0 (fun r1 hK1 => ?_)
  refine recW_oBindT Ks H (recW_fold Ks H _ _ _ _ _ hK1) hK1 (fun r2 hK2 => ?_)
  refine recW_bindT Ks H (recW_ab Ks H _ _ _ hK2) hK2 (fun t3 hK3 => ?_)
  refine recW_oBindT Ks H (recW_chIdx Ks H t3 _ _ hK3) hK3 (fun r3 hK4 => ?_)
  refine recW_oGuard Ks H _ fun _ => ?_
  refine recW_oBindT Ks H (recW_liftO Ks H _ (allQ_srcCols Ks au tags hau root _ _) r3.2) hK4 (fun gens _ => ?_)
  refine recW_oGuard Ks H _ fun _ => ?_
  refine recW_bindT Ks H (recW_ops Ks H r3.2 _ hK4) hK4 (fun t4 hK5 => ?_)
  refine recW_oBindT Ks H (recW_draws Ks H t4 _ _ _ true hK5) hK5 (fun r5 _ => ?_)
  exact recW_ret Ks H _ _ _ (fun t' h => by
    unfold jcBatTail at h
    exact mapTr _ _ _ _ (fun _ => rfl) h)

/-- **A recording later rung's record is faithful** from its batch's transcript. -/
theorem recW_rpT (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (nttLog : ℕ) (T : Trans) (root : Dig)
    (b : Batch) (p : LaterP) (hK : Ks b.tr.key) :
    RecW Ks H (jcReplayOCT au tags nttLog T root b p) b.tr (fun o => o.map Batch.tr) := by
  unfold jcReplayOCT
  refine recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => ?_
  refine recW_bindT Ks H (recW_ops Ks H b.tr _ hK) hK (fun t0 hK0 => ?_)
  refine recW_oBindT Ks H (recW_drawField Ks H t0 _ hK0) hK0 (fun r1 hK1 => ?_)
  refine recW_oGuard Ks H _ fun _ => ?_
  refine recW_oBindT Ks H (recW_fold Ks H _ _ _ _ _ hK1) hK1 (fun r2 hK2 => ?_)
  refine recW_bindT Ks H (recW_ab Ks H _ _ _ hK2) hK2 (fun t3 hK3 => ?_)
  refine recW_oBindT Ks H (recW_chIdx Ks H t3 _ _ hK3) hK3 (fun r3 hK4 => ?_)
  refine recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => ?_
  refine recW_oBindT Ks H (recW_liftO Ks H _ (allQ_laterCols Ks au tags hau T root _ _) r3.2) hK4
    (fun gens _ => ?_)
  refine recW_oGuard Ks H _ fun _ => ?_
  refine recW_bindT Ks H (recW_ops Ks H r3.2 _ hK4) hK4 (fun t4 hK5 => ?_)
  refine recW_oBindT Ks H (recW_draws Ks H t4 _ _ _ _ hK5) hK5 (fun r5 _ => ?_)
  exact recW_ret Ks H _ _ _ (fun t' h => mapTr _ _ _ _ (fun _ => rfl) h)

/-- **BASE's recording verification's record is faithful.** -/
theorem recW_bsT (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (s : Shp) (root : Dig) (b : Batch)
    (p : BaseP) (hK : Ks b.tr.key) :
    RecW Ks H (jcVerifyBaseOCT au tags s root b p) b.tr (fun o => o.map id) := by
  unfold jcVerifyBaseOCT
  refine recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => ?_
  refine recW_bindT Ks H (recW_ops Ks H b.tr _ hK) hK (fun t1 hK1 => ?_)
  refine recW_oBindT Ks H (recW_drawField Ks H t1 _ hK1) hK1 (fun r1 hK2 => ?_)
  refine recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => ?_
  refine recW_bindT Ks H (recW_ops Ks H r1.2 _ hK2) hK2 (fun t2 hK3 => ?_)
  refine recW_oBindT Ks H (recW_chIdx Ks H t2 _ _ hK3) hK3 (fun r3 hK4 => ?_)
  refine recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => recW_oGuard Ks H _ fun _ => ?_
  refine recW_oBindT Ks H (recW_liftO Ks H _ (allQ_baseCols Ks au tags hau s root _ _ _ _ _) r3.2) hK4
    (fun _ _ => ?_)
  exact recW_ret Ks H _ _ _ (fun t' h => (Option.some.inj h).symm)

/-- **The recording later chain's record is faithful** from W2's batch transcript. -/
theorem recW_chT (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (nttLog : ℕ) (Gm : LaterGeo)
    (w2Root : Dig) (b2 : Batch) (p : LaterTail) (hK : Ks b2.tr.key) :
    RecW Ks H (jcLaterChainOCT au tags nttLog Gm w2Root b2 p) b2.tr (fun o => o.map id) := by
  unfold jcLaterChainOCT
  refine recW_oBindT Ks H (recW_rpT Ks H au tags hau nttLog _ _ b2 _ hK) hK (fun b3 hK3 => ?_)
  refine recW_oBindT Ks H (recW_rpT Ks H au tags hau nttLog _ _ b3 _ hK3) hK3 (fun b4 hK4 => ?_)
  exact recW_bsT Ks H au tags hau _ _ b4 _ hK4

/-- **THE RECORDING JOINT VERIFICATION'S RECORD IS FAITHFUL** from the child transcript, on every run. -/
theorem recW_jVerT (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (C : JointCfg) (nL : ℕ)
    (J : JointGeo) (sites : List SiteJ) (child : Tr) (hK : Ks child.key) (ws : List Fp2) (root : Dig) (fr : LaterP)
    (tl : LaterTail) :
    RecW Ks H (jVerT au tags C nL J sites child ws root fr tl) child (fun o => o.map id) := by
  unfold jVerT
  exact recW_oBindT Ks H (recW_fjT Ks H au tags hau C sites child hK ws root fr) hK
    (fun b2 hK2 => recW_chT Ks H au tags hau nL J.later fr.nextRoot b2 tl hK2)

/-- **The `Ks`-keyed log of the recording joint verification is the replay of its record**, on every run. -/
theorem fKs_jVerT (au : AuOC L) (tags : Role → MTag) (hau : AuK Ks au tags) (C : JointCfg) (nL : ℕ)
    (J : JointGeo) (sites : List SiteJ) (child : Tr) (hK : Ks child.key) (ws : List Fp2) (root : Dig) (fr : LaterP)
    (tl : LaterTail) :
    fKs Ks ((jVerT au tags C nL J sites child ws root fr tl).runLog H).2
      = ((jOpsOC child ((jVerT au tags C nL J sites child ws root fr tl).run H).2).runLog H).2 :=
  (recW_jVerT Ks H au tags hau C nL J sites child hK ws root fr tl).1

end Ver

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBZc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBZc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFa
