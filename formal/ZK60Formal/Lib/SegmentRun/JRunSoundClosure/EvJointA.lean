/-
Profile J (`w16b6j-dev-v1`), adaptive census, step 1: **the joint first-rung cover event at any prover output type,
and its freeze from a fixed statement to the adaptive prover**.

* `Ev_jointM`: `FirstJointJCov.Ev_joint` read through the composed prefix computation `M = Adv.bind PreOC` only
  (`ev_joint_iff_M`: the two agree, by definition).
* `ev_jointM_prob_le`: `FirstJointJCov.ev_joint_prob_le` for a prover `Adv : OC _ _ β` of ANY output type
  (`wideHit_badBind_prob_leM`, `wideHit_badFirst_prob_leM`, `jfCheckM_bounded`); same bound, same proof.
* The freeze: `advF A` (the adaptive prover's frames), `proverLog_bind_congr` (two continuations that agree at the
  run's result give the same prover log on every prefix of the run's log), `ev_jointM_congr` and **`ev_joint_freeze`**:
  at an oracle `G` where the prover `A` states `s`, the fixed-statement event at `(advF A, fun fs => PreOC (s, fs))`
  implies the adaptive event at `A.bind PreOC`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FirstJointJCov`'s (empty trace logs rejected, valid chain logs accepted,
the evaluated D105 floor bound below `1`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Exec.Link (merkleEncV sqDs idxOf)
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF forestOC fLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ ldecF)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (XEv xEv_bound)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov
open scoped ENNReal

/-! ## 1. The event through the composed prefix computation -/

section Ev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- `jfCheckOC` over a composed prefix computation `M`. -/
def jfCheckM {L : ℕ} (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) : OC (QB L) Dig (Option Batch) :=
  M.bind (jfCheckV tags kJoint nttLog)

/-- **`Ev_joint` read through `M = Adv.bind PreOC` only.** -/
def Ev_jointM (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig) : Prop :=
  let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
    fun res => match res with | some (_, root, _, _) => root | none => zeroDig
  let V_xev := jfCheckV (L := L) tags kJoint nttLog
  let Ls := (jfCheckM M tags kJoint nttLog).runLog G |>.2
  WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (BadBind U h64 tags C M) G Ls ∨
  WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (BadFirst U hbij h64 hL48 tags kJoint e2J C M) G Ls ∨
  (∃ a ∈ OC.queries G (jfCheckM M tags kJoint nttLog),
    ∃ b ∈ OC.queries G (jfCheckM M tags kJoint nttLog), a ≠ b ∧ G a = G b) ∨
  FreshHitQ (F_joint C) Ls ∨
  XEv tags L h64 sJ.role M r_xev V_xev G

/-- The fixed-type event is the composed one, by definition. -/
theorem ev_joint_iff_M (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig) :
    Ev_joint U hbij h64 hL48 tags kJoint e2J nttLog C Adv PreOC G ↔
      Ev_jointM U hbij h64 hL48 tags kJoint e2J nttLog C (Adv.bind PreOC) G :=
  Iff.rfl

end Ev

/-! ## 2. The bound at any prover output type -/

section Bound

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

theorem jfCheckM_bounded {L : ℕ} {β : Type} (Adv : OC (QB L) Dig β) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : β → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) :
    (jfCheckM (Adv.bind PreOC) tags kJoint nttLog).Bounded (qa + qPre + 8700) := by
  unfold jfCheckM
  exact OC.Bounded.bind (OC.Bounded.bind hAdv hPre) (fun res => jfCheckV_bounded tags kJoint nttLog res)

theorem jfCheckM_log {L : ℕ} {β : Type} (Adv : OC (QB L) Dig β)
    (PreOC : β → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) (G : QB L → Dig) :
    ((jfCheckM (Adv.bind PreOC) tags kJoint nttLog).runLog G).2 =
      (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2 := by
  simp only [jfCheckM, OC.runLog_bind, OC.run_bind, List.append_assoc]

theorem take_split3 {Q D : Type} (La Lp Lv : List (Q × D)) (t : ℕ) (ht : t < Lp.length) :
    (La ++ Lp ++ Lv).take (La.length + t) = La ++ Lp.take t := by
  have hle : La.length + t ≤ (La ++ Lp).length := by simp; omega
  rw [List.take_append_of_le_length hle, List.take_append,
    show La.length + t - La.length = t by omega, List.take_of_length_le (Nat.le_add_right _ _)]

theorem wideHit_badBind_prob_leM (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L) (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    {β : Type} (Adv : OC (QB L) Dig β) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : β → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    prH (fun G => WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48))
        (BadBind U h64 tags C (Adv.bind PreOC)) G
        ((jfCheckM (Adv.bind PreOC) tags kJoint nttLog).runLog G).2) ≤
      ((qa + 680 : ℕ) : ENNReal) * εBind K := by
  refine wideHit_prob_le_pos (jfCheckM (Adv.bind PreOC) tags kJoint nttLog) (qa + qPre + 8700)
    (jfCheckM_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (C.widePtsF_injective (S_bind hL48))
    (BadBind U h64 tags C (Adv.bind PreOC))
    (fBind U h64 tags C (Adv.bind PreOC))
    (fun P y => badBind_prob_le U hbij h64 hL48 tags C (Adv.bind PreOC) P y)
    (((qa + 680 : ℕ) : ENNReal) * εBind K) fun G => ?_
  rw [jfCheckM_log]
  refine sum_gpos_le_of_split (fBind U h64 tags C (Adv.bind PreOC)) (εBind K)
    (fun P y => by unfold fBind; split_ifs <;> simp)
    (Adv.runLog G).2 ((PreOC (Adv.run G)).runLog G).2
    ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2
    qa (OC.runLog_length_le G Adv qa hAdv) 680
    (fun t ht => ?_) (isSqQ C) (fun P y hnsq => ?_)
    (sqCount_jfCheckV_le C G hC hC_link hL106 tags kJoint nttLog _) (qa + qPre + 8700)
  · rw [take_split3 _ _ _ t ht]
    unfold fBind
    split_ifs with hp
    · exfalso
      rcases hp with ⟨hnc, hnin, root, wc, htb, _⟩
      rw [hPre_no_trace (Adv.run G) G t ht (Adv.runLog G).2 hnc hnin] at htb
      cases htb
    · rfl
  · unfold fBind
    split_ifs with hp
    · exfalso
      rcases hp with ⟨_, _, root, wc, htb, _⟩
      have hs := isSqQ_of_traceBindAbs_some C P y root wc htb
      rw [hs] at hnsq
      cases hnsq
    · rfl

theorem wideHit_badFirst_prob_leM (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L) (tags : Role → MTag) (kJoint : Dig)
    (e2J nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    {β : Type} (Adv : OC (QB L) Dig β) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : β → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceFirstFromSq kJoint C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    prH (fun G => WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48))
        (BadFirst U hbij h64 hL48 tags kJoint e2J C (Adv.bind PreOC)) G
        ((jfCheckM (Adv.bind PreOC) tags kJoint nttLog).runLog G).2) ≤
      ((qa + 680 : ℕ) : ENNReal) * εFirst K := by
  refine wideHit_prob_le_pos (jfCheckM (Adv.bind PreOC) tags kJoint nttLog) (qa + qPre + 8700)
    (jfCheckM_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (C.widePtsF_injective (S_first hL48))
    (BadFirst U hbij h64 hL48 tags kJoint e2J C (Adv.bind PreOC))
    (fFirst U hbij h64 tags kJoint e2J C (Adv.bind PreOC))
    (fun P y => badFirst_prob_le U hbij h64 hL48 tags kJoint e2J C (Adv.bind PreOC) P y)
    (((qa + 680 : ℕ) : ENNReal) * εFirst K) fun G => ?_
  rw [jfCheckM_log]
  refine sum_gpos_le_of_split (fFirst U hbij h64 tags kJoint e2J C (Adv.bind PreOC)) (εFirst K)
    (fun P y => by unfold fFirst; split_ifs <;> simp)
    (Adv.runLog G).2 ((PreOC (Adv.run G)).runLog G).2
    ((jfCheckV tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2
    qa (OC.runLog_length_le G Adv qa hAdv) 680
    (fun t ht => ?_) (isSqQ C) (fun P y hnsq => ?_)
    (sqCount_jfCheckV_le C G hC hC_link hL106 tags kJoint nttLog _) (qa + qPre + 8700)
  · rw [take_split3 _ _ _ t ht]
    unfold fFirst
    split_ifs with hp
    · exfalso
      rcases hp with ⟨hnc, hnin, sd, c, htf, _⟩
      rw [hPre_no_trace (Adv.run G) G t ht (Adv.runLog G).2 hnc hnin] at htf
      cases htf
    · rfl
  · unfold fFirst
    split_ifs with hp
    · exfalso
      rcases hp with ⟨_, _, sd, c, htf, _⟩
      have hs := isSqQ_of_traceFirstFromSq_some C kJoint P y sd htf
      rw [hs] at hnsq
      cases hnsq
    · rfl

/-- **`ev_joint_prob_le` at any prover output type.** -/
theorem ev_jointM_prob_le (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L) (tags : Role → MTag)
    (kJoint : Dig) (e2J nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (hC : ∀ q, C.ldec q = ldecF R_J Ks_J L q)
    (hC_link : ∀ d it, (C.link d it).1 = it.1.1.nkey ∧ (C.link d it).2.1 = NIt.nbytes d it.1.1)
    {β : Type} (Adv : OC (QB L) Dig β) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : β → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre)
    (hPre_no_trace : ∀ segs G t (ht : t < ((PreOC segs).runLog G).2.length) (P : List (QB L × Dig)),
      noCollB (P ++ ((PreOC segs).runLog G).2.take t) = true →
      ((PreOC segs).runLog G).2[t].1 ∉ (P ++ ((PreOC segs).runLog G).2.take t).map Prod.fst →
      traceBindAbs C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none ∧
      traceFirstFromSq kJoint C (P ++ ((PreOC segs).runLog G).2.take t) ((PreOC segs).runLog G).2[t].1 = none) :
    let T := qa + qPre + 8700
    prH (Ev_jointM U hbij h64 hL48 tags kJoint e2J nttLog C (Adv.bind PreOC)) ≤
      ((qa + 680 : ℕ) : ENNReal) * εBind K +
      ((qa + 680 : ℕ) : ENNReal) * εFirst K +
      ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal)) := by
  intro T
  have h1 := wideHit_badBind_prob_leM U hbij h64 hL48 hL106 tags kJoint nttLog C hC hC_link Adv qa hAdv
    PreOC qPre hPre (fun segs G t ht P hnc hnin => (hPre_no_trace segs G t ht P hnc hnin).1)
  have h2 := wideHit_badFirst_prob_leM U hbij h64 hL48 hL106 tags kJoint e2J nttLog C hC hC_link Adv qa hAdv
    PreOC qPre hPre (fun segs G t ht P hnc hnin => (hPre_no_trace segs G t ht P hnc hnin).2)
  have h3 := collision_prob_le (jfCheckM (Adv.bind PreOC) tags kJoint nttLog) T
    (jfCheckM_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
  have h4 := freshHitQ_prob_le_gen (jfCheckM (Adv.bind PreOC) tags kJoint nttLog) T
    (jfCheckM_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (F_joint C) (fun n => 2 * n + 1) (card_F_joint_le C)
  have h5 := xEv_bound tags L h64 sJ.role (Adv.bind PreOC)
    (fun res => match res with | some (_, root, _, _) => root | none => zeroDig)
    (jfCheckV (L := L) tags kJoint nttLog) T
    (jfCheckM_bounded Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
  have hcov : Ev_jointM U hbij h64 hL48 tags kJoint e2J nttLog C (Adv.bind PreOC) = fun G =>
      WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (BadBind U h64 tags C (Adv.bind PreOC)) G
        ((jfCheckM (Adv.bind PreOC) tags kJoint nttLog).runLog G).2 ∨
      WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48))
        (BadFirst U hbij h64 hL48 tags kJoint e2J C (Adv.bind PreOC)) G
        ((jfCheckM (Adv.bind PreOC) tags kJoint nttLog).runLog G).2 ∨
      (∃ a ∈ OC.queries G (jfCheckM (Adv.bind PreOC) tags kJoint nttLog),
        ∃ b ∈ OC.queries G (jfCheckM (Adv.bind PreOC) tags kJoint nttLog), a ≠ b ∧ G a = G b) ∨
      FreshHitQ (F_joint C) ((jfCheckM (Adv.bind PreOC) tags kJoint nttLog).runLog G).2 ∨
      XEv tags L h64 sJ.role (Adv.bind PreOC)
        (fun res => match res with | some (_, root, _, _) => root | none => zeroDig)
        (jfCheckV (L := L) tags kJoint nttLog) G := rfl
  rw [hcov]
  refine le_trans (prH_or_le _ _) (le_trans (add_le_add h1
    (le_trans (prH_or_le _ _) (add_le_add h2
      (le_trans (prH_or_le _ _) (add_le_add h3
        (le_trans (prH_or_le _ _) (add_le_add h4 h5))))))) ?_)
  simp only [one_add_one_eq_two, add_assoc, le_refl]

end Bound

/-! ## 3. Agreement and the freeze -/

section Freeze

/-- Associativity of `OC.bind`. -/
theorem bind_assocA {I O α β γ : Type} (A : OC I O α) (f : α → OC I O β) (g : β → OC I O γ) :
    (A.bind f).bind g = A.bind (fun a => (f a).bind g) := by
  induction A with
  | ret a => rfl
  | ask i c ih =>
    show OC.ask i (fun o => ((c o).bind f).bind g) = OC.ask i (fun o => (c o).bind (fun a => (f a).bind g))
    congr 1
    funext o
    exact ih o

/-- **Replays of two continuations that agree at the run's result agree on every prefix of the run's log.** -/
theorem replay_bind_congr {I O α γ : Type} (G : I → O) (A : OC I O α) (k1 k2 : α → OC I O γ)
    (hk : k1 (A.run G) = k2 (A.run G)) :
    ∀ (P R : List (I × O)), P <+: (A.runLog G).2 ++ R → (A.bind k1).replay P = (A.bind k2).replay P := by
  induction A with
  | ret a =>
    intro P R _
    show (k1 a).replay P = (k2 a).replay P
    have : k1 a = k2 a := hk
    rw [this]
  | ask i c ih =>
    intro P R hP
    cases P with
    | nil => rfl
    | cons e rest =>
      have hP' : e :: rest <+: (i, G i) :: ((c (G i)).runLog G).2 ++ R := hP
      obtain ⟨hhd, htl⟩ := List.cons_prefix_cons.mp hP'
      show (((c e.2).bind k1).replay rest).map (fun r => (r.1, r.2 + 1)) =
        (((c e.2).bind k2).replay rest).map (fun r => (r.1, r.2 + 1))
      rw [hhd]
      rw [ih (G i) hk rest R htl]

/-- **The prover log of two such compositions agrees on every prefix of the run's log.** -/
theorem proverLog_bind_congr {I O α γ : Type} (G : I → O) (A : OC I O α) (k1 k2 : α → OC I O γ)
    (hk : k1 (A.run G) = k2 (A.run G)) (P R : List (I × O)) (hP : P <+: (A.runLog G).2 ++ R) :
    proverLog (A.bind k1) P = proverLog (A.bind k2) P := by
  unfold proverLog
  rw [replay_bind_congr G A k1 k2 hk P R hP]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

theorem wideHit_congrB {Q D : Type} (wd : Q → ℕ) (nx : Q → ℕ → D → Q)
    (B1 B2 : List (Q × D) → Q → List D → Prop) (H : Q → D) (Ls : List (Q × D))
    (hB : ∀ t y b, B1 (Ls.take t) y b → B2 (Ls.take t) y b) :
    WideHit wd nx B1 H Ls → WideHit wd nx B2 H Ls := by
  rintro ⟨t, e, h1, h2, h3, h4⟩
  exact ⟨t, e, h1, h2, h3, hB t _ _ h4⟩

/-- **Congruence of `Ev_jointM`**: two prefix computations with the same run at `G` and the same prover log on every
prefix of the checked run's log give the same event at `G`. -/
theorem ev_jointM_congr (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (M1 M2 : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig)
    (hrun : M1.runLog G = M2.runLog G)
    (hpl : ∀ t, proverLog M1 (((jfCheckM M2 tags kJoint nttLog).runLog G).2.take t) =
      proverLog M2 (((jfCheckM M2 tags kJoint nttLog).runLog G).2.take t)) :
    Ev_jointM U hbij h64 hL48 tags kJoint e2J nttLog C M1 G →
      Ev_jointM U hbij h64 hL48 tags kJoint e2J nttLog C M2 G := by
  have hr : M1.run G = M2.run G := by rw [← OC.runLog_fst, ← OC.runLog_fst, hrun]
  have hck : (jfCheckM M1 tags kJoint nttLog).runLog G = (jfCheckM M2 tags kJoint nttLog).runLog G := by
    refine Prod.ext ?_ ?_
    · rw [OC.runLog_fst, OC.runLog_fst]
      unfold jfCheckM
      rw [OC.run_bind, OC.run_bind, hr]
    · unfold jfCheckM
      rw [OC.runLog_bind, OC.runLog_bind, hr, hrun]
  have hq : ∀ (V : Option (Tr × Dig × List SiteJ × LaterP) → OC (QB L) Dig (Option Batch)),
      OC.queries G (M1.bind V) = OC.queries G (M2.bind V) := by
    intro V
    rw [OC.queries_bind, OC.queries_bind, hr]
    unfold OC.queries
    rw [hrun]
  unfold Ev_jointM
  dsimp only
  rw [hck, show OC.queries G (jfCheckM M1 tags kJoint nttLog) = OC.queries G (jfCheckM M2 tags kJoint nttLog) from
    hq _]
  rintro (h | h | h | h | h)
  · refine Or.inl (wideHit_congrB _ _ _ _ G _ (fun t y b hb => ?_) h)
    unfold BadBind at hb ⊢
    rw [← hpl t]
    exact hb
  · refine Or.inr (Or.inl (wideHit_congrB _ _ _ _ G _ (fun t y b hb => ?_) h))
    unfold BadFirst firstTauM at hb ⊢
    rw [← hpl t]
    exact hb
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    unfold XEv at h ⊢
    rw [← hr, ← hrun, ← hq]
    exact h

/-- **The adaptive prover's frames**: the prover with its statement dropped. -/
def advF {L : ℕ} {σ : Type} (A : OC (QB L) Dig (σ × List (List UInt8))) : OC (QB L) Dig (List (List UInt8)) :=
  A.bind fun o => OC.ret o.2

theorem advF_run {L : ℕ} {σ : Type} (A : OC (QB L) Dig (σ × List (List UInt8))) (G : QB L → Dig) :
    (advF A).run G = (A.run G).2 := by
  unfold advF
  rw [OC.run_bind]
  rfl

/-- The fixed-statement composition is a composition over the adaptive prover. -/
theorem advF_bind {L : ℕ} {σ : Type} (A : OC (QB L) Dig (σ × List (List UInt8)))
    (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (s : σ) :
    (advF A).bind (fun fs => PreOC (s, fs)) = A.bind (fun o => PreOC (s, o.2)) := by
  unfold advF
  rw [bind_assocA]
  rfl

/-- At an oracle where the prover states `s`, the frozen composition has the adaptive composition's log. -/
theorem advF_bind_runLog {L : ℕ} {σ : Type} (A : OC (QB L) Dig (σ × List (List UInt8)))
    (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (s : σ)
    (G : QB L → Dig) (hs : (A.run G).1 = s) :
    ((advF A).bind (fun fs => PreOC (s, fs))).runLog G = (A.bind PreOC).runLog G := by
  have hk : PreOC (s, (A.run G).2) = PreOC (A.run G) := by
    rw [← hs]
  rw [advF_bind]
  refine Prod.ext ?_ ?_
  · rw [OC.runLog_fst, OC.runLog_fst, OC.run_bind, OC.run_bind, hk]
  · rw [OC.runLog_bind, OC.runLog_bind, hk]

/-- **THE FREEZE**: at an oracle `G` where the prover `A` states `s`, the fixed-statement event at
`(advF A, fun fs => PreOC (s, fs))` implies the adaptive event at `A.bind PreOC`. -/
theorem ev_joint_freeze (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) {σ : Type}
    (A : OC (QB L) Dig (σ × List (List UInt8)))
    (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (s : σ)
    (G : QB L → Dig) (hs : (A.run G).1 = s) :
    Ev_joint U hbij h64 hL48 tags kJoint e2J nttLog C (advF A) (fun fs => PreOC (s, fs)) G →
      Ev_jointM U hbij h64 hL48 tags kJoint e2J nttLog C (A.bind PreOC) G := by
  intro h
  rw [ev_joint_iff_M] at h
  refine ev_jointM_congr U hbij h64 hL48 tags kJoint e2J nttLog C _ _ G
    (advF_bind_runLog A PreOC s G hs) (fun t => ?_) h
  have hk : PreOC (s, (A.run G).2) = PreOC (A.run G) := by
    rw [← hs]
  rw [advF_bind]
  refine proverLog_bind_congr G A _ _ hk _
    (((PreOC (A.run G)).runLog G).2 ++
      ((jfCheckV tags kJoint nttLog ((PreOC (A.run G)).run G)).runLog G).2) ?_
  refine (List.take_prefix t _).trans ?_
  unfold jfCheckM
  rw [OC.runLog_bind, OC.runLog_bind, OC.run_bind, List.append_assoc]

end Freeze

/-! ## Non-vacuity -/

/-- The component's non-vacuity is `FirstJointJCov`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} :=
  ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA
