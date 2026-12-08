/-
Profile J v2 (D109), the reduction lane, FINDING 24 (the adaptive census at S), step 1: **S's joint first-rung cover
event at any prover output type, and its freeze from a fixed statement to the adaptive prover** (the twin of
`EvJointA` at S's authenticator contract and extracted tables).

* `jfCheckMA`, `Ev_jointMS`: `CenFjEvSJ.Ev_jointS` read through the composed prefix computation `M = Adv.bind PreOC`
  only (`ev_jointS_iff_MS`: by definition).
* `wideHit_badBindT_prob_leM`, `wideHit_badFirstT_prob_leM`, **`ev_jointMS_prob_le`**: `CenFjEvSJ.ev_jointS_prob_le`
  for a prover `Adv : OC _ _ β` of ANY output type; same bound, same proof.
* **`ev_jointMS_congr`**, **`ev_jointS_freeze`**: at an oracle `G` where the prover `A` states `s`, the
  fixed-statement event at `(advF A, fun fs => PreOC (s, fs))` implies the adaptive event at `A.bind PreOC`
  (`EvJointA`'s generic `advF`, `proverLog_bind_congr`, `wideHit_congrB` reused).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `CenFjBadSJ`'s (the bad bind event needs a fresh query; failure
control: it needs a collision-free log).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFjEvSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvJointA
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointAS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF forestOC fLen)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ ldecF)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ s2J)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjOCSJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjBadSJ hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenFjEvSJ (Ev_jointS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (XEvS xEvS_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (jointSrcVS jointSrcUS Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF advF_bind advF_bind_runLog proverLog_bind_congr
  wideHit_congrB)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open scoped ENNReal
open Finset

/-! ## 1. The event through the composed prefix computation -/

section Ev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- `jfCheckOCA` over a composed prefix computation `M`. -/
def jfCheckMA {L : ℕ} (au : AuOC L) (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) : OC (QB L) Dig (Option Batch) :=
  M.bind (jfCheckVA au tags kJoint nttLog)

/-- **`Ev_jointS` read through `M = Adv.bind PreOC` only.** -/
def Ev_jointMS (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (au : AuOC L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (M : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig) : Prop :=
  let r_xev : Option (Tr × Dig × List SiteJ × LaterP) → Dig :=
    fun res => match res with | some (_, root, _, _) => root | none => zeroDig
  let V_xev := jfCheckVA au tags kJoint nttLog
  let Ls := (jfCheckMA au M tags kJoint nttLog).runLog G |>.2
  WideHit (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (BadBindT U (jointSrcVS tags L h64 hr) tags C M) G Ls ∨
  WideHit (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (BadFirstT U hbij (jointSrcVS tags L h64 hr)
      (jointSrcUS tags L h64 U hr) (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) hL48
      tags kJoint e2J C M) G Ls ∨
  (∃ a ∈ OC.queries G (jfCheckMA au M tags kJoint nttLog),
    ∃ b ∈ OC.queries G (jfCheckMA au M tags kJoint nttLog), a ≠ b ∧ G a = G b) ∨
  FreshHitQ (F_joint C) Ls ∨
  XEvS tags L h64 sJ.role sJ.lanes hr M r_xev V_xev G

/-- The fixed-type event is the composed one, by definition. -/
theorem ev_jointS_iff_MS (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (au : AuOC L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (Adv : OC (QB L) Dig (List (List UInt8)))
    (PreOC : List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig) :
    Ev_jointS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C Adv PreOC G ↔
      Ev_jointMS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C (Adv.bind PreOC) G :=
  Iff.rfl

end Ev

/-! ## 2. The bound at any prover output type -/

section Bound

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

theorem jfCheckMA_bounded {L : ℕ} {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq)
    {β : Type} (Adv : OC (QB L) Dig β) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (PreOC : β → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (qPre : ℕ) (hPre : ∀ segs, (PreOC segs).Bounded qPre) (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) :
    (jfCheckMA au (Adv.bind PreOC) tags kJoint nttLog).Bounded (qa + qPre + 8700) := by
  unfold jfCheckMA
  exact OC.Bounded.bind (OC.Bounded.bind hAdv hPre) (fun res => jfCheckVA_bounded ac tags kJoint nttLog res)

theorem jfCheckMA_log {L : ℕ} (au : AuOC L) {β : Type} (Adv : OC (QB L) Dig β)
    (PreOC : β → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (tags : Role → MTag) (kJoint : Dig) (nttLog : ℕ) (G : QB L → Dig) :
    ((jfCheckMA au (Adv.bind PreOC) tags kJoint nttLog).runLog G).2 =
      (Adv.runLog G).2 ++ ((PreOC (Adv.run G)).runLog G).2 ++
        ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2 := by
  simp only [jfCheckMA, OC.runLog_bind, OC.run_bind, List.append_assoc]

theorem wideHit_badBindT_prob_leM (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K) (hL48 : 48 ≤ L)
    (hL106 : 106 ≤ L) {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (tags : Role → MTag)
    (kJoint : Dig) (nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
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
        (BadBindT U Vt tags C (Adv.bind PreOC)) G
        ((jfCheckMA au (Adv.bind PreOC) tags kJoint nttLog).runLog G).2) ≤
      ((qa + 680 : ℕ) : ENNReal) * εBind K := by
  refine wideHit_prob_le_pos (jfCheckMA au (Adv.bind PreOC) tags kJoint nttLog) (qa + qPre + 8700)
    (jfCheckMA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (C.wdF (S_bind hL48)) (C.nxF (S_bind hL48)) (C.widePtsF_injective (S_bind hL48))
    (BadBindT U Vt tags C (Adv.bind PreOC))
    (fBindT U Vt tags C (Adv.bind PreOC))
    (fun P y => badBindT_prob_le U hbij Vt hL48 tags C (Adv.bind PreOC) P y)
    (((qa + 680 : ℕ) : ENNReal) * εBind K) fun G => ?_
  rw [jfCheckMA_log]
  refine sum_gpos_le_of_split (fBindT U Vt tags C (Adv.bind PreOC)) (εBind K)
    (fun P y => by unfold fBindT; split_ifs <;> simp)
    (Adv.runLog G).2 ((PreOC (Adv.run G)).runLog G).2
    ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2
    qa (OC.runLog_length_le G Adv qa hAdv) 680
    (fun t ht => ?_) (isSqQ C) (fun P y hnsq => ?_)
    (sqCount_jfCheckVA_le ac C G hC hC_link hL106 tags kJoint nttLog _) (qa + qPre + 8700)
  · rw [EvJointA.take_split3 _ _ _ t ht]
    unfold fBindT
    split_ifs with hp
    · exfalso
      rcases hp with ⟨hnc, hnin, root, wc, htb, _⟩
      rw [hPre_no_trace (Adv.run G) G t ht (Adv.runLog G).2 hnc hnin] at htb
      cases htb
    · rfl
  · unfold fBindT
    split_ifs with hp
    · exfalso
      rcases hp with ⟨_, _, root, wc, htb, _⟩
      have hs := isSqQ_of_traceBindAbs_some C P y root wc htb
      rw [hs] at hnsq
      cases hnsq
    · rfl

theorem wideHit_badFirstT_prob_leM (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (Vt : List (QB L × Dig) → Dig → (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K)
    (Ut : List (QB L × Dig) → Dig → Fin (2 ^ sJ.codeLog) → K)
    (Vw : List (QB L × Dig) → Dig → (Fin s2J.rowVars → Bool) → Fin (2 ^ s2J.codeLog) → K) (hL48 : 48 ≤ L)
    (hL106 : 106 ≤ L) {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq) (tags : Role → MTag)
    (kJoint : Dig) (e2J nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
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
        (BadFirstT U hbij Vt Ut Vw hL48 tags kJoint e2J C (Adv.bind PreOC)) G
        ((jfCheckMA au (Adv.bind PreOC) tags kJoint nttLog).runLog G).2) ≤
      ((qa + 680 : ℕ) : ENNReal) * εFirst K := by
  refine wideHit_prob_le_pos (jfCheckMA au (Adv.bind PreOC) tags kJoint nttLog) (qa + qPre + 8700)
    (jfCheckMA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (C.wdF (S_first hL48)) (C.nxF (S_first hL48)) (C.widePtsF_injective (S_first hL48))
    (BadFirstT U hbij Vt Ut Vw hL48 tags kJoint e2J C (Adv.bind PreOC))
    (fFirstT U hbij Vt Ut Vw tags kJoint e2J C (Adv.bind PreOC))
    (fun P y => badFirstT_prob_le U hbij Vt Ut Vw hL48 tags kJoint e2J C (Adv.bind PreOC) P y)
    (((qa + 680 : ℕ) : ENNReal) * εFirst K) fun G => ?_
  rw [jfCheckMA_log]
  refine sum_gpos_le_of_split (fFirstT U hbij Vt Ut Vw tags kJoint e2J C (Adv.bind PreOC)) (εFirst K)
    (fun P y => by unfold fFirstT; split_ifs <;> simp)
    (Adv.runLog G).2 ((PreOC (Adv.run G)).runLog G).2
    ((jfCheckVA au tags kJoint nttLog ((PreOC (Adv.run G)).run G)).runLog G).2
    qa (OC.runLog_length_le G Adv qa hAdv) 680
    (fun t ht => ?_) (isSqQ C) (fun P y hnsq => ?_)
    (sqCount_jfCheckVA_le ac C G hC hC_link hL106 tags kJoint nttLog _) (qa + qPre + 8700)
  · rw [EvJointA.take_split3 _ _ _ t ht]
    unfold fFirstT
    split_ifs with hp
    · exfalso
      rcases hp with ⟨hnc, hnin, sd, c, htf, _⟩
      rw [hPre_no_trace (Adv.run G) G t ht (Adv.runLog G).2 hnc hnin] at htf
      cases htf
    · rfl
  · unfold fFirstT
    split_ifs with hp
    · exfalso
      rcases hp with ⟨_, _, sd, c, htf, _⟩
      have hs := isSqQ_of_traceFirstFromSq_some C kJoint P y sd htf
      rw [hs] at hnsq
      cases hnsq
    · rfl

/-- **`CenFjEvSJ.ev_jointS_prob_le` FOR A PROVER OF ANY OUTPUT TYPE** (same bound). -/
theorem ev_jointMS_prob_le (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hL106 : 106 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L)
    (hL2 : 32 + 8 * s2J.lanes ≤ L) {au : AuOC L} {lr : LeafRule} {oq : OqF L} (ac : AuContract au lr oq)
    (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ) {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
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
    prH (Ev_jointMS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C (Adv.bind PreOC)) ≤
      ((qa + 680 : ℕ) : ENNReal) * εBind K +
      ((qa + 680 : ℕ) : ENNReal) * εFirst K +
      ((T * (T - 1) / 2 : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      ((∑ t ∈ Finset.range T, (2 * t + 1) : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal) +
      (collBound T Dig + ((2 * T * T + 2 * T : ℕ) : ENNReal) / (Fintype.card Dig : ENNReal)) := by
  intro T
  have h1 := wideHit_badBindT_prob_leM U hbij (jointSrcVS tags L h64 hr) hL48 hL106 ac tags kJoint nttLog C hC
    hC_link Adv qa hAdv PreOC qPre hPre (fun segs G t ht P hnc hnin => (hPre_no_trace segs G t ht P hnc hnin).1)
  have h2 := wideHit_badFirstT_prob_leM U hbij (jointSrcVS tags L h64 hr) (jointSrcUS tags L h64 U hr)
    (Vw2AS tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2) hL48 hL106 ac tags kJoint e2J nttLog
    C hC hC_link Adv qa hAdv PreOC qPre hPre (fun segs G t ht P hnc hnin => (hPre_no_trace segs G t ht P hnc hnin).2)
  have h3 := collision_prob_le (jfCheckMA au (Adv.bind PreOC) tags kJoint nttLog) T
    (jfCheckMA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
  have h4 := freshHitQ_prob_le_gen (jfCheckMA au (Adv.bind PreOC) tags kJoint nttLog) T
    (jfCheckMA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
    (F_joint C) (fun n => 2 * n + 1) (card_F_joint_le C)
  have h5 := xEvS_bound tags L h64 sJ.role sJ.lanes hr (Adv.bind PreOC)
    (fun res => match res with | some (_, root, _, _) => root | none => zeroDig)
    (jfCheckVA au tags kJoint nttLog) T
    (jfCheckMA_bounded ac Adv qa hAdv PreOC qPre hPre tags kJoint nttLog)
  refine le_trans (prH_or_le _ _) (le_trans (add_le_add h1
    (le_trans (prH_or_le _ _) (add_le_add h2
      (le_trans (prH_or_le _ _) (add_le_add h3
        (le_trans (prH_or_le _ _) (add_le_add h4 h5))))))) ?_)
  simp only [one_add_one_eq_two, add_assoc, le_refl]

end Bound

/-! ## 3. Agreement and the freeze -/

section Freeze

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **Congruence of `Ev_jointMS`**: two prefix computations with the same run log at `G` and the same prover log on
every prefix of the checked run's log give the same event at `G`. -/
theorem ev_jointMS_congr (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (au : AuOC L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig)
    (M1 M2 : OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (G : QB L → Dig)
    (hrun : M1.runLog G = M2.runLog G)
    (hpl : ∀ t, proverLog M1 (((jfCheckMA au M2 tags kJoint nttLog).runLog G).2.take t) =
      proverLog M2 (((jfCheckMA au M2 tags kJoint nttLog).runLog G).2.take t)) :
    Ev_jointMS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C M1 G →
      Ev_jointMS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C M2 G := by
  have hr' : M1.run G = M2.run G := by rw [← OC.runLog_fst, ← OC.runLog_fst, hrun]
  have hck : (jfCheckMA au M1 tags kJoint nttLog).runLog G = (jfCheckMA au M2 tags kJoint nttLog).runLog G := by
    refine Prod.ext ?_ ?_
    · rw [OC.runLog_fst, OC.runLog_fst]
      unfold jfCheckMA
      rw [OC.run_bind, OC.run_bind, hr']
    · unfold jfCheckMA
      rw [OC.runLog_bind, OC.runLog_bind, hr', hrun]
  have hq : ∀ (V : Option (Tr × Dig × List SiteJ × LaterP) → OC (QB L) Dig (Option Batch)),
      OC.queries G (M1.bind V) = OC.queries G (M2.bind V) := by
    intro V
    rw [OC.queries_bind, OC.queries_bind, hr']
    unfold OC.queries
    rw [hrun]
  unfold Ev_jointMS
  dsimp only
  rw [hck, show OC.queries G (jfCheckMA au M1 tags kJoint nttLog) = OC.queries G (jfCheckMA au M2 tags kJoint nttLog)
    from hq _]
  rintro (h | h | h | h | h)
  · refine Or.inl (wideHit_congrB _ _ _ _ G _ (fun t y b hb => ?_) h)
    unfold BadBindT at hb ⊢
    rw [← hpl t]
    exact hb
  · refine Or.inr (Or.inl (wideHit_congrB _ _ _ _ G _ (fun t y b hb => ?_) h))
    unfold BadFirstT firstTauMT at hb ⊢
    rw [← hpl t]
    exact hb
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    unfold XEvS at h ⊢
    rw [← hr', ← hrun, ← hq]
    exact h

/-- **THE FREEZE AT S**: at an oracle `G` where the prover `A` states `s`, the fixed-statement event at
`(advF A, fun fs => PreOC (s, fs))` implies the adaptive event at `A.bind PreOC`. -/
theorem ev_jointS_freeze (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {L : ℕ} (h64 : 64 ≤ L) (hL48 : 48 ≤ L) (hr : 32 + 8 * sJ.lanes ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (au : AuOC L) (tags : Role → MTag) (kJoint : Dig) (e2J nttLog : ℕ)
    {ι : Type} (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) {σ : Type}
    (A : OC (QB L) Dig (σ × List (List UInt8)))
    (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) (s : σ)
    (G : QB L → Dig) (hs : (A.run G).1 = s) :
    Ev_jointS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C (advF A) (fun fs => PreOC (s, fs)) G →
      Ev_jointMS U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C (A.bind PreOC) G := by
  intro h
  rw [ev_jointS_iff_MS] at h
  refine ev_jointMS_congr U hbij h64 hL48 hr hL2 au tags kJoint e2J nttLog C _ _ G
    (advF_bind_runLog A PreOC s G hs) (fun t => ?_) h
  have hk : PreOC (s, (A.run G).2) = PreOC (A.run G) := by
    rw [← hs]
  rw [advF_bind]
  refine proverLog_bind_congr G A _ _ hk _
    (((PreOC (A.run G)).runLog G).2 ++
      ((jfCheckVA au tags kJoint nttLog ((PreOC (A.run G)).run G)).runLog G).2) ?_
  refine (List.take_prefix t _).trans ?_
  unfold jfCheckMA
  rw [OC.runLog_bind, OC.runLog_bind, OC.run_bind, List.append_assoc]

end Freeze

/-! ## Non-vacuity -/

/-- The component's non-vacuity is `CenFjBadSJ`'s (the bad bind event needs a fresh query; failure control: a
collision-free log). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := CenFjBadSJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := CenFjBadSJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointAS
