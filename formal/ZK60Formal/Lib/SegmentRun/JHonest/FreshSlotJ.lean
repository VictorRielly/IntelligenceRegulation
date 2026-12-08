/-
J8 completeness, the squeeze-freshness premise, part 8 (item 2 of the session-41 plan, piece (d), first part): **the
exact counter discipline of the slot loops**, prover and verifier.

Every slot, on either side, advances the run transcript by exactly `slotSq P s = draws + 1 + slotN P s` squeezes: the
draws, the CFS challenge, one challenge per sumcheck round. The prover's two inner forks (the routing draws, re-drawn
by the slot; the sumcheck challenges, re-derived from the transcript before the rounds) replay squeezes the main line
also makes, so they end no later than the main line (`discX_fork`, `discX_side`).

* `discX_err`, `discX_post`, `discX_fork`, **`discX_side`** (a side replay from an EARLIER transcript, ending no later
  than the current one), `discX_d_of_ok`, `opSq_append`, `opSq_scOps`;
* prover: `discX_scProveOC`, `discX_scChalOC`, `scProveOC_len_run`, `slotFin_tr`, **`discX_slotProveOC`**,
  `jStTail_tr`, **`discX_jStSlotProveOC`**, `discX_ownedSlotOC`, `discX_advanceOC`, **`discX_proveLoopOC`**
  (`loopSq P elog m s`);
* verifier: `jcScVerifyOC_ok_len`, `jcJStSlotStepX_okD`, **`discX_jcStSlotStepOC`**, **`discX_jcStSlotsLoopOC`** (the
  same `loopSq` over the slot list's length): so the prover loop's fork and the verifier loop's re-run from the same
  transcript end at the SAME counter whenever the prover produced as many slots as the verifier reads.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): an empty slot loop advances nothing; failure control: a loop of one slot
with one draw advances at least one (`loopSq` is not identically `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshStepJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLSlot
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLStSlots

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshSlotJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (jSlotClaims)
open ZK60.HonestClassify (SlotData WProver slotN)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (OwnedRun SlotRun)
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcScVerifyOC jcSlotStepX jcClaimed)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP repP_scVerify jcSlotStepX_okD)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind AllRet)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (scProveOC scChalOC scProveOC_len slotFin slotProveOC jStRouteX jStTail
  jStSlotProveOC ownedSlotOC advanceOC proveLoopOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotStepOC jcStSlotsLoopOC jcJStSlotStepX jcStRouteX)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. More composition -/

section Gen

variable {L : ℕ} {α β γ : Type} {k : Option Dig} {G : QB L → Dig}

/-- A result that names no counter is exactly disciplined at every advance. -/
theorem discX_err {n d : ℕ} {ctr : α → Option ℕ} (a : α) (h : ctr a = none) :
    DiscX k G n d ctr (OC.ret a : OC (QB L) Dig α) := fun m hm => by
  change ctr a = some m at hm
  rw [h] at hm
  cases hm

/-- **A pure post-processing** keeps the exact discipline when the new counter is the old one. -/
theorem discX_post {n d : ℕ} {cA : α → Option ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} (post : α → β)
    (h : DiscX k G n d cA A) (hc : ∀ m, cB (post (A.run G)) = some m → cA (A.run G) = some m) :
    DiscX k G n d cB (A.bind fun x => .ret (post x)) := by
  intro m hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  have hq : (OC.queries G (OC.ret (post (A.run G)) : OC (QB L) Dig β)).length = 0 := rfl
  rw [hq] at hw ⊢
  obtain ⟨h1, h2, h3⟩ := h m (hc m hm) (by omega)
  exact ⟨h1, by omega, logBelow_bind h3 (logBelow_ret _)⟩

/-- **An exact fork**: `A` from `n` (advance `d1`, transcript dropped), then `f` from the SAME `n`, advancing `d2 ≥ d1`. -/
theorem discX_fork {n d1 d2 : ℕ} {c : α → ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : DiscX k G n d1 (fun a => some (c a)) A) (hf : DiscX k G n d2 cB (f (A.run G))) (hd : d1 ≤ d2) :
    DiscX k G n d2 cB (A.bind f) := by
  intro m' hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  obtain ⟨h1, h2, h3⟩ := hA _ rfl (by omega)
  obtain ⟨h4, h5, h6⟩ := hf m' hm (by omega)
  exact ⟨h4, by omega, logBelow_bind (logBelow_mono (by omega) h3) h6⟩

/-- **A side replay**: `A` from `n` (advance `d1`), then `B` from the SAME `n` (advance `d2 ≤ d1`, transcript dropped),
then `f` from `A`'s end. -/
theorem discX_side {n d1 d2 d3 : ℕ} {c : α → ℕ} {cb : β → ℕ} {cC : γ → Option ℕ} {A : OC (QB L) Dig α}
    {B : α → OC (QB L) Dig β} {f : α → β → OC (QB L) Dig γ}
    (hA : DiscX k G n d1 (fun a => some (c a)) A) (hB : DiscX k G n d2 (fun b => some (cb b)) (B (A.run G)))
    (hd : d2 ≤ d1) (hf : DiscX k G (c (A.run G)) d3 cC (f (A.run G) ((B (A.run G)).run G))) :
    DiscX k G n (d1 + d3) cC (A.bind fun a => (B a).bind fun b => f a b) := by
  intro m hm hw
  rw [OC.run_bind, OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append, OC.queries_bind, List.length_append] at hw ⊢
  obtain ⟨h1, h2, h3⟩ := hA _ rfl (by omega)
  obtain ⟨h4, h5, h6⟩ := hB _ rfl (by omega)
  obtain ⟨h7, h8, h9⟩ := hf m hm (by rw [h1]; omega)
  refine ⟨by omega, by omega, logBelow_bind (logBelow_mono (by omega) h3) ?_⟩
  exact logBelow_bind (logBelow_mono (by omega) h6) h9

/-- The advance may be read off an accepted result. -/
theorem discX_d_of_ok {n d d' : ℕ} {ctr : α → Option ℕ} {A : OC (QB L) Dig α} (h : DiscX k G n d' ctr A)
    (hd : ∀ m, ctr (A.run G) = some m → d' = d) : DiscX k G n d ctr A := fun m hm hw => by
  have := hd m hm
  subst this
  exact h m hm hw

end Gen

theorem opSq_append : ∀ (a b : List Op), opSq (a ++ b) = opSq a + opSq b
  | [], b => by simp [opSq]
  | .absorb _ _ :: a, b => by simp only [List.cons_append, opSq]; exact opSq_append a b
  | .squeeze :: a, b => by simp only [List.cons_append, opSq]; rw [opSq_append a b]; omega

/-- **A sumcheck's replay squeezes once per round.** -/
theorem opSq_scOps : ∀ (rounds : List (List Fp2)), opSq (scOps rounds) = rounds.length
  | [] => rfl
  | s :: ss => by
    have h : scOps (s :: ss) = [Op.absorb scLabel (s.flatMap Fp2.toBytes), Op.squeeze] ++ scOps ss := by
      simp only [scOps, List.flatMap_cons]
    rw [h, opSq_append, opSq_scOps ss, List.length_cons]
    simp only [opSq]
    omega

theorem allRet_run {I O α : Type} {P : α → Prop} (f : I → O) : ∀ {A : OC I O α}, AllRet P A → P (A.run f)
  | .ret _, h => h
  | .ask i c, h => allRet_run f (A := c (f i)) (h (f i))

/-! ## 2. The prover's slot -/

/-- One slot's squeezes: the draws, the CFS challenge, one per sumcheck round. -/
def slotSq (P : BlockParams) (s : ℕ) : ℕ := P.draws s + 1 + slotN P s

/-- A slot loop's squeezes, slots `s, …, s + m − 1`. -/
def loopSq (P : BlockParams) (elog : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, s => slotSq (atLog P (elog s)) s + loopSq P elog m (s + 1)

section Prover

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

theorem discX_scProveOC : ∀ (n : ℕ) (p : WProver n) (t : Tr),
    DiscX k G t.counter.toNat n (fun r : List (List Fp2) × Tr => some r.2.counter.toNat) (scProveOC n p t)
  | 0, _, t => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | n + 1, p, t => by
    rw [scProveOC]
    refine discX_d_eq (show 0 + (1 + (n + 0)) = n + 1 by omega) (discX_bindT (discX_jcAbOC G k h47 t _ _) ?_)
    refine discX_bindT (discX_jcSqOC G k h47 _) (discX_bindT (discX_scProveOC n _ _) ?_)
    exact discX_ret _ fun _ hm => (Option.some.inj hm).symm

theorem discX_scChalOC : ∀ (rounds : List (List Fp2)) (t : Tr),
    DiscX k G t.counter.toNat rounds.length (fun r : List Fp2 × Tr => some r.2.counter.toNat) (scChalOC rounds t)
  | [], t => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | s :: ss, t => by
    rw [scChalOC]
    refine discX_d_eq (show 0 + (1 + (ss.length + 0)) = (s :: ss).length by simp only [List.length_cons]; omega)
      (discX_bindT (discX_jcAbOC G k h47 t _ _) ?_)
    refine discX_bindT (discX_jcSqOC G k h47 _) (discX_bindT (discX_scChalOC ss _) ?_)
    exact discX_ret _ fun _ hm => (Option.some.inj hm).symm

omit h47 in
theorem scProveOC_len_run (n : ℕ) (p : WProver n) (t : Tr) : ((scProveOC (L := L) n p t).run G).1.length = n :=
  allRet_run G (scProveOC_len n p t)

omit h47 in
theorem slotFin_tr (P : BlockParams) (s : ℕ) (acc : Acc) (draws : List Fp2) (df : SlotDef) (c sc : Fp2)
    (rounds : List (List Fp2)) (rho terms : List Fp2) (t6 : Tr) (x : SlotProof × SlotRec × Acc × Tr)
    (h : slotFin P s acc draws df c sc rounds rho terms t6 = .ok x) : x.2.2.2 = t6 := by
  unfold slotFin at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          rfl

/-- **One slot of the prover advances exactly `slotSq`.** -/
theorem discX_slotProveOC (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) :
    DiscX k G t.counter.toNat (slotSq P s) (eC fun r : SlotProof × SlotRec × Acc × Tr => r.2.2.2.counter.toNat)
      (slotProveOC P D s hist acc t) := by
  unfold slotProveOC slotSq
  refine discX_d_eq (show P.draws s + (0 + (1 + (0 + (slotN P s + (0 + 0))))) = P.draws s + 1 + slotN P s by omega)
    (discX_bindT (discX_jcChVecOC G k h47 t _) ?_)
  split
  · exact discX_err _ rfl
  · refine discX_bindT (discX_jcAbOC G k h47 _ _ _) (discX_bindT (discX_jcSqOC G k h47 _) ?_)
    split
    · exact discX_err _ rfl
    · refine discX_bindT (discX_jcAbOC G k h47 _ _ _) ?_
      refine discX_side (discX_scProveOC G k h47 _ _ _)
        (discX_d_eq (scProveOC_len_run G _ _ _) (discX_scChalOC G k h47 _ _)) le_rfl ?_
      refine discX_bindT (discX_jcAbOC G k h47 _ _ _) ?_
      refine discX_ret _ fun m hm => ?_
      revert hm
      generalize hx : slotFin _ _ _ _ _ _ _ _ _ _ _ = x
      cases x with
      | error e => intro hm; cases hm
      | ok v => intro hm; rw [← slotFin_tr _ _ _ _ _ _ _ _ _ _ _ v hx]; exact (Option.some.inj hm).symm

omit h47 in
theorem jStTail_tr (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (x : Except Unit (SlotProof × SlotRec × Acc × Tr)) (y : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStTail P sel s hist acc x = .ok y) : ∃ v, x = .ok v ∧ y.2.2.2.2 = v.2.2.2 := by
  unfold jStTail at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨_, rfl, rfl⟩

/-- **A J stage slot of the prover advances exactly `slotSq`**: the routing draws are a fork the slot re-draws. -/
theorem discX_jStSlotProveOC (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (t : Tr) :
    DiscX k G t.counter.toNat (slotSq P s)
      (eC fun r : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr => r.2.2.2.2.counter.toNat)
      (jStSlotProveOC P D sel s hist acc t) := by
  unfold jStSlotProveOC
  refine discX_fork (discX_jcChVecOC G k h47 t _) ?_ (by unfold slotSq; omega)
  split
  · exact discX_err _ rfl
  · refine discX_post _ (discX_slotProveOC G k h47 P D s hist acc t) fun m hm => ?_
    revert hm
    generalize hy : jStTail P sel s hist acc ((slotProveOC (L := L) P D s hist acc t).run G) = y
    cases y with
    | error e => intro hm; cases hm
    | ok v =>
      intro hm
      obtain ⟨w, hw, he⟩ := jStTail_tr P sel s hist acc _ v hy
      rw [hw]
      change some w.2.2.2.counter.toNat = some m
      rw [← he]
      exact hm

omit h47 in
theorem eC_bind_slot (x : Except Unit SlotRun) (F : SlotRun → Except Unit OwnedRun)
    (hF : ∀ r o, F r = .ok o → o.slot = r) (m : ℕ)
    (h : eC (fun o : OwnedRun => o.slot.2.2.2.2.counter.toNat) (x >>= F) = some m) :
    eC (fun r : SlotRun => r.2.2.2.2.counter.toNat) x = some m := by
  cases x with
  | error e => cases h
  | ok r =>
    change eC _ (F r) = some m at h
    cases hF' : F r with
    | error e => rw [hF'] at h; cases h
    | ok o => rw [hF'] at h; rw [← hF r o hF']; exact h

/-- The owned slot advances exactly `slotSq`. -/
theorem discX_ownedSlotOC (P : BlockParams) (D : Fp2 → SlotData P) (plane : List Fp) (stage : Stage) (lane : Lane)
    (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) :
    DiscX k G tr.counter.toNat (slotSq P s) (eC fun o : OwnedRun => o.slot.2.2.2.2.counter.toNat)
      (ownedSlotOC P D plane stage lane s hist acc tr pairs census) := by
  unfold ownedSlotOC
  split
  · exact discX_err _ rfl
  · refine discX_post _ (discX_jStSlotProveOC G k h47 _ _ _ _ _ _ _) fun m hm => eC_bind_slot _ _ ?_ m hm
    intro r o h
    obtain ⟨checked, -, h⟩ := ex_bind_ok h
    obtain ⟨c, -, h⟩ := ex_bind_ok h
    cases h
    rfl

/-- **One step of the prover's slot loop advances exactly `slotSq`.** -/
theorem discX_advanceOC (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) (s : ℕ) (before : SlotCursor) :
    DiscX k G before.tr.counter.toNat (slotSq (atLog P (elog s)) s)
      (eC fun p : SlotProof × SlotCursor => p.2.tr.counter.toNat)
      (advanceOC P elog sel D prepared stage beta gamma alpha s before) := by
  unfold advanceOC
  split
  · refine discX_post _ (discX_jStSlotProveOC G k h47 _ _ _ _ _ _ _) fun m hm => ?_
    revert hm
    cases ((jStSlotProveOC (L := L) (atLog P (elog s)) (D s Fp2.zero) none s
      (histOf beta gamma alpha before.recs) before.acc before.tr).run G) with
    | error e => intro hm; cases hm
    | ok r => intro hm; exact hm
  · refine discX_post _ (discX_ownedSlotOC G k h47 _ _ _ _ _ _ _ _ _ _ _) fun m hm => ?_
    revert hm
    generalize (ownedSlotOC (L := L) _ _ _ _ _ _ _ _ _ _ _).run G = y
    cases y with
    | error e => intro hm; cases hm
    | ok r => intro hm; exact hm

/-- **The prover's slot loop advances exactly `loopSq`.** -/
theorem discX_proveLoopOC (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (beta gamma alpha : Fp2) : ∀ (m s : ℕ) (st : SlotCursor),
    DiscX k G st.tr.counter.toNat (loopSq P elog m s)
      (eC fun r : List SlotProof × SlotCursor => r.2.tr.counter.toNat)
      (proveLoopOC P elog sel D prepared stage beta gamma alpha m s st)
  | 0, s, st => by
    rw [proveLoopOC]
    exact discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | m + 1, s, st => by
    rw [proveLoopOC]
    refine discX_d_eq (show slotSq (atLog P (elog s)) s + (loopSq P elog m (s + 1) + 0) = loopSq P elog (m + 1) s by
      simp only [loopSq, Nat.add_zero]) (discX_ebind (discX_advanceOC G k h47 P elog sel D prepared stage beta gamma alpha s st)
        fun pn _ => discX_ebind (discX_proveLoopOC P elog sel D prepared stage beta gamma alpha m (s + 1) pn.2)
          fun tl _ => discX_ret _ fun _ hm => (Option.some.inj hm).symm)

end Prover

/-! ## 3. The verifier's slot -/

section Verifier

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)

theorem jcScVerifyOC_ok_len (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr)
    (v : Fp2 × List Fp2) (h : ((jcScVerifyOC (L := L) claimed degree nRounds rounds t).run G).1 = .ok v) :
    rounds.length = nRounds := by
  unfold jcScVerifyOC at h
  by_cases hne : rounds.length ≠ nRounds
  · rw [if_pos hne] at h
    cases h
  · exact not_not.mp hne

theorem jcJStSlotStepX_okD (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) (r : SlotRec) (a : Acc)
    (new : List (Lane × TermClaim)) (t' : Tr) (h : jcJStSlotStepX P sel s hist sp acc dr ct sv t6 = .ok (r, a, new, t')) :
    t' = t6 ∧ ∃ v, sv.1 = .ok v := by
  unfold jcJStSlotStepX at h
  obtain ⟨u, -, h⟩ := ex_bind_ok h
  obtain ⟨⟨r1, a1, t1⟩, hs, h⟩ := ex_bind_ok h
  obtain ⟨df, -, h⟩ := ex_bind_ok h
  obtain ⟨⟨cl, recs⟩, -, h⟩ := ex_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, -, rfl⟩ := h
  exact jcSlotStepX_okD P s hist sp acc dr ct sv t6 r1 a1 t1 hs

/-- The counter of an accepted sumcheck. -/
def svC (sv : Except ScErr (Fp2 × List Fp2) × Tr) : Option ℕ :=
  match sv.1 with
  | .ok _ => some sv.2.counter.toNat
  | .error _ => none

include h47

/-- **An accepted sumcheck verification advances exactly its round count**, which acceptance fixes. -/
theorem discX_jcScVerifyOC (claimed : Fp2) (degree nRounds : ℕ) (rounds : List (List Fp2)) (t : Tr) :
    DiscX k G t.counter.toNat nRounds svC (jcScVerifyOC (L := L) claimed degree nRounds rounds t) := by
  refine discX_d_of_ok (discX_of_repP G k h47 (repP_scVerify G claimed degree nRounds rounds t) svC fun m hm => ?_)
    fun m hm => ?_
  · revert hm
    unfold svC
    split
    · rename_i v hv
      intro hm
      exact ⟨⟨v, hv⟩, (Option.some.inj hm).symm⟩
    · intro hm; cases hm
  · revert hm
    unfold svC
    split
    · rename_i v hv
      intro _
      rw [opSq_scOps]
      exact jcScVerifyOC_ok_len G claimed degree nRounds rounds t v hv
    · intro hm; cases hm

/-- **One verifier stage slot advances exactly `slotSq`.** -/
theorem discX_jcStSlotStepOC (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) :
    DiscX k G t.counter.toNat (slotSq P s)
      (eC fun r : SlotRec × Acc × List (Lane × TermClaim) × Tr => r.2.2.2.counter.toNat)
      (jcStSlotStepOC P sel s hist sp acc t) := by
  unfold jcStSlotStepOC slotSq
  refine discX_d_eq (show P.draws s + (0 + (1 + (0 + (slotN P s + (0 + 0))))) = P.draws s + 1 + slotN P s by omega)
    (discX_bindT (discX_jcChVecOC G k h47 t _) ?_)
  refine discX_bindT (discX_jcAbOC G k h47 _ _ _) (discX_bindT (discX_jcSqOC G k h47 _) ?_)
  refine discX_bindT (discX_jcAbOC G k h47 _ _ _) ?_
  refine discX_bind (discX_jcScVerifyOC G k h47 _ _ _ _ _) fun m' hm' => ?_
  revert hm'
  generalize hsv : (jcScVerifyOC (L := L) _ _ _ sp.rounds _).run G = sv
  intro hm'
  rw [OC.run_bind] at hm'
  generalize hx : jcJStSlotStepX P sel s hist sp acc _ _ sv _ = x at hm'
  cases x with
  | error e => cases hm'
  | ok v =>
    obtain ⟨r, a, new, t'⟩ := v
    obtain ⟨ht', w, hw⟩ := jcJStSlotStepX_okD P sel s hist sp acc _ _ sv _ r a new t' hx
    refine ⟨sv.2.counter.toNat, by unfold svC; rw [hw], ?_⟩
    refine discX_bindT (discX_jcAbOC G k h47 _ _ _) (discX_ret _ fun m hm => ?_)
    revert hm
    generalize hx' : jcJStSlotStepX P sel s hist sp acc _ _ sv _ = x'
    cases x' with
    | error e => intro hm; cases hm
    | ok v' =>
      obtain ⟨r', a', new', t''⟩ := v'
      obtain ⟨ht'', -⟩ := jcJStSlotStepX_okD P sel s hist sp acc _ _ sv _ r' a' new' t'' hx'
      intro hm
      rw [← ht'']
      exact (Option.some.inj hm).symm

/-- **The verifier's stage slot loop advances exactly `loopSq` over its slot list's length.** -/
theorem discX_jcStSlotsLoopOC (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      DiscX k G t.counter.toNat (loopSq P elog sps.length s)
        (eC fun r : List SlotRec × Acc × List (Lane × TermClaim) × Tr => r.2.2.2.counter.toNat)
        (jcStSlotsLoopOC P elog selOf b g a recs s sps acc ios t)
  | recs, s, [], acc, ios, t => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | recs, s, sp :: sps, acc, ios, t => by
    rw [jcStSlotsLoopOC]
    refine discX_d_eq (show slotSq (atLog P (elog s)) s + loopSq P elog sps.length (s + 1)
      = loopSq P elog (sp :: sps).length s by simp only [List.length_cons, loopSq])
      (discX_bind (discX_jcStSlotStepOC G k h47 _ _ _ _ sp acc t) fun m' hm' => ?_)
    revert hm'
    generalize (jcStSlotStepOC (L := L) (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t).run G = x
    cases x with
    | error e => intro hm'; cases hm'
    | ok v =>
      obtain ⟨r, acc', new, t'⟩ := v
      intro _
      exact ⟨t'.counter.toNat, rfl, discX_jcStSlotsLoopOC P elog selOf b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'⟩

end Verifier

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a list of sumcheck rounds; premise: two rounds; conclusion: their replay squeezes twice, an
empty slot loop advances nothing and a one-slot loop at least one, for every block parameters; failure control: the
replay of two rounds does NOT squeeze `0` times. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (List Fp2)
  premises r := r = [[], []]
  honestAccepts r := opSq (scOps r) = 2 ∧ (∀ (P : BlockParams) (elog : ℕ → ℕ) (s : ℕ),
    loopSq P elog 0 s = 0 ∧ 1 ≤ loopSq P elog 1 s) ∧ opSq (scOps r) ≠ 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨[[], []], rfl, ?_⟩
  dsimp only [nonVacuitySpec]
  refine ⟨by rw [opSq_scOps]; rfl, fun P elog s => ⟨rfl, ?_⟩, by rw [opSq_scOps]; decide⟩
  simp only [loopSq, slotSq]
  omega

end ZK60.Lib.SegmentRun.JHonest.FreshSlotJ
