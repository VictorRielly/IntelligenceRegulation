/-
Route (b1), D110, item 2c, step 5 (part 2a): the tagged twins of one slot, prover and verifier.

The honest slot prover (`QLSlot.jStSlotProveOC`) asks the routing draws, then (inside `slotProveOC`) the SAME draws
again, then `pb-slot`, the CFS challenge, `pb-scalar`, the sumcheck rounds (`scProveOC`), the rounds' challenges
AGAIN (`scChalOC`, the definitional prover's re-derivation) and `pb-term`. The block verifier's re-run
(`SrcRep.jcSlotStepOC`) asks, on the prover's slot proof, the draws, `pb-slot`, the challenge, `pb-scalar`, the
sumcheck verifier's rounds and `pb-term`.

* **`scChal_scProve`**: the re-derivation asks exactly the rounds' log and ends at the same transcript;
  **`scLoop_prefix`**: the verifier's sumcheck loop on the prover's words asks a prefix of that log, all of it (and
  ends at the same transcript) when it accepts.
* **`reaskOk_blk`**: a list `o, o + 1, …` of any length re-asks honestly a computation whose log is a prefix of the
  log held at `o, o + 1, …`.
* **`slotSpine`** (the slot's fresh log as one computation on the slot proof: the draws, `pb-slot`, the challenge,
  `pb-scalar`, the challenge re-derivation on the proof's rounds) and `slotTerm` (`pb-term`).
* **`slotProveT`** / **`jStSlotProveT`** (the prover's twins: the second draws and the re-derivation re-ask; it
  returns, next to the slot, `SlotI` = (start of its fresh block, position of `pb-term`)), **`fgt_jStSlotProveT`**
  (it forgets to `jStSlotProveOC`, no premise), **`honest_jStSlotProveT`** (honest at every oracle, no premise),
  **`jStSlotProveT_some`** (on success: the fresh log is the spine's log then `pb-term`'s, at the info's positions).
* **`vSlotT`** (the verifier slot's twin: the spine part re-asked at the info's block; `pb-term` re-asked at the info's
  position when the sumcheck accepted, fresh otherwise), **`toOC_vSlotT`** (= `jcSlotStepOC`),
  **`honest_vSlotT`** (given the prover's slot at the info's positions), `vSlotT_ok` (an accepted step ends at the
  prover's transcript after `pb-term`).

Fixture: a slot of zero draws and zero rounds at an over-long transcript key asks nothing, carries the info `(c, c)`
and refuses at the zero challenge; failure control: the re-derivation over one round is not free.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCProd
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCBase
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLSlot

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Slot

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData WProver slotN)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (scProveOC scChalOC slotProveOC slotFin jStSlotProveOC jStRouteX jStTail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC jcChVecOC_bounded jcScLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotStepOC jcScVerifyOC jcClaimed jcSlotStepX jcJSlotStepX jcSlotB)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-! ## 1. The sumcheck's logs -/

section Sc

variable {L : ℕ}

theorem b1sl_qbind (G : QB L → Dig) {α β : Type} (A : OC (QB L) Dig α) (k : α → OC (QB L) Dig β) :
    OC.queries G (A.bind k) = OC.queries G A ++ OC.queries G (k (A.run G)) := OC.queries_bind G A k

/-- **The prover's challenge re-derivation re-asks the rounds' log** and ends at the same transcript. -/
theorem scChal_scProve (G : QB L → Dig) : ∀ (n : ℕ) (p : WProver n) (t : Tr),
    OC.queries G (scChalOC ((scProveOC n p t).run G).1 t) = OC.queries G (scProveOC n p t) ∧
      ((scChalOC ((scProveOC n p t).run G).1 t).run G).2 = ((scProveOC n p t).run G).2
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, p, t => by
    have ih := scChal_scProve G n (p.2 (challengeFp2Of ((jcSqOC ((jcAbOC (L := L) t scLabel
      (p.1.flatMap Fp2.toBytes)).run G)).run G).1)) ((jcSqOC ((jcAbOC (L := L) t scLabel
      (p.1.flatMap Fp2.toBytes)).run G)).run G).2
    have hr : (scProveOC (L := L) (n + 1) p t).run G = (p.1 :: ((scProveOC n (p.2 (challengeFp2Of ((jcSqOC
        ((jcAbOC (L := L) t scLabel (p.1.flatMap Fp2.toBytes)).run G)).run G).1)) ((jcSqOC ((jcAbOC (L := L) t
        scLabel (p.1.flatMap Fp2.toBytes)).run G)).run G).2).run G).1, ((scProveOC n (p.2 (challengeFp2Of ((jcSqOC
        ((jcAbOC (L := L) t scLabel (p.1.flatMap Fp2.toBytes)).run G)).run G).1)) ((jcSqOC ((jcAbOC (L := L) t
        scLabel (p.1.flatMap Fp2.toBytes)).run G)).run G).2).run G).2) := by
      simp only [scProveOC, OC.run_bind, OC.run]
    rw [hr]
    simp only [scProveOC, scChalOC, b1sl_qbind, OC.run_bind, queries_ret, OC.run, List.append_nil]
    exact ⟨by rw [ih.1], ih.2⟩

/-- **The verifier's sumcheck loop on the prover's words asks a prefix of the rounds' log**; all of it, ending at the
same transcript, when it accepts. -/
theorem scLoop_prefix (G : QB L → Dig) (degree : ℕ) : ∀ (rounds : List (List Fp2)) (j : ℕ) (claim : Fp2)
    (chs : List Fp2) (t : Tr),
    OC.queries G (jcScLoopOC degree j claim chs rounds t) <+: OC.queries G (scChalOC rounds t) ∧
      (∀ v, ((jcScLoopOC degree j claim chs rounds t).run G).1 = .ok v →
        OC.queries G (jcScLoopOC degree j claim chs rounds t) = OC.queries G (scChalOC rounds t) ∧
          ((jcScLoopOC degree j claim chs rounds t).run G).2 = ((scChalOC rounds t).run G).2)
  | [], _, _, _, _ => ⟨List.prefix_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  | s :: ss, j, claim, chs, t => by
    have hno : ∀ (x : Except ScErr (Fp2 × List Fp2)) (v : Fp2 × List Fp2), (∀ v', x ≠ .ok v') →
        (OC.queries G (OC.ret (x, t) : OC (QB L) Dig (Except ScErr (Fp2 × List Fp2) × Tr)) <+:
            OC.queries G (scChalOC (s :: ss) t) ∧
          (((OC.ret (x, t) : OC (QB L) Dig (Except ScErr (Fp2 × List Fp2) × Tr)).run G).1 = .ok v →
            OC.queries G (OC.ret (x, t) : OC (QB L) Dig (Except ScErr (Fp2 × List Fp2) × Tr)) =
                OC.queries G (scChalOC (s :: ss) t) ∧
              ((OC.ret (x, t) : OC (QB L) Dig (Except ScErr (Fp2 × List Fp2) × Tr)).run G).2 =
                ((scChalOC (s :: ss) t).run G).2)) := fun x v hx =>
      ⟨by rw [queries_ret]; exact List.nil_prefix, fun hv => absurd hv (hx v)⟩
    have hne : ∀ (e : ScErr) (v' : Fp2 × List Fp2), (Except.error e : Except ScErr (Fp2 × List Fp2)) ≠ .ok v' :=
      fun _ _ h => by cases h
    rw [jcScLoopOC]
    by_cases h1 : s.length ≠ degree + 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact ⟨(hno _ (claim, []) (hne _)).1, fun v => (hno _ v (hne _)).2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      rcases h0 : s[0]? with _ | s0 <;> rcases h2 : s[1]? with _ | s1
      · exact ⟨(hno _ (claim, []) (hne _)).1, fun v => (hno _ v (hne _)).2⟩
      · exact ⟨(hno _ (claim, []) (hne _)).1, fun v => (hno _ v (hne _)).2⟩
      · exact ⟨(hno _ (claim, []) (hne _)).1, fun v => (hno _ v (hne _)).2⟩
      · dsimp only
        by_cases h3 : s0.add s1 ≠ claim
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
          exact ⟨(hno _ (claim, []) (hne _)).1, fun v => (hno _ v (hne _)).2⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
          have ih := scLoop_prefix G degree ss (j + 1)
            (interpolateEval s (challengeFp2Of ((jcSqOC ((jcAbOC (L := L) t scLabel (s.flatMap Fp2.toBytes)).run
              G)).run G).1))
            (chs ++ [challengeFp2Of ((jcSqOC ((jcAbOC (L := L) t scLabel (s.flatMap Fp2.toBytes)).run G)).run G).1])
            ((jcSqOC ((jcAbOC (L := L) t scLabel (s.flatMap Fp2.toBytes)).run G)).run G).2
          simp only [scChalOC, b1sl_qbind, OC.run_bind, queries_ret, OC.run, List.append_nil]
          refine ⟨(List.prefix_append_right_inj _).mpr ((List.prefix_append_right_inj _).mpr ih.1), fun v hv => ?_⟩
          obtain ⟨hq, ht⟩ := ih.2 v hv
          exact ⟨by rw [hq], ht⟩

end Sc

/-! ## 2. Blocks -/

section Blk

variable {Q D α : Type} [Inhabited Q]

/-- **A block of any length** `o, o + 1, …` re-asks honestly a computation whose log is a prefix of the log held at
`o, o + 1, …`. -/
theorem reaskOk_blk (H : Q → D) (A : OC Q D α) (q log : List Q) (o m : ℕ) (hpre : OC.queries H A <+: q)
    (h : ∀ i < q.length, log[o + i]? = q[i]?) : ReaskOk H ((List.range m).map (o + ·)) A log := by
  refine reaskOk_of_queries H _ A log fun i hi hiA => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  have hiq : i < q.length := lt_of_lt_of_le hiA hpre.length_le
  have h1 := h i hiq
  have h2 : (OC.queries H A)[i]? = q[i]? := by
    rw [List.prefix_iff_eq_take.mp hpre, List.getElem?_take_of_lt hiA]
  rw [h2]
  refine ⟨?_, h1⟩
  rw [List.getElem?_eq_getElem hiq] at h1
  exact (List.getElem?_eq_some_iff.mp h1).1

end Blk

/-! ## 3. The prover's slot -/

section Prover

variable {L : ℕ}

/-- A slot's position information: the start of its fresh block and the position of its `pb-term`. -/
abbrev SlotI : Type := ℕ × ℕ

/-- The spine past the draws: `pb-slot`, the challenge, `pb-scalar`, the challenge re-derivation on the proof's
rounds; it returns the transcript after the rounds. -/
def spineRest (s : ℕ) (sp : SlotProof) (t : Tr) : OC (QB L) Dig Tr :=
  (jcAbOC t labPbSlot (le64 (UInt64.ofNat s))).bind fun t2 =>
  (jcSqOC t2).bind fun sq =>
  (jcAbOC sq.2 labPbScalar ([sp.scalar].flatMap Fp2.toBytes)).bind fun t4 =>
  (scChalOC sp.rounds t4).bind fun ch => .ret ch.2

/-- **The slot's spine** on a slot proof: the draws, then `spineRest`. -/
def slotSpine (d s : ℕ) (sp : SlotProof) (t : Tr) : OC (QB L) Dig Tr :=
  (jcChVecOC t d).bind fun dr => spineRest s sp dr.2

/-- The slot's `pb-term`. -/
def slotTerm (sp : SlotProof) (t : Tr) : OC (QB L) Dig Tr := jcAbOC t labPbTerm (sp.terms.flatMap Fp2.toBytes)

/-- **The slot prover's twin** (`slotProveOC`): the draws re-ask the routing block at `o`, the challenge
re-derivation re-asks the rounds' block; every other query fresh. It returns the position of its `pb-term`. -/
def slotProveT (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (o c : ℕ) :
    TOC (QB L) Dig (Except Unit ((SlotProof × SlotRec × Acc × Tr) × SlotI)) :=
  bindC (reaskL ((List.range (P.draws s)).map (o + ·)) (jcChVecOC t (P.draws s))) c fun dr c1 =>
  match P.define s hist dr.1 with
  | .error _ => ret (.error ())
  | .ok df =>
    bindC (ofOC (jcAbOC dr.2 labPbSlot (le64 (UInt64.ofNat s)))) c1 fun t2 c2 =>
    bindC (ofOC (jcSqOC t2)) c2 fun sq c3 =>
    if (challengeFp2Of sq.1).isZero = true then ret (.error ()) else
    bindC (ofOC (jcAbOC sq.2 labPbScalar ([D.scalar s hist acc df (challengeFp2Of sq.1)].flatMap Fp2.toBytes))) c3
      fun t4 c4 =>
    bindC (ofOC (scProveOC (slotN P s) (D.strat s hist acc df (challengeFp2Of sq.1)) t4)) c4 fun pr c5 =>
    bindC (reaskL ((List.range (2 * slotN P s)).map (c4 + ·)) (scChalOC pr.1 t4)) c5 fun ch c6 =>
    bindC (ofOC (jcAbOC pr.2 labPbTerm ((D.terms s hist acc df (challengeFp2Of sq.1) ch.1).flatMap Fp2.toBytes))) c6
      fun t6 _ =>
    ret ((slotFin P s acc dr.1 df (challengeFp2Of sq.1) (D.scalar s hist acc df (challengeFp2Of sq.1)) pr.1 ch.1
      (D.terms s hist acc df (challengeFp2Of sq.1) ch.1) t6).map fun y => (y, (o, c6)))

/-- The mapped tail of the J stage slot. -/
def jStTailT (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc) :
    Except Unit ((SlotProof × SlotRec × Acc × Tr) × SlotI) →
      Except Unit ((SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr) × SlotI)
  | .error e => .error e
  | .ok (y, i) => (jStTail P sel s hist acc (.ok y)).map fun z => (z, i)

/-- **The J stage slot's twin** (`jStSlotProveOC`): the routing draws fresh at the count `c`, then the slot's twin
with its block at `c`. -/
def jStSlotProveT (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (c : ℕ) : TOC (QB L) Dig (Except Unit ((SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr) × SlotI)) :=
  bindC (ofOC (jcChVecOC t (P.draws s))) c fun dr c1 =>
  match jStRouteX P sel s hist dr.1 with
  | .error _ => ret (.error ())
  | .ok _ => bindC (slotProveT P D s hist acc t c c1) c1 fun x _ => ret (jStTailT P sel s hist acc x)

theorem b1sl_fgt_bC {α β γ : Type} {f : β → γ} {A : OC (QB L) Dig α} {G : α → OC (QB L) Dig γ}
    (t : TOC (QB L) Dig α) (c : ℕ) (k : α → ℕ → TOC (QB L) Dig β) (ht : toOC t = A)
    (hk : ∀ a m, fgt f (k a m) = G a) : fgt f (bindC t c k) = A.bind G := by
  rw [fgt_bindC_eq t c k hk, ht]

theorem b1sl_map_fst {ε β δ : Type} (X : Except ε β) (i : δ) :
    Except.map Prod.fst (X.map fun y => (y, i)) = X := by
  cases X <;> rfl

/-- **The slot prover's twin forgets to the slot prover**, with no premise. -/
theorem fgt_slotProveT (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (o c : ℕ) :
    fgt (Except.map Prod.fst) (slotProveT (L := L) P D s hist acc t o c) = slotProveOC P D s hist acc t := by
  unfold slotProveT slotProveOC
  refine b1sl_fgt_bC _ c _ (toOC_reaskL _ _) fun dr c1 => ?_
  rcases P.define s hist dr.1 with e | df
  · rfl
  · refine b1sl_fgt_bC _ c1 _ (toOC_ofOC _) fun t2 c2 => ?_
    refine b1sl_fgt_bC _ c2 _ (toOC_ofOC _) fun sq c3 => ?_
    by_cases hz : (challengeFp2Of sq.1).isZero = true
    · simp only [hz]
      rfl
    · simp only [hz]
      refine b1sl_fgt_bC _ c3 _ (toOC_ofOC _) fun t4 c4 => ?_
      refine b1sl_fgt_bC _ c4 _ (toOC_ofOC _) fun pr c5 => ?_
      refine b1sl_fgt_bC _ c5 _ (toOC_reaskL _ _) fun ch c6 => ?_
      refine b1sl_fgt_bC _ c6 _ (toOC_ofOC _) fun t6 _ => ?_
      rw [fgt_ret, b1sl_map_fst]

/-- **The J stage slot's twin forgets to the J stage slot**, with no premise. -/
theorem fgt_jStSlotProveT (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (t : Tr) (c : ℕ) :
    fgt (Except.map Prod.fst) (jStSlotProveT (L := L) P D sel s hist acc t c) = jStSlotProveOC P D sel s hist acc t := by
  unfold jStSlotProveT jStSlotProveOC
  refine b1sl_fgt_bC _ c _ (toOC_ofOC _) fun dr c1 => ?_
  rcases jStRouteX P sel s hist dr.1 with e | u
  · rfl
  · dsimp only
    rw [← fgt_slotProveT P D s hist acc t c c1]
    unfold fgt
    rw [toOC_bindC_eq (G := fun x => OC.ret (jStTailT P sel s hist acc x)) _ c1 _ (fun _ _ => rfl),
      b1_oc_bind_assoc, b1_oc_bind_assoc]
    congr 1
    funext x
    rcases x with e | ⟨y, i⟩
    · rfl
    · show OC.ret (Except.map Prod.fst ((jStTail P sel s hist acc (.ok y)).map fun z => (z, i))) = OC.ret _
      rw [b1sl_map_fst]
      rfl


theorem b1sl_off {Q : Type} (pre post : List Q) (o i : ℕ) (ho : pre.length = o) : (pre ++ post)[o + i]? = post[i]? := by
  subst ho
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem honest_bindC_ofOC {Q D α β : Type} [Inhabited Q] (H : Q → D) (A : OC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (log : List Q)
    (hk : ∀ a m l, a = A.run H → m = c + (OC.queries H A).length → l = log ++ OC.queries H A →
      Honest H (k a m) l) : Honest H (bindC (ofOC A) c k) log := by
  rw [honest_bindC, run_ofOC, rlog_ofOC]
  exact ⟨honest_ofOC H A log, hk _ _ _ rfl rfl rfl⟩

/-- **The slot prover's twin is honest** when the routing block sits at `o`. -/
theorem honest_slotProveT (G : QB L → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc)
    (t : Tr) (o c : ℕ) (log : List (QB L)) (hc : log.length = c)
    (hD : ∀ i < (OC.queries G (jcChVecOC (L := L) t (P.draws s))).length,
      log[o + i]? = (OC.queries G (jcChVecOC (L := L) t (P.draws s)))[i]?) :
    Honest G (slotProveT P D s hist acc t o c) log := by
  unfold slotProveT
  rw [honest_bindC]
  refine ⟨honest_reaskL G _ _ _ (reaskOk_blk G _ _ _ _ _ (List.prefix_refl _) hD), ?_⟩
  generalize (reaskL ((List.range (P.draws s)).map (o + ·)) (jcChVecOC (L := L) t (P.draws s))).run G = dr
  set c1 := c + (rlog G (reaskL ((List.range (P.draws s)).map (o + ·)) (jcChVecOC (L := L) t (P.draws s)))).length
  set l1 := log ++ rlog G (reaskL ((List.range (P.draws s)).map (o + ·)) (jcChVecOC (L := L) t (P.draws s)))
  have hl1 : l1.length = c1 := by simp [l1, c1, hc]
  rcases P.define s hist dr.1 with e | df
  · trivial
  · dsimp only
    refine honest_bindC_ofOC G _ _ _ _ fun t2 c2 l2 _ hc2 hl2 => ?_
    refine honest_bindC_ofOC G _ _ _ _ fun sq c3 l3 _ hc3 hl3 => ?_
    split_ifs
    · trivial
    · refine honest_bindC_ofOC G _ _ _ _ fun t4 c4 l4 _ hc4 hl4 => ?_
      have hl4_len : l4.length = c4 := by
        simp only [hl4, hc4, hl3, hc3, hl2, hc2, List.length_append, hl1]
      refine honest_bindC_ofOC G _ _ _ _ fun pr c5 l5 hpr hc5 hl5 => ?_
      rw [honest_bindC, run_reaskL]
      have hsc_q : OC.queries G (scChalOC (L := L) pr.1 t4) =
          OC.queries G (scProveOC (L := L) (slotN P s) (D.strat s hist acc df (challengeFp2Of sq.1)) t4) := by
        rw [hpr]
        exact (scChal_scProve G _ _ _).1
      refine ⟨honest_reaskL G _ _ _ (reaskOk_blk G _ _ _ _ _ (by rw [hsc_q])
        fun i _ => by rw [hl5]; exact b1sl_off l4 _ c4 i hl4_len), ?_⟩
      rw [honest_bindC]
      exact ⟨honest_ofOC G _ _, trivial⟩

/-- **The J stage slot's twin is honest** at every oracle. -/
theorem honest_jStSlotProveT (G : QB L → Dig) (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (c : ℕ) (log : List (QB L)) (hc : log.length = c) :
    Honest G (jStSlotProveT P D sel s hist acc t c) log := by
  unfold jStSlotProveT
  rw [honest_bindC, run_ofOC, rlog_ofOC]
  refine ⟨honest_ofOC G _ _, ?_⟩
  rcases jStRouteX P sel s hist ((jcChVecOC (L := L) t (P.draws s)).run G).1 with e | u
  · trivial
  · dsimp only
    rw [honest_bindC]
    exact ⟨honest_slotProveT G P D s hist acc t c _ _ (by simp only [List.length_append, hc])
      fun i _ => b1sl_off log _ c i hc, trivial⟩

theorem slotFin_ok (P : BlockParams) (s : ℕ) (acc : Acc) (dr : List Fp2) (df : SlotDef) (c sc : Fp2)
    (rounds : List (List Fp2)) (rho terms : List Fp2) (t6 : Tr) (x : SlotProof × SlotRec × Acc × Tr)
    (h : slotFin P s acc dr df c sc rounds rho terms t6 = .ok x) : x.1 = ⟨sc, rounds, terms⟩ ∧ x.2.2.2 = t6 := by
  unfold slotFin at h
  split_ifs at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨rfl, rfl⟩

theorem jStTail_ok (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (y : SlotProof × SlotRec × Acc × Tr) (z : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStTail P sel s hist acc (.ok y) = .ok z) : z.1 = y.1 ∧ z.2.2.2.2 = y.2.2.2 := by
  obtain ⟨sp, r, acc', t'⟩ := y
  dsimp only [jStTail] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩


theorem b1sl_run_ret {Q D α : Type} (H : Q → D) (a : α) : (ret a : TOC Q D α).run H = a := rfl

theorem b1sl_rlog_ret {Q D α : Type} (H : Q → D) (a : α) : rlog H (ret a : TOC Q D α) = [] := rfl

theorem b1sl_map_ok {ε β γ : Type} {X : Except ε β} {f : β → γ} {z : γ} (h : X.map f = .ok z) :
    ∃ y, X = .ok y ∧ f y = z := by
  cases X with
  | error e => cases h
  | ok y =>
    cases h
    exact ⟨y, rfl, rfl⟩

/-- **The slot prover's twin on success**: its fresh log is the spine past the draws, then `pb-term`, on the returned
slot proof; the info is `(o, position of pb-term)`; the returned transcript is the one after `pb-term`. -/
theorem slotProveT_some (G : QB L → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc)
    (t : Tr) (o c : ℕ) (y : SlotProof × SlotRec × Acc × Tr) (i : SlotI)
    (h : (slotProveT (L := L) P D s hist acc t o c).run G = .ok (y, i)) :
    i.1 = o ∧ i.2 = c + (OC.queries G (spineRest (L := L) s y.1 ((jcChVecOC (L := L) t (P.draws s)).run G).2)).length ∧
      rlog G (slotProveT P D s hist acc t o c) =
        OC.queries G (spineRest (L := L) s y.1 ((jcChVecOC (L := L) t (P.draws s)).run G).2) ++
          OC.queries G (slotTerm (L := L) y.1
            ((spineRest (L := L) s y.1 ((jcChVecOC (L := L) t (P.draws s)).run G).2).run G)) ∧
      y.2.2.2 = (slotTerm (L := L) y.1
        ((spineRest (L := L) s y.1 ((jcChVecOC (L := L) t (P.draws s)).run G).2).run G)).run G := by
  have hd0 : rlog G (reaskL ((List.range (P.draws s)).map (o + ·)) (jcChVecOC (L := L) t (P.draws s))) = [] :=
    rlog_reaskL_nil_of_bounded G _ _ (jcChVecOC_bounded t _) (by simp)
  unfold slotProveT at h ⊢
  rw [run_bindC, run_reaskL, hd0] at h
  rw [rlog_bindC, run_reaskL, hd0, List.nil_append, List.length_nil, Nat.add_zero]
  rw [List.length_nil, Nat.add_zero] at h
  generalize (jcChVecOC (L := L) t (P.draws s)).run G = dr at h ⊢
  rcases hdf : P.define s hist dr.1 with e | df
  · rw [hdf] at h
    exact absurd h (by simp [TOC.run])
  rw [hdf] at h
  dsimp only at h ⊢
  rw [run_bindC, run_ofOC, rlog_ofOC, run_bindC, run_ofOC, rlog_ofOC] at h
  rw [rlog_bindC, run_ofOC, rlog_ofOC, rlog_bindC, run_ofOC, rlog_ofOC]
  split_ifs at h ⊢ with hz
  · exact absurd h (by simp [TOC.run])
  rw [run_bindC, run_ofOC, rlog_ofOC, run_bindC, run_ofOC, rlog_ofOC, run_bindC, run_reaskL, run_bindC, run_ofOC,
    b1sl_run_ret] at h
  obtain ⟨y', hfin, hyi⟩ := b1sl_map_ok h
  cases hyi
  obtain ⟨hsp, ht6⟩ := slotFin_ok _ _ _ _ _ _ _ _ _ _ _ _ hfin
  rw [hsp, ht6]
  rw [rlog_bindC, run_ofOC, rlog_ofOC, rlog_bindC, run_ofOC, rlog_ofOC, rlog_bindC, run_reaskL, rlog_reaskL,
    rlog_bindC, run_ofOC, rlog_ofOC, b1sl_rlog_ret]
  have hsc := scChal_scProve G (slotN P s) (D.strat s hist acc df (challengeFp2Of ((jcSqOC (L := L)
    ((jcAbOC (L := L) dr.2 labPbSlot (le64 (UInt64.ofNat s))).run G)).run G).1))
    ((jcAbOC (L := L) ((jcSqOC (L := L) ((jcAbOC (L := L) dr.2 labPbSlot (le64 (UInt64.ofNat s))).run G)).run G).2
      labPbScalar ([D.scalar s hist acc df (challengeFp2Of ((jcSqOC (L := L) ((jcAbOC (L := L) dr.2 labPbSlot
        (le64 (UInt64.ofNat s))).run G)).run G).1)].flatMap Fp2.toBytes)).run G)
  have hle : (OC.queries G (scProveOC (L := L) (slotN P s) (D.strat s hist acc df (challengeFp2Of ((jcSqOC (L := L)
      ((jcAbOC (L := L) dr.2 labPbSlot (le64 (UInt64.ofNat s))).run G)).run G).1))
      ((jcAbOC (L := L) ((jcSqOC (L := L) ((jcAbOC (L := L) dr.2 labPbSlot (le64 (UInt64.ofNat s))).run G)).run G).2
        labPbScalar ([D.scalar s hist acc df (challengeFp2Of ((jcSqOC (L := L) ((jcAbOC (L := L) dr.2 labPbSlot
          (le64 (UInt64.ofNat s))).run G)).run G).1)].flatMap Fp2.toBytes)).run G))).length ≤ 2 * slotN P s :=
    OC.length_queries_le G _ _ (QLSlot.scProveOC_bounded _ _ _)
  rw [hsc.1, List.drop_eq_nil_of_le (by simpa using hle)]
  unfold spineRest slotTerm
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [b1sl_qbind, queries_ret, List.append_nil, List.length_append, List.length_nil,
      Nat.add_zero, hsc.1, hsc.2]
    omega
  · simp only [b1sl_qbind, OC.run_bind, queries_ret, OC.run, List.append_nil, List.nil_append,
      hsc.1, hsc.2, List.append_assoc]
  · simp only [OC.run_bind, OC.run, hsc.2]


theorem slotSpine_queries (G : QB L → Dig) (d s : ℕ) (sp : SlotProof) (t : Tr) :
    OC.queries G (slotSpine (L := L) d s sp t) =
      OC.queries G (jcChVecOC (L := L) t d) ++ OC.queries G (spineRest (L := L) s sp ((jcChVecOC (L := L) t d).run G).2) :=
  b1sl_qbind G _ _

theorem slotSpine_run (G : QB L → Dig) (d s : ℕ) (sp : SlotProof) (t : Tr) :
    (slotSpine (L := L) d s sp t).run G = (spineRest (L := L) s sp ((jcChVecOC (L := L) t d).run G).2).run G :=
  OC.run_bind G _ _

/-- **The J stage slot's twin on success**: its fresh log is the spine on the returned slot proof, then `pb-term`;
the info is (the start count, the position of `pb-term`); the returned transcript is the one after `pb-term`. -/
theorem jStSlotProveT_some (G : QB L → Dig) (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (c : ℕ) (z : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (i : SlotI) (h : (jStSlotProveT (L := L) P D sel s hist acc t c).run G = .ok (z, i)) :
    i.1 = c ∧ i.2 = c + (OC.queries G (slotSpine (L := L) (P.draws s) s z.1 t)).length ∧
      rlog G (jStSlotProveT P D sel s hist acc t c) = OC.queries G (slotSpine (L := L) (P.draws s) s z.1 t) ++
        OC.queries G (slotTerm (L := L) z.1 ((slotSpine (L := L) (P.draws s) s z.1 t).run G)) ∧
      z.2.2.2.2 = (slotTerm (L := L) z.1 ((slotSpine (L := L) (P.draws s) s z.1 t).run G)).run G := by
  unfold jStSlotProveT at h ⊢
  rw [run_bindC, run_ofOC, rlog_ofOC] at h
  rw [rlog_bindC, run_ofOC, rlog_ofOC]
  rcases hr : jStRouteX P sel s hist ((jcChVecOC (L := L) t (P.draws s)).run G).1 with e | u
  · rw [hr] at h
    exact absurd h (by simp [TOC.run])
  rw [hr] at h
  dsimp only at h ⊢
  rw [run_bindC, b1sl_run_ret] at h
  rw [rlog_bindC, b1sl_rlog_ret, List.append_nil]
  rcases hx : (slotProveT (L := L) P D s hist acc t c (c + (OC.queries G (jcChVecOC (L := L) t (P.draws s))).length)).run
    G with e | ⟨y, i'⟩
  · rw [hx] at h
    cases h
  rw [hx] at h
  obtain ⟨z', hz', hzi⟩ := b1sl_map_ok h
  cases hzi
  obtain ⟨hz1, hz2⟩ := jStTail_ok P sel s hist acc y z hz'
  obtain ⟨hi1, hi2, hrl, hty⟩ := slotProveT_some G P D s hist acc t c _ y i hx
  rw [slotSpine_queries, slotSpine_run, hz1, hz2, hrl, hty, List.append_assoc, List.length_append]
  exact ⟨hi1, by rw [hi2]; omega, rfl, rfl⟩

end Prover

/-! ## 4. The verifier's slot -/

section Verifier

variable {L : ℕ}

/-- The verifier slot's spine part: the draws, `pb-slot`, the challenge, `pb-scalar`, the sumcheck. -/
def vFirst (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    OC (QB L) Dig ((List Fp2 × Tr) × (Dig × Tr) × (Except ScErr (Fp2 × List Fp2) × Tr)) :=
  (jcChVecOC t (P.draws s)).bind fun dr =>
  (jcAbOC dr.2 labPbSlot (le64 (UInt64.ofNat s))).bind fun t2 =>
  (jcSqOC t2).bind fun sq =>
  (jcAbOC sq.2 labPbScalar ([sp.scalar].flatMap Fp2.toBytes)).bind fun t4 =>
  (jcScVerifyOC (jcClaimed P s hist sp acc dr.1) (slotShape P s).2.2 ((slotShape P s).1 + (slotShape P s).2.1)
    sp.rounds t4).bind fun sv => .ret (dr, sq, sv)

/-- Whether an `Except` is a success. -/
def exOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Re-ask at `p` when `b`, fresh otherwise. -/
def tagIf {Q D α : Type} (b : Bool) (p : ℕ) (A : OC Q D α) : TOC Q D α :=
  if b then reaskL [p] A else ofOC A

theorem toOC_tagIf {Q D α : Type} (b : Bool) (p : ℕ) (A : OC Q D α) : toOC (tagIf b p A) = A := by
  unfold tagIf
  split
  · exact toOC_reaskL _ _
  · exact toOC_ofOC _

theorem run_tagIf {Q D α : Type} (H : Q → D) (b : Bool) (p : ℕ) (A : OC Q D α) : (tagIf b p A).run H = A.run H := by
  rw [← toOC_run, toOC_tagIf]

/-- **The verifier slot's twin** (`jcSlotStepOC`): its spine part re-asks the prover's block at `i.1`; its `pb-term`
re-asks the prover's at `i.2` when the sumcheck accepted, and is fresh otherwise. -/
def vSlotT (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ) :
    TOC (QB L) Dig (Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  bindC (reaskL ((List.range (jcSlotB P s)).map (i.1 + ·)) (vFirst P s hist sp acc t)) c fun x c' =>
  bindC (tagIf (exOk x.2.2.1) i.2 (jcAbOC x.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes))) c' fun t6 _ =>
  ret (jcJSlotStepX P k s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2) x.2.2 t6)

theorem b1sl_ret_bind {α β : Type} (a : α) (f : α → OC (QB L) Dig β) : (OC.ret a).bind f = f a := rfl

/-- **The verifier slot's twin forgets to the verifier slot.** -/
theorem toOC_vSlotT (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) (i : SlotI)
    (c : ℕ) : toOC (vSlotT (L := L) P k s hist sp acc t i c) = jcSlotStepOC P k s hist sp acc t := by
  unfold vSlotT
  rw [toOC_bindC_eq (G := fun x => (jcAbOC x.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
      .ret (jcJSlotStepX P k s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2) x.2.2 t6)) _ c _ (fun x c' => by
    rw [toOC_bindC_eq (G := fun t6 => .ret (jcJSlotStepX P k s hist sp acc x.1 (challengeFp2Of x.2.1.1, x.2.1.2)
      x.2.2 t6)) _ c' _ (fun _ _ => rfl), toOC_tagIf]), toOC_reaskL]
  unfold vFirst jcSlotStepOC
  simp only [b1_oc_bind_assoc, b1sl_ret_bind]

/-- **The verifier's spine part asks a prefix of the prover's spine**; all of it, ending at the same transcript, when
the sumcheck accepts. -/
theorem vFirst_prefix (G : QB L → Dig) (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) :
    OC.queries G (vFirst P s hist sp acc t) <+: OC.queries G (slotSpine (P.draws s) s sp t) ∧
      (exOk ((vFirst P s hist sp acc t).run G).2.2.1 = true →
        OC.queries G (vFirst P s hist sp acc t) = OC.queries G (slotSpine (P.draws s) s sp t) ∧
          ((vFirst P s hist sp acc t).run G).2.2.2 = (slotSpine (L := L) (P.draws s) s sp t).run G) := by
  unfold vFirst slotSpine spineRest
  simp only [b1sl_qbind, OC.run_bind, queries_ret, OC.run, List.append_nil]
  generalize ((jcAbOC (L := L) ((jcSqOC ((jcAbOC (L := L) ((jcChVecOC (L := L) t (P.draws s)).run G).2 labPbSlot
    (le64 (UInt64.ofNat s))).run G)).run G).2 labPbScalar ([sp.scalar].flatMap Fp2.toBytes)).run G) = t4
  unfold jcScVerifyOC
  by_cases h : sp.rounds.length ≠ (slotShape P s).1 + (slotShape P s).2.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp only [queries_ret, OC.run, List.append_nil]
    refine ⟨?_, fun hv => absurd hv (by simp [exOk])⟩
    simp only [← List.append_assoc]
    exact List.prefix_append _ _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hl := scLoop_prefix G (slotShape P s).2.2 sp.rounds 0
      (jcClaimed P s hist sp acc ((jcChVecOC (L := L) t (P.draws s)).run G).1) [] t4
    refine ⟨?_, fun hv => ?_⟩
    · simp only [← List.append_assoc]
      exact (List.prefix_append_right_inj _).mpr hl.1
    · have hv' : ∃ v, ((jcScLoopOC (L := L) (slotShape P s).2.2 0
          (jcClaimed P s hist sp acc ((jcChVecOC (L := L) t (P.draws s)).run G).1) [] sp.rounds t4).run G).1 =
          .ok v := by
        revert hv
        cases ((jcScLoopOC (L := L) (slotShape P s).2.2 0
          (jcClaimed P s hist sp acc ((jcChVecOC (L := L) t (P.draws s)).run G).1) [] sp.rounds t4).run G).1 with
        | ok v => exact fun _ => ⟨v, rfl⟩
        | error e => exact fun hv => absurd hv (by simp [exOk])
      obtain ⟨v, hv'⟩ := hv'
      obtain ⟨hq, ht⟩ := hl.2 v hv'
      exact ⟨by rw [hq], ht⟩

theorem b1sl_getElem?_ext {Q : Type} (l l' : List Q) (n : ℕ) (a : Q) (h : l[n]? = some a) :
    (l ++ l')[n]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem b1sl_blk_ext {Q : Type} (l l' q : List Q) (o : ℕ) (h : ∀ i < q.length, l[o + i]? = q[i]?) :
    ∀ i < q.length, (l ++ l')[o + i]? = q[i]? := fun i hi => by
  have h1 := h i hi
  rw [List.getElem?_eq_getElem hi] at h1 ⊢
  exact b1sl_getElem?_ext l l' _ _ h1

/-- **The verifier slot's twin is honest** when the prover's spine is held at `i.1, i.1 + 1, …` and its `pb-term` at
`i.2`. -/
theorem honest_vSlotT (G : QB L → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) (i : SlotI) (c : ℕ) (log : List (QB L))
    (hS : ∀ j < (OC.queries G (slotSpine (L := L) (P.draws s) s sp t)).length,
      log[i.1 + j]? = (OC.queries G (slotSpine (L := L) (P.draws s) s sp t))[j]?)
    (hT : ∀ j < (OC.queries G (slotTerm (L := L) sp ((slotSpine (L := L) (P.draws s) s sp t).run G))).length,
      log[i.2 + j]? = (OC.queries G (slotTerm (L := L) sp ((slotSpine (L := L) (P.draws s) s sp t).run G)))[j]?) :
    Honest G (vSlotT P k s hist sp acc t i c) log := by
  have hp := vFirst_prefix G P s hist sp acc t
  unfold vSlotT
  rw [honest_bindC]
  refine ⟨honest_reaskL G _ _ _ (reaskOk_blk G _ _ _ _ _ hp.1 hS), ?_⟩
  rw [honest_bindC, run_reaskL]
  refine ⟨?_, trivial⟩
  unfold tagIf
  split
  · rename_i hok
    obtain ⟨_, ht⟩ := hp.2 hok
    refine honest_reaskL G _ _ _ ?_
    have hb := reaskOk_blk G (jcAbOC (L := L) ((vFirst P s hist sp acc t).run G).2.2.2 labPbTerm
      (sp.terms.flatMap Fp2.toBytes)) _ (log ++ rlog G (reaskL ((List.range (jcSlotB P s)).map (i.1 + ·))
        (vFirst P s hist sp acc t))) i.2 1 (by rw [ht]; exact List.prefix_refl _)
      (b1sl_blk_ext _ _ _ _ hT)
    simpa using hb
  · exact honest_ofOC G _ _

theorem b1sl_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β} (h : (x >>= f) = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- **An accepted slot step** returns the transcript after `pb-term` and had an accepting sumcheck. -/
theorem jcSlotStepX_ok (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) (y : SlotRec × Acc × Tr)
    (h : jcSlotStepX P s hist sp acc dr ct sv t6 = .ok y) : y.2.2 = t6 ∧ exOk sv.1 = true := by
  unfold jcSlotStepX at h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨fr, hfr, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  cases h
  refine ⟨rfl, ?_⟩
  revert hfr
  cases sv.1 with
  | ok v => exact fun _ => rfl
  | error e => exact fun hfr => by cases hfr

theorem jcJSlotStepX_ok (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr)
    (y : SlotRec × Acc × List (Lane × TermClaim) × Tr) (h : jcJSlotStepX P k s hist sp acc dr ct sv t6 = .ok y) :
    y.2.2.2 = t6 ∧ exOk sv.1 = true := by
  unfold jcJSlotStepX at h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨⟨r, acc', t'⟩, hst, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨⟨cl, recs⟩, -, h⟩ := b1sl_bind_ok h
  cases h
  obtain ⟨h1, h2⟩ := jcSlotStepX_ok P s hist sp acc dr ct sv t6 _ hst
  exact ⟨h1, h2⟩

/-- **An accepted verifier slot ends at the prover's transcript after `pb-term`.** -/
theorem vSlotT_ok (G : QB L → Dig) (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) (i : SlotI) (c : ℕ) (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : (vSlotT (L := L) P k s hist sp acc t i c).run G = .ok y) :
    y.2.2.2 = (slotTerm (L := L) sp ((slotSpine (L := L) (P.draws s) s sp t).run G)).run G := by
  unfold vSlotT at h
  rw [run_bindC, run_reaskL, run_bindC, run_tagIf, b1sl_run_ret] at h
  obtain ⟨h1, h2⟩ := jcJSlotStepX_ok _ _ _ _ _ _ _ _ _ _ y h
  obtain ⟨_, ht⟩ := (vFirst_prefix G P s hist sp acc t).2 h2
  rw [h1, ← ht]
  rfl

end Verifier

/-! ## 5. Fixture and failure control -/

section NonVac

/-- A one-query computation. -/
def b1slA : OC Bool Bool Bool := .ask true .ret

theorem b1slA_queries (H : Bool → Bool) : OC.queries H b1slA = [true] := by
  simp [b1slA, OC.queries_ask, queries_ret]

/-- **Fixture**: a block at the query's position re-asks it. -/
theorem b1sl_blk_ok (H : Bool → Bool) : ReaskOk H ((List.range 1).map (0 + ·)) b1slA [true] :=
  reaskOk_blk H b1slA [true] [true] 0 1 (by rw [b1slA_queries]) fun i hi => by
    simp only [List.length_singleton] at hi
    simp [show i = 0 by omega]

/-- **Failure control**: the block one position later does not. -/
theorem b1sl_blk_shift (H : Bool → Bool) : ¬ ReaskOk H ((List.range 1).map (1 + ·)) b1slA [true] := by
  intro h
  have h0 := h 0 (by simp) (by rw [b1slA_queries]; simp)
  exact absurd h0.1 (by simp)

/-- **Non-vacuity**: a one-query computation is re-asked by the block at its position, and not by the block one later. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises o := o = 0
  honestAccepts o := ∀ H : Bool → Bool, ReaskOk H ((List.range 1).map (o + ·)) b1slA [true] ∧
    ¬ ReaskOk H ((List.range 1).map ((o + 1) + ·)) b1slA [true]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun H => ⟨b1sl_blk_ok H, by simpa using b1sl_blk_shift H⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Slot
