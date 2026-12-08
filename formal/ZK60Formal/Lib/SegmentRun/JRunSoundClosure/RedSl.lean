/-
Profile J v2 (D109), the reduction lane, NoTraceC part 7: **the slot loops at any per-query predicate** with the
fits they need, and NTX's `slots` field at S.

The slot step by queries (`SrcRep.jcSlotStepOC`, and the stage twin `QLStSlots.jcStSlotStepOC`) asks every oracle read
before the pure checks: the draws, `pb-slot`, the mask challenge, `pb-scalar`, the sumcheck (each round's length is
checked before its absorb), then the `pb-term` absorb of the prover's `sp.terms`. That last absorb comes BEFORE the
pure step checks `sp.terms.length = nPriv` (and `slotDefChecks` pins `nPriv = slotTerms P s`), so an over-long
`sp.terms` makes the absorb not fit: it asks nothing and leaves the state `zeroDig`. That path is always refused:
the pure step returns an error, and the loop asks nothing after a refused slot. On an accepted slot the length is
pinned, `55 + 16·slotTerms P s` bytes, a geometry fact. So the fit is never adversary data on an accepted path. The
executable model (`ExecBlockVerify.slotStep`) and the code both check the count BEFORE the `pb-scalar` absorb; the
query-form split is an artefact of the oracle reformulation, not a missing check.

* `jcAbOC_trpGc` (an absorb whose fit is conditional: the post-condition holds when it fits), `jcScLoopOC_trpG`,
  `jcScVerifyOC_trpG` (the round fit `56 + 16·(degree + 1) ≤ L`);
* `jcSlotStepX_terms`, `jcJSlotStepX_terms`, `jcJStSlotStepX_terms` (an accepted slot's terms count is
  `slotTerms P s`);
* **`jcSlotStepOC_trpG`**, **`jcSlotsLoopOC_trpG`**, `jcStSlotStepOC_trpG`, **`jcStSlotsLoopOC_trpG`** (from a
  per-slot geometry fit `SlFit L P s`);
* at S: `slFit_PbS` (every slot of every block at `2^20 ≤ Lq`), **`xsS_slotsG`**, **`xsS_slots`** (NTX's `slots`
  field at `XsS`, 11 of 14).

No premise carries a conclusion: the fits are facts of S's public geometry. No probability bound; the constant is
untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the one-slot shape `oneSlotP`'s slot (degree `1`, one term) fits at
`L = 88`; failure control: it does not at `L = 87`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedKW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPar
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedSl

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 jPkR)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC jcScLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcScVerifyOC jcSlotStepOC jcSlotsLoopOC jcJSlotStepX jcSlotStepX)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotStepOC jcStSlotsLoopOC jcJStSlotStepX)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.XsS (XsS PbS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrW
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrM (jcSqOC_trpG jcChVecOC_trpG jcAbOC_trpG)

/-! ## 1. Transcript primitives with conditional fits -/

section Prim

variable {L : ℕ} {N : Lg L → QB L → Prop} {TI : Lg L → Tr → Prop}
  (hS : TrStep N TI (OpOK L)) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F)
include hS h47 hF

/-- **An absorb whose fit is not known**: its queries meet `N`; when it fits, the output meets `TI`. -/
theorem jcAbOC_trpGc (t : Tr) (l x : List UInt8) (hl : l.length ≠ 27 ∧ l.length ≠ 33) :
    TrpG N (fun lg => F lg ∧ TI lg t) (jcAbOC (L := L) t l x)
      (fun lg t' => F lg ∧ (48 + l.length + x.length ≤ L → TI lg t')) := by
  by_cases hfit : 48 + l.length + x.length ≤ L
  · exact trpG_mono (jcAbOC_trpG hS h47 hF t l x (NoTrP.opOK_abs l x hl hfit)) (fun _ h => h)
      (fun _ _ h => ⟨h.1, fun _ => h.2⟩)
  · have hn : ¬ (absorbMsg t.state l x).length ≤ L := by rw [absMsg_len]; exact hfit
    unfold jcAbOC
    rw [jOpsOC, dif_neg hn, jOpsOC]
    exact trpG_ret _ (fun lg h => ⟨h.1, fun h' => absurd h' hfit⟩)

/-- **The sumcheck round loop** (each round's length is checked before its absorb). -/
theorem jcScLoopOC_trpG (degree : ℕ) (hd : 56 + 16 * (degree + 1) ≤ L) :
    ∀ (j : ℕ) (claim : Fp2) (chs : List Fp2) (rounds : List (List Fp2)) (t : Tr),
      TrpG N (fun lg => F lg ∧ TI lg t) (jcScLoopOC (L := L) degree j claim chs rounds t)
        (fun lg r => F lg ∧ TI lg r.2)
  | _, _, _, [], t => trpG_ret _ (fun _ h => h)
  | j, claim, chs, s :: ss, t => by
    simp only [jcScLoopOC]
    split_ifs with h1
    · exact trpG_ret _ (fun _ h => h)
    · have hs : s.length = degree + 1 := not_not.mp h1
      split
      · split_ifs with h2
        · exact trpG_ret _ (fun _ h => h)
        · have hok : OpOK L (.absorb scLabel (s.flatMap Fp2.toBytes)) :=
            NoTrP.opOK_abs _ _ (by decide)
              (by rw [ZK60.Exec.Link.flatMap_toBytes_len, hs]; simp only [scLabel, List.length_cons,
                List.length_nil]; omega)
          refine trpG_bind (jcAbOC_trpG hS h47 hF t _ _ hok) fun t1 => ?_
          refine trpG_bind (jcSqOC_trpG hS h47 hF t1) fun r => ?_
          exact jcScLoopOC_trpG degree hd (j + 1) _ _ ss r.2
      · exact trpG_ret _ (fun _ h => h)

theorem jcScVerifyOC_trpG (claimed : Fp2) (degree nRounds : ℕ) (hd : 56 + 16 * (degree + 1) ≤ L)
    (rounds : List (List Fp2)) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (jcScVerifyOC (L := L) claimed degree nRounds rounds t)
      (fun lg r => F lg ∧ TI lg r.2) := by
  unfold jcScVerifyOC
  split_ifs
  · exact trpG_ret _ (fun _ h => h)
  · exact jcScLoopOC_trpG hS h47 hF degree hd 0 claimed [] rounds t

end Prim

/-! ## 2. An accepted slot's terms count -/

section Terms

theorem slExGuard_ok {b : Bool} {m : String} {u : Unit} (h : exGuard b m = .ok u) : b = false := by
  unfold exGuard at h
  cases b
  · rfl
  · simp only [ite_true] at h
    cases h

theorem slDefChecks_ok (P : BlockParams) (s : ℕ) (acc : Acc) (df : SlotDef) {u : Unit}
    (h : slotDefChecks P s acc df = .ok u) : (df.tabs.filter Tab.isPriv).length = slotTerms P s := by
  unfold slotDefChecks at h
  dsimp only at h
  by_contra hne
  have hc : (decide (s ≠ acc.cs.length) || decide ((df.tabs.filter Tab.isPriv).length ≠ slotTerms P s)
      || (decide (P.kind s = SlotKind.host) == df.hosted.isEmpty)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inr hne)
  rw [if_pos hc] at h
  cases h

/-- **An accepted slot's terms count is the geometry's.** -/
theorem jcSlotStepX_terms (P : BlockParams) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (dr : List Fp2 × Tr)
    (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) (r : SlotRec) (a : Acc) (t' : Tr)
    (h : jcSlotStepX P s hist sp acc dr ct sv t6 = .ok (r, a, t')) : sp.terms.length = slotTerms P s := by
  unfold jcSlotStepX at h
  obtain ⟨df, -, h⟩ := ex_bind_ok h
  obtain ⟨u1, h1, h⟩ := ex_bind_ok h
  obtain ⟨u2, -, h⟩ := ex_bind_ok h
  obtain ⟨u3, h3, -⟩ := ex_bind_ok h
  have e1 := slDefChecks_ok P s acc df h1
  have e3 := slExGuard_ok h3
  simp only [decide_eq_false_iff_not, not_not] at e3
  exact e3.trans e1

theorem jcJSlotStepX_terms (P : BlockParams) (k s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) (r : SlotRec) (a : Acc)
    (new : List (Lane × TermClaim)) (t' : Tr) (h : jcJSlotStepX P k s hist sp acc dr ct sv t6 = .ok (r, a, new, t')) :
    sp.terms.length = slotTerms P s := by
  unfold jcJSlotStepX at h
  obtain ⟨u, -, h⟩ := ex_bind_ok h
  obtain ⟨⟨r1, a1, t1⟩, hs, -⟩ := ex_bind_ok h
  exact jcSlotStepX_terms P s hist sp acc dr ct sv t6 r1 a1 t1 hs

theorem jcJStSlotStepX_terms (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof)
    (acc : Acc) (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr) (r : SlotRec)
    (a : Acc) (new : List (Lane × TermClaim)) (t' : Tr)
    (h : jcJStSlotStepX P sel s hist sp acc dr ct sv t6 = .ok (r, a, new, t')) : sp.terms.length = slotTerms P s := by
  unfold jcJStSlotStepX at h
  obtain ⟨u, -, h⟩ := ex_bind_ok h
  obtain ⟨⟨r1, a1, t1⟩, hs, -⟩ := ex_bind_ok h
  exact jcSlotStepX_terms P s hist sp acc dr ct sv t6 r1 a1 t1 hs

end Terms

/-! ## 3. The slot loops -/

/-- **The per-slot geometry fit**: a sumcheck round and the slot's terms fit `L`. -/
def SlFit (L : ℕ) (P : BlockParams) (s : ℕ) : Prop :=
  56 + 16 * ((slotShape P s).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P s ≤ L

section Loops

variable {L : ℕ} {N : Lg L → QB L → Prop} {TI : Lg L → Tr → Prop}
  (hS : TrStep N TI (OpOK L)) (h47 : 47 ≤ L) (hL80 : 80 ≤ L) {F : Lg L → Prop} (hF : AppM F)
include hS h47 hL80 hF

/-- The output predicate of a slot computation at `TI`: an accepted one ends on a transcript meeting `TI`. -/
def SOkG {α : Type} (TI : Lg L → Tr → Prop) (lg : Lg L) (x : Except String (α × Acc × List (Lane × TermClaim) × Tr)) :
    Prop := ∀ v, x = .ok v → TI lg v.2.2.2

/-- The prefix of both slot steps: draws, `pb-slot`, the mask challenge, `pb-scalar`, the sumcheck, `pb-term`. -/
theorem slotPre_trpG (P : BlockParams) (s : ℕ) (hfit : SlFit L P s) (sp : SlotProof) (claimed : List Fp2 → Fp2) (t : Tr)
    {β : Type} (X : List Fp2 × Tr → Fp2 × Tr → Except ScErr (Fp2 × List Fp2) × Tr → Tr →
      Except String (β × Acc × List (Lane × TermClaim) × Tr))
    (hX : ∀ dr ct sv t6 v, X dr ct sv t6 = .ok v → v.2.2.2 = t6 ∧ sp.terms.length = slotTerms P s) :
    TrpG N (fun lg => F lg ∧ TI lg t)
      ((jcChVecOC (L := L) t (P.draws s)).bind fun dr =>
        (jcAbOC dr.2 labPbSlot (le64 (UInt64.ofNat s))).bind fun t2 =>
          (jcSqOC t2).bind fun sq =>
            (jcAbOC sq.2 labPbScalar ([sp.scalar].flatMap Fp2.toBytes)).bind fun t4 =>
              (jcScVerifyOC (claimed dr.1) (slotShape P s).2.2
                  ((slotShape P s).1 + (slotShape P s).2.1) sp.rounds t4).bind fun sv =>
                (jcAbOC sv.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
                  .ret (X dr (challengeFp2Of sq.1, sq.2) sv t6))
      (fun lg x => F lg ∧ SOkG TI lg x) := by
  refine trpG_bind (jcChVecOC_trpG hS h47 hF _ t) fun dr => ?_
  refine trpG_bind (jcAbOC_trpG hS h47 hF dr.2 _ _ (NoTrP.opOK_abs _ _ (by decide)
    (by rw [le64_length]; simp only [labPbSlot, List.length_cons, List.length_nil]; omega))) fun t2 => ?_
  refine trpG_bind (jcSqOC_trpG hS h47 hF t2) fun sq => ?_
  refine trpG_bind (jcAbOC_trpG hS h47 hF sq.2 _ _ (NoTrP.opOK_abs _ _ (by decide)
    (by rw [ZK60.Exec.Link.flatMap_toBytes_len]; simp only [labPbScalar, List.length_cons, List.length_nil];
        omega))) fun t4 => ?_
  refine trpG_bind (jcScVerifyOC_trpG hS h47 hF _ _ _ hfit.1 _ t4) fun sv => ?_
  refine trpG_bind (jcAbOC_trpGc hS h47 hF sv.2 _ _ (by decide)) fun t6 => ?_
  refine trpG_ret _ fun lg h => ⟨h.1, fun v hv => ?_⟩
  obtain ⟨e1, e2⟩ := hX _ _ _ _ v hv
  rw [e1]
  refine h.2 ?_
  rw [ZK60.Exec.Link.flatMap_toBytes_len, e2]
  have := hfit.2
  simp only [labPbTerm, List.length_cons, List.length_nil]
  omega

theorem jcSlotStepOC_trpG (P : BlockParams) (k s : ℕ) (hfit : SlFit L P s) (hist : Hist) (sp : SlotProof)
    (acc : Acc) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (jcSlotStepOC (L := L) P k s hist sp acc t)
      (fun lg x => F lg ∧ SOkG TI lg x) := by
  unfold jcSlotStepOC
  exact slotPre_trpG hS h47 hL80 hF P s hfit sp (SrcRep.jcClaimed P s hist sp acc) t _ fun dr ct sv t6 v hv => by
    obtain ⟨r, a, new, t'⟩ := v
    exact ⟨(ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip.jcJSlotStepX_okD P k s hist sp acc dr ct sv t6 r a new t'
      hv).1, jcJSlotStepX_terms P k s hist sp acc dr ct sv t6 r a new t' hv⟩

theorem jcStSlotStepOC_trpG (P : BlockParams) (sel : Option Lane) (s : ℕ) (hfit : SlFit L P s) (hist : Hist)
    (sp : SlotProof) (acc : Acc) (t : Tr) :
    TrpG N (fun lg => F lg ∧ TI lg t) (jcStSlotStepOC (L := L) P sel s hist sp acc t)
      (fun lg x => F lg ∧ SOkG TI lg x) := by
  unfold jcStSlotStepOC
  exact slotPre_trpG hS h47 hL80 hF P s hfit sp (SrcRep.jcClaimed P s hist sp acc) t _ fun dr ct sv t6 v hv => by
    obtain ⟨r, a, new, t'⟩ := v
    exact ⟨RedKW.jcJStSlotStepX_t' P sel s hist sp acc dr ct sv t6 r a new t' hv,
      jcJStSlotStepX_terms P sel s hist sp acc dr ct sv t6 r a new t' hv⟩

/-- **THE BLOCK SLOT LOOP AT `N`**, from the per-slot fit at every slot. -/
theorem jcSlotsLoopOC_trpG (P : BlockParams) (hfit : ∀ s, SlFit L P s) (k : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      TrpG N (fun lg => F lg ∧ TI lg t) (jcSlotsLoopOC (L := L) P k b g a recs s sps acc ios t)
        (fun lg x => F lg ∧ SOkG TI lg x)
  | recs, s, [], acc, ios, t => trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv; exact h.2⟩)
  | recs, s, sp :: sps, acc, ios, t => by
    simp only [jcSlotsLoopOC]
    refine trpG_bind (jcSlotStepOC_trpG hS h47 hL80 hF P k s (hfit s) _ sp acc t) fun x => ?_
    rcases x with e | ⟨r, acc', new, t'⟩
    · exact trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv⟩)
    · refine trpG_mono (jcSlotsLoopOC_trpG P hfit k b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t') ?_
        (fun _ _ h => h)
      intro lg h
      exact ⟨h.1, h.2 _ rfl⟩

/-- **THE STAGE SLOT LOOP AT `N`**, from the per-slot fit at every slot's parameters. -/
theorem jcStSlotsLoopOC_trpG (P : BlockParams) (elog : ℕ → ℕ) (hfit : ∀ s, SlFit L (StageV.atLog P (elog s)) s)
    (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      TrpG N (fun lg => F lg ∧ TI lg t) (jcStSlotsLoopOC (L := L) P elog selOf b g a recs s sps acc ios t)
        (fun lg x => F lg ∧ SOkG TI lg x)
  | recs, s, [], acc, ios, t => trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv; exact h.2⟩)
  | recs, s, sp :: sps, acc, ios, t => by
    simp only [jcStSlotsLoopOC]
    refine trpG_bind (jcStSlotStepOC_trpG hS h47 hL80 hF _ _ s (hfit s) _ sp acc t) fun x => ?_
    rcases x with e | ⟨r, acc', new, t'⟩
    · exact trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv⟩)
    · refine trpG_mono (jcStSlotsLoopOC_trpG P elog hfit selOf b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t')
        ?_ (fun _ _ h => h)
      intro lg h
      exact ⟨h.1, h.2 _ rfl⟩

end Loops

/-! ## 4. At S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- Outside the geometry's slots the fit is trivial. -/
theorem slFit_out (L : ℕ) (hL : 72 ≤ L) (P : BlockParams) (s : ℕ) (hgt : P.geom.slots.length = P.geom.terms.length)
    (hs : P.geom.slots.length ≤ s) : SlFit L P s := by
  have h1 : slotShape P s = (0, 0, 0) := by
    unfold slotShape
    exact List.getD_eq_default _ _ hs
  have h2 : slotTerms P s = 0 := by
    unfold slotTerms
    exact List.getD_eq_default _ _ (hgt ▸ hs)
  unfold SlFit
  rw [h1, h2]
  show 56 + 16 * (0 + 1) ≤ L ∧ 55 + 16 * 0 ≤ L
  omega

/-- **Every slot of every block at S fits** `2^20 ≤ Lq`. -/
theorem slFit_PbS (hL20 : 2 ^ 20 ≤ Lq) (k s : ℕ) : SlFit Lq (PbS cfg k) s := by
  unfold PbS
  by_cases hs : s < (jPkR lrV2 cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening
      cfg.P₀.statement k).geom.slots.length
  · exact SBPar.jPkR_geomL _ _ _ _ _ _ Lq hL20 k s hs
  · exact slFit_out Lq (by omega) _ s (SBPar.jPkR_hgt _ _ _ _ _ _ k) (by omega)

variable {N : Lg Lq → QB Lq → Prop} {TI : Lg Lq → Tr → Prop}

/-- **`XsS`'s `slots` at any predicate.** -/
theorem xsS_slotsG (hS : TrStep N TI (OpOK Lq)) (hL20 : 2 ^ 20 ≤ Lq) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k blk fr ch t, TrpG N (fun lg => F lg ∧ TI lg t) ((XsS Lq cfg s).slots k blk fr ch t)
      (fun lg o => F lg ∧ ∀ v, o = some v → TI lg v.1) := by
  intro F hF k blk fr ch t
  show TrpG N _ ((jcSlotsLoopOC (PbS cfg k) k ch.1 ch.2.1 ch.2.2 [] 0 fr.1.slots {} [] t).bind fun x => .ret
    (match x with
      | .ok (_, acc, ios, t') => some (t', ios, acc)
      | .error _ => none)) _
  refine trpG_bind (jcSlotsLoopOC_trpG hS (by omega) (by omega) hF (PbS cfg k) (slFit_PbS Lq cfg hL20 k) k _ _ _
    [] 0 _ {} [] t) fun x => trpG_ret _ ?_
  intro lg h
  refine ⟨h.1, fun v hv => ?_⟩
  rcases x with e | ⟨rs, acc, ios, t'⟩
  · cases hv
  · cases hv
    exact h.2 _ rfl

/-- **NTX's `slots` AT `XsS`** (NoTraceC, 11 of 14). -/
theorem xsS_slots (hL64 : Lq < 2 ^ 64) (hL20 : 2 ^ 20 ≤ Lq) (kJ : Dig) (s : ClsStmt Hdr) :
    ∀ F, AppM F → ∀ k blk fr ch t, TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) ((XsS Lq cfg s).slots k blk fr ch t)
      (fun lg o => F lg ∧ ∀ v, o = some v → TrOK kJ lg v.1) :=
  xsS_slotsG Lq cfg (trStep_ntq kJ hL64 (by omega)) hL20 s

end AtS

/-! ## 5. Non-vacuity -/

section NonVac

open ZK60.J.Blk (oneSlotP)

/-- The one-slot shape's slot `0` (degree `1`, one term) fits at `L = 88`. -/
theorem fx_slFit : SlFit 88 oneSlotP 0 := by
  show 56 + 16 * ((1 : ℕ) + 1) ≤ 88 ∧ 55 + 16 * (1 : ℕ) ≤ 88
  omega

theorem fx_slFit_fail : ¬ SlFit 87 oneSlotP 0 := by
  show ¬ (56 + 16 * ((1 : ℕ) + 1) ≤ 87 ∧ 55 + 16 * (1 : ℕ) ≤ 87)
  omega

/-- Honest: the one-slot shape's slot fits at `L = 88`; control: it does not at `L = 87` (the round fit is
load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := SlFit 88 oneSlotP 0 ∧ ¬ SlFit 87 oneSlotP 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_slFit, fx_slFit_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedSl
