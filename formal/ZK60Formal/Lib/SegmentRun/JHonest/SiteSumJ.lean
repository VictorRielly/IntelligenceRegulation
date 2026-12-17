/-
J8 completeness, the squeeze-freshness premise, part 30 (item 2 of the session-48 brief, generic layer): **the
sumcheck round sites by queries** (kind 3, every stage).

A kind-3 site `(i, j)` is the slot-`i` transcript at sumcheck round `m + j` (`InstalledCover28Base.scChalTrAt` over the
honest slot proof's rounds from `slotT4`), read from the prover's cursor at slot `i`. The prover's full slot would
ask the rounds past the site, so the model computes only the rounds up to the site:
* **`scPreOC n p t j`**: the first `j` rounds of the prover (`absorb` of the round polynomial, then the challenge),
  then the absorb of round `j` (none when `j ≥ n`); **`scPreOC_run`**: its run is `scChalTrAt` over
  `scProve`'s rounds (the prefix of the prover's rounds is what the prover's own run absorbs), **`discX_scPreOC`**
  (exactly `j` squeezes), `scPreOC_bounded` (`2 n`), `scPreOC_key`;
* **`scSiteOC Q D i hist acc t n`**: the slot's draws, `define`, `pb-slot`, the CFS squeeze, `pb-scalar`, then
  `scPreOC`; **`scSiteOC_run`** (the extractor's body: a refusal of `define` names nothing, else `scChalTrAt` over
  `slotSP`'s rounds from `slotT4`), **`disc_scSiteOC`** (exact: draws, `1`, then the rounds), `scSiteOC_key`,
  **`scSiteOC_bounded`** (within one slot's budget `QLSlot.jStPB`);
* `pairE_unitDeg`: a degree-site extractor's pair (bad set `{0, 1}`, no oracle).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a zero-round prover names no round site with no query; failure
control: a one-round prover's round `0` site absorbs (it is not the empty model).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInSlotJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteSumJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStPB slotPB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded jcAbOC jcAbOC_run jcAbOC_bounded
  jcChVecOC jcChVecOC_run jcChVecOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (scChalTrAt unitDegExtractor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc DiscX oC disc_mono_e discX_bindT discX_ret discX_d_eq discX_jcAbOC
  discX_jcSqOC discX_jcChVecOC)
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (discX_err)
open ZK60.Lib.SegmentRun.JHonest.SiteTailJ (pairE)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The prover's rounds up to a site -/

section Pre

variable {L : ℕ}

/-- **The prover's rounds up to round `j`**: `j` rounds (absorb, challenge), then the absorb of round `j`. -/
def scPreOC : (n : ℕ) → WProver n → Tr → ℕ → OC (QB L) Dig (Option Tr)
  | 0, _, _, _ => .ret none
  | _ + 1, p, t, 0 => (jcAbOC t scLabel (p.1.flatMap Fp2.toBytes)).bind fun t1 => .ret (some t1)
  | n + 1, p, t, j + 1 =>
    (jcAbOC t scLabel (p.1.flatMap Fp2.toBytes)).bind fun t1 =>
    (jcSqOC t1).bind fun r => scPreOC n (p.2 (challengeFp2Of r.1)) r.2 j

theorem scPreOC_run (G : QB L → Dig) : ∀ (n : ℕ) (p : WProver n) (t : Tr) (j : ℕ),
    (scPreOC n p t j).run G = scChalTrAt (liftH G) (scProve (liftH G) n p t).1 t j
  | 0, _, _, _ => rfl
  | n + 1, p, t, 0 => by
    simp only [scPreOC, OC.run_bind, jcAbOC_run, OC.run]
    rfl
  | n + 1, p, t, j + 1 => by
    simp only [scPreOC, OC.run_bind, jcAbOC_run, jcSqOC_run]
    rw [scPreOC_run G n]
    rfl

theorem scPreOC_bounded : ∀ (n : ℕ) (p : WProver n) (t : Tr) (j : ℕ), (scPreOC (L := L) n p t j).Bounded (2 * n)
  | 0, _, _, _ => trivial
  | n + 1, p, t, 0 => by
    refine OC.Bounded.mono (q := 1 + 0) (OC.Bounded.bind (jcAbOC_bounded (L := L) t _ _) fun t1 =>
      QLBase.ret_bounded (I := QB L) (O := Dig) _ 0) (by omega)
  | n + 1, p, t, j + 1 => by
    refine OC.Bounded.mono (q := 1 + (1 + 2 * n)) ?_ (by omega)
    exact OC.Bounded.bind (jcAbOC_bounded (L := L) t _ _) fun t1 =>
      OC.Bounded.bind (jcSqOC_bounded (L := L) t1) fun r => scPreOC_bounded n _ r.2 j

variable (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)

include h47 in
/-- **The rounds up to a site advance exactly `j` squeezes.** -/
theorem discX_scPreOC : ∀ (n : ℕ) (p : WProver n) (t : Tr) (j : ℕ),
    DiscX k G t.counter.toNat j (oC fun t' : Tr => t'.counter.toNat) (scPreOC n p t j)
  | 0, _, _, _ => discX_err _ rfl
  | n + 1, p, t, 0 => by
    rw [scPreOC]
    refine discX_d_eq (show 0 + 0 = 0 by omega) (discX_bindT (discX_jcAbOC G k h47 t _ _) ?_)
    exact discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | n + 1, p, t, j + 1 => by
    rw [scPreOC]
    refine discX_d_eq (show 0 + (1 + j) = j + 1 by omega) (discX_bindT (discX_jcAbOC G k h47 t _ _) ?_)
    exact discX_bindT (discX_jcSqOC G k h47 _) (discX_scPreOC n _ _ j)

theorem scChalTrAt_key (H : HIn → Dig) : ∀ (rounds : List (List Fp2)) (t t' : Tr) (j : ℕ),
    scChalTrAt H rounds t j = some t' → t'.key = t.key
  | [], _, _, _, h => by cases h
  | s :: _, t, t', 0, h => by
    cases h
    rfl
  | s :: ss, t, t', j + 1, h => (scChalTrAt_key H ss _ t' j h).trans rfl

end Pre

/-! ## 2. A kind-3 site after a cursor -/

section Site

variable {L : ℕ}

/-- **A kind-3 site's tail by queries**: the slot's draws, `define`, `pb-slot`, the CFS squeeze, `pb-scalar`, then
the prover's rounds up to round `n`. -/
def scSiteOC (Q : BlockParams) (D : SlotData Q) (i : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (n : ℕ) :
    OC (QB L) Dig (Option (Tr × Unit)) :=
  (jcChVecOC t (Q.draws i)).bind fun dr =>
  match Q.define i hist dr.1 with
  | .error _ => .ret none
  | .ok df =>
    (jcAbOC dr.2 labPbSlot (le64 (UInt64.ofNat i))).bind fun t2 =>
    (jcSqOC t2).bind fun sq =>
    (jcAbOC sq.2 labPbScalar ([D.scalar i hist acc df (challengeFp2Of sq.1)].flatMap Fp2.toBytes)).bind fun t4 =>
    (scPreOC (slotN Q i) (D.strat i hist acc df (challengeFp2Of sq.1)) t4 n).bind fun o =>
      .ret (o.map fun t' => (t', ()))

/-- **A kind-3 site's transcript after a cursor** (the extractors' body): a refusal of `define` names nothing, else
`scChalTrAt` over the honest slot proof's rounds from `slotT4`. -/
def scSiteAt (H : HIn → Dig) (Q : BlockParams) (D : SlotData Q) (i : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (n : ℕ) :
    Option Tr :=
  match Q.define i hist (t.challengeFp2Vec H (Q.draws i)).1 with
  | .error _ => none
  | .ok df => scChalTrAt H (slotSP H Q D i hist acc t df).rounds
      (slotT4 H Q i t (slotSP H Q D i hist acc t df).scalar) n

/-- **The tail's run is the extractor's body.** -/
theorem scSiteOC_run (G : QB L → Dig) (Q : BlockParams) (D : SlotData Q) (i : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (n : ℕ) :
    (scSiteOC Q D i hist acc t n).run G = (scSiteAt (liftH G) Q D i hist acc t n).map fun t' => (t', ()) := by
  unfold scSiteOC scSiteAt
  rw [OC.run_bind, jcChVecOC_run]
  cases Q.define i hist (t.challengeFp2Vec (liftH G) (Q.draws i)).1 with
  | error e => rfl
  | ok df =>
    dsimp only
    simp only [OC.run_bind, jcAbOC_run, jcSqOC_run, scPreOC_run, OC.run]
    rfl

theorem scSiteOC_bounded (Q : BlockParams) (D : SlotData Q) (i : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (n : ℕ) :
    (scSiteOC (L := L) Q D i hist acc t n).Bounded (jStPB Q i) := by
  unfold scSiteOC
  refine OC.Bounded.mono (q := Q.draws i + (1 + (1 + (1 + (2 * slotN Q i + 0))))) ?_ (by
    unfold jStPB slotPB
    omega)
  refine OC.Bounded.bind (jcChVecOC_bounded (L := L) t (Q.draws i)) fun dr => ?_
  split
  · trivial
  · refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t2 => ?_
    refine OC.Bounded.bind (jcSqOC_bounded (L := L) t2) fun sq => ?_
    refine OC.Bounded.bind (jcAbOC_bounded (L := L) _ _ _) fun t4 => ?_
    exact OC.Bounded.bind (scPreOC_bounded _ _ _ n) fun _ => QLBase.ret_bounded (I := QB L) (O := Dig) _ 0

variable (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)

include h47 in
/-- **The tail is disciplined from the cursor's counter** (exact: the draws, the CFS squeeze, the rounds). -/
theorem disc_scSiteOC (Q : BlockParams) (D : SlotData Q) (i : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (n : ℕ) :
    Disc k G t.counter.toNat 0 (oC fun a : Tr × Unit => a.1.counter.toNat) (scSiteOC Q D i hist acc t n) := by
  unfold scSiteOC
  refine disc_mono_e (Nat.zero_le _) (FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0)
    (c := fun p : List Fp2 × Tr => p.2.counter.toNat) (disc_mono_e (Nat.zero_le _)
      (discX_jcChVecOC G k h47 t _).disc) fun dr => ?_)
  split
  · exact FreshStepJ.disc_ret _ fun _ hm => by cases hm
  · refine disc_mono_e (Nat.zero_le _) (FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0)
      (c := fun t' : Tr => t'.counter.toNat) (disc_mono_e (Nat.zero_le _) (discX_jcAbOC G k h47 _ _ _).disc)
        fun t2 => ?_)
    refine disc_mono_e (Nat.zero_le _) (FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0)
      (c := fun p : Dig × Tr => p.2.counter.toNat) (disc_mono_e (Nat.zero_le _) (discX_jcSqOC G k h47 _).disc)
        fun sq => ?_)
    refine disc_mono_e (Nat.zero_le _) (FreshBlkJ.disc_bindV (e1 := 0) (e2 := 0)
      (c := fun t' : Tr => t'.counter.toNat) (disc_mono_e (Nat.zero_le _) (discX_jcAbOC G k h47 _ _ _).disc)
        fun t4 => ?_)
    exact SiteInCurJ.disc_omap (fun t' : Tr => (t', ())) (fun _ => rfl)
      (disc_mono_e (Nat.zero_le _) (discX_scPreOC G k h47 _ _ t4 n).disc)

/-- **The site's transcript carries the cursor's key.** -/
theorem scSiteOC_key (Q : BlockParams) (D : SlotData Q) (i : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (n : ℕ)
    (t' : Tr) (y : Unit) (h : (scSiteOC Q D i hist acc t n).run G = some (t', y)) : t'.key = t.key := by
  rw [scSiteOC_run] at h
  unfold scSiteAt at h
  revert h
  cases Q.define i hist (t.challengeFp2Vec (liftH G) (Q.draws i)).1 with
  | error e => intro h; cases h
  | ok df =>
    intro h
    obtain ⟨t1, ht1, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    exact (scChalTrAt_key _ _ _ _ _ ht1).trans (SiteCurJ.slotT4_key _ _ _ _ _)

end Site

/-- **A degree-site extractor's pair**: its transcript with the bad set `{0, 1}` (no oracle). -/
theorem pairE_unitDeg (f : NativeWiring.NativeSample → Option Tr) (s : NativeWiring.NativeSample) :
    pairE (unitDegExtractor f) s = (f s).map fun tr => (tr, badDigs ({0, 1} : Finset shdP_K)) := by
  unfold pairE
  cases h : f s <;> simp [unitDegExtractor, h]

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a round count; premise: it is `0`; conclusion: the rounds model at `0` rounds names no
site at any oracle, start and round; failure control: a one-round prover's round-`0` site is named. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := (∀ (G : QB 64 → Dig) (p : WProver n) (t : Tr) (j : ℕ), (scPreOC n p t j).run G = none) ∧
    ∀ (G : QB 64 → Dig) (p : WProver 1) (t : Tr), ((scPreOC 1 p t 0).run G).isSome = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun _ _ _ _ => rfl, fun G p t => by
    simp only [scPreOC, OC.run_bind]
    rfl⟩

end ZK60.Lib.SegmentRun.JHonest.SiteSumJ
