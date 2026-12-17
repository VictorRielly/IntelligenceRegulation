/-
J8 completeness, the squeeze-freshness premise, part 18 (item 3 of the session-45 brief, the generic layer): **per-site
query models from disciplined anchors**.

`FreshLogJ.squeezeFreshSR_of_log` asks, for each site `(c, kind, idx)` and coins, a query model whose run is the site's
context and whose log is below the site transcript's counter. This file reduces that to per-ANCHOR obligations:

* `pairE E s`: an extractor's transcript and bad digests at a sample (`none` unless both `trOf` and `prevOf` are
  `some`); **`siteCtxOfCR_eq`**: `SealedFreshRJ.siteCtxOfCR` is `FreshLogJ.ctxOfTB` of it;
* **`squeezeFreshSR_of_disc`**: `JDeployedSqueezeFreshSR` (empty collision predicate) from per-site models whose run is
  `pairE (siteCR lrV2 ..) ..` at S's objects (`dInstS`, `dT0R`, `dSampleS`, as in `SealedFreshRJ.deployedCtxSR`),
  disciplined from counter `0` under a key `k` (`FreshStepJ.Disc`), whose site transcripts carry `k`, and which ask
  fewer than `2^64` queries (`len_lt_of_bounded`: from an `OC.Bounded` bound);
* the generic per-site constructor: an anchor model `A` (a transcript the run reaches, with a value) followed by a
  guarded number of draws (`anchorTail A step g`, through `drawTailOC`): **`disc_anchorTail`** (disciplined whenever the
  anchor is), **`anchorTail_run`** (the reached transcript is `InstalledCover28Base.drawTrAt`, the context reads the
  draws), `anchorTail_key` (the draws keep the anchor's key, `chalVec_keyJ`), `anchorTail_bounded`. Every site of the 28
  cursors is an anchor followed by draws, so one anchor model serves all the sites read from it.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the toy start, one draw's log is below the reached counter `1`;
failure control: it is NOT below the start's own counter `0` (the draw asks the start's squeeze point), so the counter
the model returns is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshPinsJ
import ZK60Formal.Lib.SegmentRun.JHonest.SealedFreshRJ
import ZK60Formal.HidingMerkle

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteTailJ

open ZK60 ZK60.Exec ZK60.J
open ZK60.HonestClassify (squeezeMsg_length)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (SiteExtractor drawTrAt)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (badDigs)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ (LogBelow ctxOfTB squeezeFreshSR_of_log logBelow_bind logBelow_ret
  logBelow_jcChVecOC toyT)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc DiscX oC logBelow_of_disc disc_obind disc_ret disc_mono_e discX_d_eq
  discX_bindT discX_ret discX_jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcChVecOC jcChVecOC_run jcChVecOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_bounded ret_bounded)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Site contexts through an extractor's pair -/

section Pair

/-- An extractor's transcript and bad digests at a sample. -/
noncomputable def pairE (E : SiteExtractor) (s : NativeWiring.NativeSample) : Option (Tr × Finset Dig) :=
  match E.trOf s, E.prevOf s with
  | some tr, some x => some (tr, badDigs (E.bad x))
  | _, _ => none

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule) in
/-- **The site context is `ctxOfTB` of the extractor's pair.** -/
theorem siteCtxOfCR_eq (lr : LeafRule) (Lq : ℕ) (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : JRunInterface.Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample) :
    SealedFreshRJ.siteCtxOfCR lr Lq P t0 c kind idx s
      = ctxOfTB Lq (pairE (SealedCoverRJ.siteCR lr P t0 c kind idx) s) := by
  unfold SealedFreshRJ.siteCtxOfCR pairE ctxOfTB
  cases (SealedCoverRJ.siteCR lr P t0 c kind idx).trOf s <;>
    cases (SealedCoverRJ.siteCR lr P t0 c kind idx).prevOf s <;> rfl

end Pair

/-! ## 2. The premise from disciplined per-site models -/

section Assembly

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JHonest.SealedFreshRJ (JDeployedSqueezeFreshSR)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (dStmtS dInstS dT0R dSampleS)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- **The squeeze-freshness premise from disciplined per-site models**: each site's model runs to the site extractor's
pair at S's objects, is disciplined from counter `0` under `k`, its site transcripts carry `k`, and it asks fewer than
`2^64` queries. -/
theorem squeezeFreshSR_of_disc (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v) (k : Option Dig)
    (M : (c : JRunInterface.Cursor) → (kind : Fin 7) → Fin (cursorSiteCounts c kind) →
      JFullSaltedCoins rJ tJ rB tB → OC (QB Lq) Dig (Option (Tr × Finset Dig)))
    (hrun : ∀ c kind idx cs G, (M c kind idx cs).run G =
      pairE (SealedCoverRJ.siteCR lrV2 (dInstS Lq hL20 R cfg tok v G cs)
          (dT0R Lq R cfg G (dStmtS Lq hL20 R cfg tok v G cs)) c kind idx)
        (dSampleS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs))
    (hdisc : ∀ c kind idx cs (G : QB Lq → Dig),
      Disc k G 0 0 (oC fun p : Tr × Finset Dig => p.1.counter.toNat) (M c kind idx cs))
    (hkey : ∀ c kind idx cs G tr B, (M c kind idx cs).run G = some (tr, B) → tr.key = k)
    (hbud : ∀ c kind idx cs (G : QB Lq → Dig), (OC.queries G (M c kind idx cs)).length < 2 ^ 64) :
    JDeployedSqueezeFreshSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False) := by
  refine squeezeFreshSR_of_log Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv M ?_ ?_
  · intro c kind idx cs G
    rw [hrun]
    exact siteCtxOfCR_eq lrV2 Lq _ _ c kind idx _
  · intro c kind idx cs G tr B h
    rw [hkey c kind idx cs G tr B h]
    refine logBelow_of_disc (hdisc c kind idx cs G) ?_ (by rw [Nat.zero_add]; exact hbud c kind idx cs G)
    rw [h]
    rfl

end Assembly

/-! ## 3. Anchors followed by draws -/

section Tail

variable {L : ℕ} {Y : Type}

/-- **The draws keep the key.** -/
theorem chalVec_keyJ (H : HIn → Dig) : ∀ (n : ℕ) (t : Tr), (t.challengeFp2Vec H n).2.key = t.key
  | 0, _ => rfl
  | n + 1, t => chalVec_keyJ H n (t.challengeFp2 H).2

/-- **`j` draws from `t`**, returning the reached transcript and a context computed from the draws. -/
def drawTailOC (t : Tr) (j : ℕ) (g : List Fp2 → Finset Dig) : OC (QB L) Dig (Option (Tr × Finset Dig)) :=
  (jcChVecOC t j).bind fun p => .ret (some (p.2, g p.1))

/-- **An anchor followed by draws**: the anchor names a transcript and a value; the value decides whether the site is
reached (`step`, the number of draws) and its bad digests (`g`, from the draws). -/
def anchorTail (A : OC (QB L) Dig (Option (Tr × Y))) (step : Y → Option ℕ) (g : Y → List Fp2 → Finset Dig) :
    OC (QB L) Dig (Option (Tr × Finset Dig)) :=
  obind A fun a => match step a.2 with
    | none => .ret none
    | some j => drawTailOC a.1 j (g a.2)

theorem drawTailOC_run (G : QB L → Dig) (t : Tr) (j : ℕ) (g : List Fp2 → Finset Dig) :
    (drawTailOC t j g).run G = some (drawTrAt (liftH G) t j, g (t.challengeFp2Vec (liftH G) j).1) := by
  unfold drawTailOC
  rw [OC.run_bind, jcChVecOC_run]
  rfl

/-- **The run of an anchor followed by draws.** -/
theorem anchorTail_run (G : QB L → Dig) (A : OC (QB L) Dig (Option (Tr × Y))) (step : Y → Option ℕ)
    (g : Y → List Fp2 → Finset Dig) :
    (anchorTail A step g).run G = (A.run G).bind fun a => (step a.2).map fun j =>
      (drawTrAt (liftH G) a.1 j, g a.2 (a.1.challengeFp2Vec (liftH G) j).1) := by
  unfold anchorTail obind
  rw [OC.run_bind]
  rcases A.run G with _ | ⟨t, y⟩
  · rfl
  · change (match step y with
      | none => OC.ret none
      | some j => drawTailOC t j (g y)).run G = (step y).map _
    rcases step y with _ | j
    · rfl
    · exact drawTailOC_run G t j (g y)

/-- **The reached transcript keeps the anchor's key.** -/
theorem anchorTail_key (G : QB L → Dig) (k : Option Dig) (A : OC (QB L) Dig (Option (Tr × Y))) (step : Y → Option ℕ)
    (g : Y → List Fp2 → Finset Dig) (hk : ∀ t y, A.run G = some (t, y) → t.key = k) (tr : Tr) (B : Finset Dig)
    (h : (anchorTail A step g).run G = some (tr, B)) : tr.key = k := by
  rw [anchorTail_run] at h
  rcases hA : A.run G with _ | ⟨t, y⟩
  · rw [hA] at h; cases h
  · rw [hA] at h
    change (step y).map _ = some (tr, B) at h
    obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, -⟩ := Prod.mk.inj hj
    exact (chalVec_keyJ (liftH G) j t).trans (hk t y hA)

/-- **The query budget of an anchor followed by draws.** -/
theorem anchorTail_bounded (A : OC (QB L) Dig (Option (Tr × Y))) (step : Y → Option ℕ) (g : Y → List Fp2 → Finset Dig)
    {a b : ℕ} (hA : A.Bounded a) (hs : ∀ y j, step y = some j → j ≤ b) : (anchorTail A step g).Bounded (a + b) := by
  unfold anchorTail
  refine obind_bounded hA fun x => ?_
  rcases hx : step x.2 with _ | j
  · exact ret_bounded (I := QB L) (O := Dig) _ b
  · unfold drawTailOC
    exact OC.Bounded.mono (OC.Bounded.bind (jcChVecOC_bounded x.1 j) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0)
      (by have := hs x.2 j hx; omega)

/-- The budget premise from an `OC.Bounded` bound below `2^64`. -/
theorem len_lt_of_bounded {α : Type} (G : QB L → Dig) {A : OC (QB L) Dig α} {b : ℕ} (hA : A.Bounded b)
    (hb : b < 2 ^ 64) : (OC.queries G A).length < 2 ^ 64 :=
  lt_of_le_of_lt (OC.length_queries_le G A b hA) hb

variable (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

/-- **`j` draws advance exactly `j`.** -/
theorem discX_drawTailOC (t : Tr) (j : ℕ) (g : List Fp2 → Finset Dig) :
    DiscX k G t.counter.toNat j (oC fun p : Tr × Finset Dig => p.1.counter.toNat) (drawTailOC t j g) :=
  discX_d_eq (Nat.add_zero j) (discX_bindT (discX_jcChVecOC G k h47 t j)
    (discX_ret _ fun _ hm => (Option.some.inj hm).symm))

/-- **An anchor followed by draws is disciplined whenever the anchor is.** -/
theorem disc_anchorTail {n e : ℕ} (A : OC (QB L) Dig (Option (Tr × Y))) (step : Y → Option ℕ)
    (g : Y → List Fp2 → Finset Dig) (hA : Disc k G n e (oC fun a : Tr × Y => a.1.counter.toNat) A) :
    Disc k G n e (oC fun p : Tr × Finset Dig => p.1.counter.toNat) (anchorTail A step g) := by
  have h := disc_obind (e2 := 0) (cB := fun p : Tr × Finset Dig => p.1.counter.toNat) hA
    (f := fun a => match step a.2 with
      | none => .ret none
      | some j => drawTailOC a.1 j (g a.2)) fun a _ => by
    rcases step a.2 with _ | j
    · exact disc_ret _ fun _ hm => by cases hm
    · exact disc_mono_e (Nat.zero_le _) (discX_drawTailOC G k h47 a.1 j (g a.2)).disc
  rw [Nat.add_zero] at h
  exact h

end Tail

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a start transcript and an oracle at `L = 64`; premise: the start is the toy start;
conclusion: one draw's log is below the reached counter (`start + 1`), and (failure control) it is NOT below the start's
own counter: the draw asks the start's squeeze point. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Tr × (QB 64 → Dig)
  premises p := p.1 = toyT
  honestAccepts p :=
    LogBelow p.1.key (p.1.counter.toNat + 1) p.2 (drawTailOC (L := 64) p.1 1 fun _ => ∅) ∧
    ¬ LogBelow p.1.key p.1.counter.toNat p.2 (drawTailOC (L := 64) p.1 1 fun _ => ∅)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(toyT, fun _ => zeroDig), rfl, ?_, ?_⟩
  · exact logBelow_bind (logBelow_jcChVecOC _ _ toyT 1 (by decide)) (logBelow_ret _)
  · intro h
    have hl : (squeezeMsg zeroDig 0).length ≤ 64 := by rw [squeezeMsg_length]; omega
    have hmem : ((none, ⟨squeezeMsg zeroDig 0, hl⟩) : QB 64) ∈
        OC.queries (fun _ : QB 64 => zeroDig) (drawTailOC (L := 64) toyT 1 fun _ => ∅) := by
      unfold drawTailOC
      rw [OC.queries_bind]
      refine List.mem_append_left _ ?_
      unfold jcChVecOC
      rw [OC.queries_bind]
      refine List.mem_append_left _ ?_
      unfold jcSqOC
      split
      · rw [OC.queries_ask]; exact List.mem_cons.mpr (Or.inl rfl)
      · rename_i h'; exact absurd hl h'
    obtain ⟨st, c, -, hc⟩ := h _ hmem rfl (squeezeMsg_length _ _)
    exact Nat.not_lt_zero _ hc

end ZK60.Lib.SegmentRun.JHonest.SiteTailJ
