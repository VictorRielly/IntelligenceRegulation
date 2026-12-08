/-
J8 completeness, the squeeze-freshness premise, part 14 (item 1 of the session-44 brief, block stage `hblk`, the tower
fork's prover-only parts): **the block tower prover's own computations ask no squeeze under the run key**.

Besides its bind on the run transcript and its inner verifier re-run, the block tower prover
(`QLTowerB.produceBlockTowerOC`) runs, under its fresh first-opening transcripts (key `some K_open`) and the roles'
tag keys:

* the masked fold: `ko_makeRoundOC`, `ko_makeRoundsOC`, `ko_replayFoldOC`, **`ko_proveMaskedFoldOC`** (generic in its
  start: the round state's transcript keeps the start's key), **`ko_blockStartOC`** (the block's first-rung start, keyed
  `some K_open`), `ko_laterStartOC`;
* the commitments at the D109 leaf rule: `ko_commitSourceOC`, `ko_afterSwitchOC`;
* the suffix: **`ko_proveLaterOC`**, `ko_proveBaseLineOC`, **`ko_proveSuffixOC`** (from W2's batch keyed `kk ≠ k`);
* the encoding and the decoding: `packOCR_keysQ`, **`ko_firstEncodeOC`**, **`ko_decTowerOC`** (the wire decode the
  verifier asks first).

The tag keys enter through `hR : ∀ k', RoleK tags k' → k' ≠ k` (at S: `KeyTailS.twK_ne_key`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the zero-round fold from a state keyed `some 0` keeps the key and asks no
squeeze under `none`; failure control: the state's key is not `none`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshKeyJ
import ZK60Formal.Lib.SegmentRun.JHonest.FreshStartJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshKeyPJ

open ZK60 ZK60.Exec ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshKeyJ
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (logBelow_commitRowsWithOC)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono KQ TagK RoleK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS (expandOCR_keysQ lrV2OC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (firstDecodeOC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (jcDecTowerOC_allQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcLaterT0OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind jcOGuard)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (commitSourceOC commitRowsOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFold (makeRoundOC makeRoundsOC replayFoldOC proveMaskedFoldOC foldInit)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerB (blockStartOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerP (laterStartOC afterSwitchOC proveLaterOC proveBaseLineOC proveSuffixOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (packOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC firstDecodeOC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The masked fold -/

theorem oq_some {α : Type} {P : α → Prop} {x : α} (h : P x) : OQJ P (some x) :=
  fun _ ha => Option.some.inj ha ▸ h

theorem oq_ite {α : Type} {P : α → Prop} (c : Prop) [Decidable c] (x : α) (h : P x) :
    OQJ P (if c then some x else none) := by
  split_ifs
  · exact oq_some h
  · exact oq_none P

/-- A triple's transcript (stated through `P` so that no check compares the triple's field values). -/
theorem oq_triple (P : Tr → Prop) (a b : Fp2) (t : Tr) (h : P t) :
    OQJ (fun r : Fp2 × Fp2 × Tr => P r.2.2) (some (a, b, t)) :=
  oq_some h

theorem oq_ite_triple (P : Tr → Prop) (c : Prop) [Decidable c] (a b : Fp2) (t : Tr) (h : P t) :
    OQJ (fun r : Fp2 × Fp2 × Tr => P r.2.2) (if c then some (a, b, t) else none) :=
  oq_ite c _ h

section Fold

variable {L : ℕ} {G : QB L → Dig} {k kk : Option Dig} (hk : kk ≠ k)
include hk

theorem ko_makeRoundOC (k' : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) (hs : s.tr.key = kk) :
    KO G k (OQJ fun r : (Fp2 × Fp2) × RoundState => r.2.tr.key = kk) (makeRoundOC k' u eps s) := by
  unfold makeRoundOC
  split_ifs
  · exact ko_none _
  · refine ko_bind (ko_jcAdvanceOC hk hs _ _) fun r hr => ko_ret _ fun a ha => ?_
    rcases r with _ | ⟨x, tg, tr⟩
    · cases ha
    · rw [← Option.some.inj ha]
      exact hr _ rfl

theorem ko_makeRoundsOC (k' : ℕ) (u : List Fp2) (eps : Fp2) : ∀ (n : ℕ) (s : RoundState), s.tr.key = kk →
    KO G k (OQJ fun r : List (Fp2 × Fp2) × RoundState => r.2.tr.key = kk) (makeRoundsOC k' u eps n s)
  | 0, s, hs => ko_ret _ (oq_some hs)
  | n + 1, s, hs => by
    rw [makeRoundsOC]
    exact ko_obind (ko_makeRoundOC hk k' u eps s hs) fun r hr =>
      ko_obind (ko_makeRoundsOC k' u eps n r.2 hr) fun r' hr' => ko_ret _ (oq_some hr')

theorem ko_replayFoldOC (initial after : RoundState) (words : List (Fp2 × Fp2)) (hi : initial.tr.key = kk) :
    KO G k (OQJ fun r : RoundState => r.tr.key = kk) (replayFoldOC initial after words) := by
  unfold replayFoldOC
  exact ko_obind (ko_jcFoldRoundsOC hk hi _ _ _ _) fun r hr => ko_ret _ (oq_some hr)

/-- **The masked fold keeps its start's key** (generic in the start). -/
theorem ko_proveMaskedFoldOC (s : Shp) (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB L) Dig (Option (Fp2 × Fp2 × Tr)))
    (hst : ∀ sum, KO G k (OQJ fun r : Fp2 × Fp2 × Tr => r.2.2.key = kk) (startOC sum)) :
    KO G k (OQJ fun r : FoldP × RoundState => r.2.tr.key = kk) (proveMaskedFoldOC s coeff data pads u startOC) := by
  unfold proveMaskedFoldOC
  split_ifs
  · refine ko_obind (hst _) fun r0 h0 => ?_
    have h0' : (foldInit s coeff data pads r0.2.1 r0.2.2).tr.key = kk := by
      unfold foldInit
      exact h0
    refine ko_obind (ko_makeRoundsOC hk _ _ _ _ (foldInit s coeff data pads r0.2.1 r0.2.2) h0') fun r1 h1 => ?_
    refine ko_obind (ko_replayFoldOC hk (foldInit s coeff data pads r0.2.1 r0.2.2) _ _ h0') fun next hn => ?_
    exact ko_ret _ (oq_ite _ _ hn)
  · exact ko_none _
  · exact ko_none _

theorem ko_laterStartOC (T : Trans) (root : Dig) (batch : Batch) (sum : Fp2) (hb : batch.tr.key = kk) :
    KO G k (OQJ fun r : Fp2 × Fp2 × Tr => r.2.2.key = kk) (laterStartOC T root batch sum) := by
  unfold laterStartOC jcLaterT0OC
  exact ko_bind (ko_jOpsOC hk hb _) fun t ht => ko_obind (ko_jcDrawFieldOC hk ht _) fun r hr =>
    ko_ret _ (oq_triple (fun t => t.key = kk) _ _ _ hr)

end Fold

/-- **The block's first-rung start** is keyed `some K_open`. -/
theorem ko_blockStartOC {L : ℕ} {G : QB L → Dig} {k : Option Dig} (kO : Dig) (hk : some kO ≠ k) (Gf : FirstGeo)
    (anchor ar hr : Dig) (target : Fp2) (z : Bool) (sum : Fp2) :
    KO G k (OQJ fun r : Fp2 × Fp2 × Tr => r.2.2.key = some kO) (blockStartOC kO Gf anchor ar hr target z sum) := by
  unfold blockStartOC
  refine ko_bind (ko_jcFirstT0OC kO hk _ _) fun t0 h0 => ko_bind (ko_jOpsOC hk h0 _) fun t1 h1 => ?_
  exact ko_obind (ko_jcDrawFieldOC hk h1 _) fun r hr => ko_ret _
    (oq_ite_triple (fun t => t.key = some kO) _ _ _ _ hr)

/-! ## 2. The commitments and the suffix -/

/-- The D109 leaf asks at its tag's leaf key. -/
theorem hloV2 {L : ℕ} : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) ((lrV2OC (L := L)).oc tag s b) :=
  fun tag s b => lrV2OC_keysQ tag s b

section Suffix

variable {L : ℕ} {G : QB L → Dig} {k : Option Dig} (tags : Role → MTag) (hR : ∀ k', RoleK tags k' → k' ≠ k)
include hR

theorem ko_commitSourceOC (g : Shp) (rows : ProverCommit.SourceRows) (salts : ℕ → Dig) :
    KO G k (fun _ => True) (commitSourceOC (lrV2OC (L := L)) tags g rows salts) := by
  refine ⟨fun m => ?_, trivial⟩
  unfold commitSourceOC commitRowsOC
  exact logBelow_bind (logBelow_commitRowsWithOC G tags _ (hR _ ⟨g.role, Or.inr (Or.inl rfl)⟩)
    (hR _ ⟨g.role, Or.inr (Or.inr rfl)⟩) _ _ _) (logBelow_ret _)

theorem ko_afterSwitchOC (before : Committed) (target : Shp) (st : RoundState) (coins : ProverCommit.SwitchCoins) :
    KO G k (OQJ fun _ : Committed => True) (afterSwitchOC (lrV2OC (L := L)) tags before target st coins) := by
  unfold afterSwitchOC
  split
  · exact ko_none _
  · exact ko_mono (fun _ _ _ _ => trivial) (ko_commitSourceOC tags hR _ _ _)

variable {kk : Option Dig} (hk : kk ≠ k)
include hk

theorem ko_proveLaterOC (nttLog : ℕ) (T : Trans) (data : Committed) (batch : Batch) (coins : ProverCommit.SwitchCoins)
    (hb : batch.tr.key = kk) : KO G k (OQJ fun r : LaterP × Committed × Batch => r.2.2.tr.key = kk)
      (proveLaterOC (lrV2OC (L := L)) tags nttLog T data batch coins) := by
  unfold proveLaterOC
  split_ifs
  · refine ko_obind (ko_proveMaskedFoldOC hk _ _ _ _ _ _ fun sum => ko_laterStartOC hk _ _ _ sum hb) fun r hr => ?_
    refine ko_obind (ko_afterSwitchOC tags hR _ _ _ _) fun next _ => ?_
    refine ko_bind (ko_jcAbOC hk hr _ _) fun bound hbd => ?_
    refine ko_obind (ko_jcChIdxOC hk hbd _ _) fun r2 _ => ?_
    refine ko_obind (P1 := fun _ => True) (ko_ret _ fun _ _ => trivial) fun columns _ => ?_
    refine ko_obind (ko_replayOC (lrV2OC (L := L)) hloV2 tags hR hk _ _ _ _ _ hb) fun b hb' => ?_
    exact ko_ret _ (oq_some hb')
  · exact ko_none _

theorem ko_proveBaseLineOC (s : Shp) (data : Committed) (batch : Batch) (coins : BaseCoins) (hb : batch.tr.key = kk) :
    KO G k (OQJ fun _ : BaseP × Tr => True) (proveBaseLineOC (lrV2OC (L := L)) tags s data batch coins) := by
  unfold proveBaseLineOC
  split_ifs
  · refine ko_obind (P1 := fun _ => True) (ko_mono (fun _ _ _ _ => trivial) (ko_commitSourceOC tags hR _ _ _))
      fun mask _ => ?_
    refine ko_bind (ko_jOpsOC hk hb _) fun t1 h1 => ?_
    refine ko_obind (ko_jcDrawFieldOC hk h1 _) fun r1 h2 => ?_
    refine ko_bind (ko_jOpsOC hk h2 _) fun t2 h3 => ?_
    refine ko_obind (ko_jcChIdxOC hk h3 _ _) fun r2 _ => ?_
    refine ko_obind (P1 := fun _ => True) (ko_ret _ fun _ _ => trivial) fun cols _ => ?_
    refine ko_obind (ko_verifyBaseOC (lrV2OC (L := L)) hloV2 tags hR hk _ _ _ _ hb) fun endTr _ => ?_
    exact ko_ret _ fun _ _ => trivial
  · exact ko_none _
  · exact ko_none _

/-- **The prover's suffix** from W2's batch keyed `kk ≠ k`. -/
theorem ko_proveSuffixOC (nttLog : ℕ) (Gm : LaterGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (hb : b2.tr.key = kk) :
    KO G k (OQJ fun _ : LaterTail × Tr => True) (proveSuffixOC (lrV2OC (L := L)) tags nttLog Gm w2 b2 coins) := by
  unfold proveSuffixOC
  exact ko_obind (ko_proveLaterOC tags hR hk _ _ _ _ _ hb) fun r2 h2 =>
    ko_obind (ko_proveLaterOC tags hR hk _ _ _ _ _ h2) fun r3 h3 =>
      ko_obind (ko_proveBaseLineOC tags hR hk _ _ _ _ h3) fun r4 _ => ko_ret _ fun _ _ => trivial

end Suffix

/-! ## 3. The encoding and the decoding -/

section Wire

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (hlo : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) (lo.oc tag s b))
  (tags : Role → MTag) {G : QB L → Dig} {k : Option Dig} (hR : ∀ k', RoleK tags k' → k' ≠ k)
include hlo

theorem packOCR_keysQ (tag : MTag) (D : Columns) (root : Dig) (native : List UInt8) :
    AllQ (KQ (L := L) (TagK tag)) (packOCR lo tag D root native) := by
  unfold packOCR
  split
  · trivial
  · exact allQ_bind (expandOCR_keysQ lo hlo _ _ _ _) fun _ => trivial

include hR

/-- **The first rung's encoding** asks only at the roles' tag keys. -/
theorem ko_firstEncodeOC (Gf : FirstGeo) (aRoot hRoot : Dig) (p : FirstRungP) :
    KO G k (OQJ fun _ : List UInt8 => True) (firstEncodeOC lo tags Gf aRoot hRoot p) := by
  unfold firstEncodeOC
  refine ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ?_
  refine ko_jcOBind (P1 := fun _ => True) (ko_bind (ko_allQ (RoleK tags) hR
    (allQ_mono (fun z hz => ⟨Gf.a.role, hz⟩) (packOCR_keysQ lo hlo _ _ _ _))) fun _ _ =>
      ko_ret _ fun _ _ => trivial) fun a _ => ?_
  refine ko_jcOBind (P1 := fun _ => True) (ko_bind (ko_allQ (RoleK tags) hR
    (allQ_mono (fun z hz => ⟨Gf.h.role, hz⟩) (packOCR_keysQ lo hlo _ _ _ _))) fun _ _ =>
      ko_ret _ fun _ _ => trivial) fun h _ => ?_
  exact ko_jcOGuard _ fun _ => ko_ret _ fun _ _ => trivial

/-- **The verifier's wire decode** asks only at the roles' tag keys. -/
theorem ko_decTowerOC (Gm : LaterGeo) (Gf : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
    KO G k (fun _ => True) (jcDecTowerOC Gm (firstDecodeOC lo tags Gf aRoot hRoot) bytes) :=
  ko_allQ (RoleK tags) hR (jcDecTowerOC_allQ Gm _ (fun x => firstDecodeOC_keysQ lo hlo tags Gf aRoot hRoot x) bytes)

end Wire

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a round state; premise: it is keyed `some 0`; conclusion: the zero-round fold from it keeps
the key and asks no squeeze under `none`; failure control: the key is not `none`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := RoundState
  premises s := s = ⟨[], Fp2.zero, ⟨zeroDig, 0, some zeroDig⟩, [], [], []⟩
  honestAccepts s := KO (L := 64) (fun _ => zeroDig) none
      (OQJ fun r : List (Fp2 × Fp2) × RoundState => r.2.tr.key = some zeroDig) (makeRoundsOC 0 [] Fp2.zero 0 s) ∧
    s.tr.key ≠ none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨[], Fp2.zero, ⟨zeroDig, 0, some zeroDig⟩, [], [], []⟩, rfl,
    ko_makeRoundsOC (kk := some zeroDig) (by simp) 0 [] Fp2.zero 0 _ rfl, by simp⟩

end ZK60.Lib.SegmentRun.JHonest.FreshKeyPJ
