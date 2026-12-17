/-
J8 completeness, the squeeze-freshness premise, part 13 (item 1 of the session-44 brief, block stage `hblk`, the tower
fork's key lemmas): **every query of the tower's first-opening transcripts and Merkle checks is asked under a key other
than the run key**.

The block tower (the prover's `QLTowerB.produceBlockTowerOC` and the verifier's `QLFirstW.towerVerifyOC`) asks, besides
the bind on the run transcript, under the fresh first-opening transcripts (key `some K_open`) and under the roles' tag
keys. Here, per oracle:

* **`KO k G Q x`**: `x`'s log is below every counter under `k` (it asks no squeeze under `k`) and `Q` holds of its
  value; `OQJ` (the post-condition of an optional value); composition `ko_bind`, `ko_obind`, `ko_jcOBind`,
  `ko_jcOGuard`, `ko_allQ` (a computation asking only at keys of a set that excludes `k`), `ko_of_repP` (a replay from a
  transcript keyed outside `k`);
* the primitives keep the transcript's key: `ko_jOpsOC`, `ko_jcAbOC`, `ko_jcSqOC`, `ko_jcChFp2OC`, `ko_jcDrawFieldOC`,
  `ko_jcAdvanceOC`, `ko_jcFoldRoundsOC`, `ko_jcChIdxOC`, `ko_jcDrawsOC`, `ko_jcNewOC`, `ko_jcFirstT0OC`,
  `ko_jcContextOC`;
* the Merkle checks at a leaf rule asking at its tag's keys (`hlo`, as `KeyTailS.firstDecodeOC_keysQ`) ask only at the
  roles' tag keys: `authOC_keysQ`, `oldColsOC_keysQ`, `laterColsOC_keysQ`, `baseColsOC_keysQ`;
* the verifier's rungs from a transcript keyed `kk ≠ k`: **`ko_firstBlockReplayOC`** (from its own fresh start, the
  batch keyed `some K_open`), **`ko_replayOC`**, `ko_verifyBaseOC`, **`ko_laterChainOC`**.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a fresh transcript under a key other than `k` asks no squeeze under `k`
and is keyed as asked; failure control: a fresh transcript under `k` itself asks a query under `k` (the key separation
is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshBlkSlotJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyTailS
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlock

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshKeyJ

open ZK60 ZK60.Exec ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono allQ_log KQ TagK RoleK jcFoldPathOC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP repP_ops repP_ab repP_sq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep (repP_adv repP_fold repP_chIdx repP_draws repP_chFp2 repP_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (repP_drawField)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs (jOpsOC_allQ_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldOC jcAdvanceOC jcFoldRoundsOC jcChIdxOC jcContextOC
  jcFoldPathOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind jcOGuard)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcLaterT0OC jcLaterT3OC jcDrawsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstT0OC jcChFp2OC jcBatTail)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind ebind)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC laterColsOC replayOC baseColsOC verifyBaseOC laterChainOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (oldColsOC firstBlockReplayOC)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The notion and its composition -/

section Gen

variable {L : ℕ} {α β : Type} (G : QB L → Dig) (k : Option Dig)

/-- **No squeeze under `k`, with a post-condition**: `x`'s log at `G` is below every counter under `k`, and `Q` holds of
its value at `G`. -/
def KO (Q : α → Prop) (x : OC (QB L) Dig α) : Prop := (∀ m, LogBelow k m G x) ∧ Q (x.run G)

/-- The post-condition of an optional value. -/
def OQJ (P : α → Prop) (o : Option α) : Prop := ∀ a, o = some a → P a

variable {G k}

theorem ko_ret {Q : α → Prop} (a : α) (h : Q a) : KO G k Q (OC.ret a : OC (QB L) Dig α) :=
  ⟨fun _ => logBelow_ret a, h⟩

theorem oq_none (P : α → Prop) : OQJ P none := fun _ h => by cases h

theorem ko_none (P : α → Prop) : KO G k (OQJ P) (OC.ret none : OC (QB L) Dig (Option α)) := ko_ret _ (oq_none P)

theorem ko_mono {Q Q' : α → Prop} {x : OC (QB L) Dig α} (hQ : ∀ a, Q a → Q' a) (h : KO G k Q x) : KO G k Q' x :=
  ⟨h.1, hQ _ h.2⟩

theorem ko_bind {Q1 : α → Prop} {Q2 : β → Prop} {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hx : KO G k Q1 x) (hf : ∀ a, Q1 a → KO G k Q2 (f a)) : KO G k Q2 (x.bind f) := by
  have h := hf _ hx.2
  refine ⟨fun m => logBelow_bind (hx.1 m) (h.1 m), ?_⟩
  rw [OC.run_bind]
  exact h.2

theorem ko_obind {P1 : α → Prop} {P2 : β → Prop} {x : OC (QB L) Dig (Option α)} {f : α → OC (QB L) Dig (Option β)}
    (hx : KO G k (OQJ P1) x) (hf : ∀ a, P1 a → KO G k (OQJ P2) (f a)) : KO G k (OQJ P2) (obind x f) := by
  unfold obind
  refine ko_bind hx fun o ho => ?_
  cases o with
  | none => exact ko_none P2
  | some a => exact hf a (ho a rfl)

theorem ko_jcOBind {P1 : α → Prop} {P2 : β → Prop} {x : OC (QB L) Dig (Option α)}
    {f : α → OC (QB L) Dig (Option β)} (hx : KO G k (OQJ P1) x) (hf : ∀ a, P1 a → KO G k (OQJ P2) (f a)) :
    KO G k (OQJ P2) (jcOBind x f) := by
  unfold jcOBind
  refine ko_bind hx fun o ho => ?_
  cases o with
  | none => exact ko_none P2
  | some a => exact hf a (ho a rfl)

theorem ko_jcOGuard {P : α → Prop} (p : Prop) [Decidable p] {x : OC (QB L) Dig (Option α)}
    (h : p → KO G k (OQJ P) x) : KO G k (OQJ P) (jcOGuard p x) := by
  unfold jcOGuard
  split_ifs with hp
  · exact h hp
  · exact ko_none P

/-- **A computation asking only at keys of a set excluding `k`.** -/
theorem ko_allQ (Kp : Option Dig → Prop) (hK : ∀ k', Kp k' → k' ≠ k) {x : OC (QB L) Dig α}
    (hx : AllQ (KQ (L := L) Kp) x) : KO G k (fun _ => True) x := by
  refine ⟨fun m q hq => ?_, trivial⟩
  unfold OC.queries at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact sqBelow_key_ne (hK _ (allQ_log G hx e he))

/-- **A replay from a transcript keyed outside `k`** asks no squeeze under `k`; on acceptance its output is keyed as
its start. -/
theorem ko_of_repP {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (h : RepP G x t ops ok out) (ht : t.key ≠ k) : KO G k (fun a => ok a → (out a).key = t.key) x := by
  refine ⟨fun m q hq => ?_, fun hok => repP_key G h hok⟩
  unfold OC.queries at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  obtain ⟨n, hn⟩ := h.pfx
  rw [hn] at he
  have hkey : e.1.1 = t.key := allQ_log G (jOpsOC_allQ_key t (ops.take n)) e he
  exact sqBelow_key_ne (by rw [hkey]; exact ht)

end Gen

/-! ## 2. The primitives keep the transcript's key -/

section Prim

variable {L : ℕ} {G : QB L → Dig} {k kk : Option Dig} (hk : kk ≠ k)
include hk

theorem ko_jOpsOC {t : Tr} (ht : t.key = kk) (ops : List Op) :
    KO G k (fun t' : Tr => t'.key = kk) (jOpsOC t ops) :=
  ko_mono (fun a h => (h trivial).trans ht) (ko_of_repP (repP_ops G t ops) (by rw [ht]; exact hk))

theorem ko_jcAbOC {t : Tr} (ht : t.key = kk) (l x : List UInt8) :
    KO G k (fun t' : Tr => t'.key = kk) (jcAbOC t l x) :=
  ko_mono (fun a h => (h trivial).trans ht) (ko_of_repP (repP_ab G t l x) (by rw [ht]; exact hk))

theorem ko_jcSqOC {t : Tr} (ht : t.key = kk) : KO G k (fun r : Dig × Tr => r.2.key = kk) (jcSqOC t) :=
  ko_mono (fun a h => (h trivial).trans ht) (ko_of_repP (repP_sq G t) (by rw [ht]; exact hk))

theorem ko_jcChFp2OC {t : Tr} (ht : t.key = kk) : KO G k (fun r : Fp2 × Tr => r.2.key = kk) (jcChFp2OC t) :=
  ko_mono (fun a h => (h trivial).trans ht) (ko_of_repP (repP_chFp2 G t) (by rw [ht]; exact hk))

theorem ko_jcDrawFieldOC {t : Tr} (ht : t.key = kk) (z : Bool) :
    KO G k (OQJ fun r : Fp2 × Tr => r.2.key = kk) (jcDrawFieldOC t z) :=
  ko_mono (fun o h a ha => by subst ha; exact (h rfl).trans ht)
    (ko_of_repP (repP_drawField G t z) (by rw [ht]; exact hk))

theorem ko_jcAdvanceOC {t : Tr} (ht : t.key = kk) (m : Fp2 × Fp2) (target : Fp2) :
    KO G k (OQJ fun r : Fp2 × Fp2 × Tr => r.2.2.key = kk) (jcAdvanceOC m target t) :=
  ko_mono (fun o h a ha => by subst ha; exact (h rfl).trans ht)
    (ko_of_repP (repP_adv G m target t) (by rw [ht]; exact hk))

theorem ko_jcFoldRoundsOC {t : Tr} (ht : t.key = kk) (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2)
    (c : List Fp2) : KO G k (OQJ fun r : List Fp2 × Fp2 × Tr × List Fp2 => r.2.2.1.key = kk)
      (jcFoldRoundsOC ms pt tgt t c) :=
  ko_mono (fun o h a ha => by subst ha; exact (h rfl).trans ht)
    (ko_of_repP (repP_fold G t ms pt tgt t c) (by rw [ht]; exact hk))

theorem ko_jcChIdxOC {t : Tr} (ht : t.key = kk) (n bound : ℕ) :
    KO G k (OQJ fun r : List ℕ × Tr => r.2.key = kk) (jcChIdxOC t n bound) :=
  ko_mono (fun o h a ha => by subst ha; exact (h rfl).trans ht)
    (ko_of_repP (repP_chIdx G t n bound) (by rw [ht]; exact hk))

theorem ko_jcDrawsOC {t : Tr} (ht : t.key = kk) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (z : Bool) : KO G k (OQJ fun r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr => r.2.2.2.key = kk)
      (jcDrawsOC t label target gens z) :=
  ko_mono (fun o h a ha => by subst ha; exact (h rfl).trans ht)
    (ko_of_repP (repP_draws G t label target gens z) (by rw [ht]; exact hk))

theorem ko_jcNewOC (domain : List UInt8) : KO G k (fun t : Tr => t.key = kk) (jcNewOC domain kk) := by
  unfold jcNewOC
  split
  · refine ⟨fun m q hq => ?_, rfl⟩
    rw [OC.queries_ask, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact sqBelow_key_ne hk
    · exact logBelow_ret _ q hq
  · exact ko_ret _ rfl

end Prim

section Open

variable {L : ℕ} {G : QB L → Dig} {k : Option Dig} (kO : Dig) (hk : some kO ≠ k)
include hk

theorem ko_jcFirstT0OC (Gf : FirstGeo) (parent : Dig) :
    KO G k (fun t : Tr => t.key = some kO) (jcFirstT0OC kO Gf parent) := by
  unfold jcFirstT0OC
  exact ko_bind (ko_jcNewOC hk _) fun t ht => ko_jOpsOC hk ht _

theorem ko_jcContextOC (Gm : LaterGeo) (parent : Dig) :
    KO G k (fun _ : Dig => True) (jcContextOC kO Gm parent) := by
  unfold jcContextOC
  exact ko_bind (ko_jcNewOC hk _) fun t0 h0 => ko_bind (ko_jcAbOC hk h0 _ _) fun t1 h1 =>
    ko_bind (ko_jcAbOC hk h1 _ _) fun t2 h2 => ko_bind (ko_jcAbOC hk h2 _ _) fun _ _ => ko_ret _ trivial

end Open

/-! ## 3. The Merkle checks ask only at the roles' tag keys -/

section Cols

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (hlo : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) (lo.oc tag s b))
  (tags : Role → MTag)
include hlo

theorem authOC_keysQ (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    AllQ (KQ (L := L) (RoleK tags)) (authOC lo tags s root pos c) := by
  unfold authOC colLeafOC
  split_ifs
  · exact allQ_bind (allQ_mono (fun z hz => ⟨s.role, hz⟩) (hlo _ _ _)) fun lf =>
      allQ_bind (jcFoldPathOC_keysQ _ _ ⟨s.role, Or.inr (Or.inr rfl)⟩ _ _ _) fun _ => trivial
  · trivial
  · trivial

theorem oldColsOC_keysQ (Gf : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × OldCol), AllQ (KQ (L := L) (RoleK tags)) (oldColsOC lo tags Gf aRoot hRoot point xs)
  | [] => trivial
  | x :: xs => by
    rw [oldColsOC]
    refine allQ_bind (authOC_keysQ lo hlo tags _ _ _ _) fun okA => allQ_bind (authOC_keysQ lo hlo tags _ _ _ _)
      fun okH => ?_
    split
    · trivial
    · exact allQ_bind (oldColsOC_keysQ Gf aRoot hRoot point xs) fun _ => trivial

theorem laterColsOC_keysQ (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × Opened), AllQ (KQ (L := L) (RoleK tags)) (laterColsOC lo tags T root point xs)
  | [] => trivial
  | x :: xs => by
    rw [laterColsOC]
    refine allQ_bind (authOC_keysQ lo hlo tags _ _ _ _) fun ok => ?_
    split
    · trivial
    · exact allQ_bind (laterColsOC_keysQ T root point xs) fun _ => trivial

theorem baseColsOC_keysQ (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig) (msg pads : List Fp2) :
    ∀ xs : List (ℕ × BaseCol), AllQ (KQ (L := L) (RoleK tags)) (baseColsOC lo tags s root lam maskRoot msg pads xs)
  | [] => trivial
  | x :: xs => by
    rw [baseColsOC]
    refine allQ_bind (authOC_keysQ lo hlo tags _ _ _ _) fun ok1 => allQ_bind (authOC_keysQ lo hlo tags _ _ _ _)
      fun ok2 => ?_
    split
    · trivial
    · exact allQ_bind (baseColsOC_keysQ s root lam maskRoot msg pads xs) fun _ => trivial

end Cols

/-! ## 4. The verifier's rungs under the first-opening key -/

section Rungs

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) (hlo : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) (lo.oc tag s b))
  (tags : Role → MTag) {G : QB L → Dig} {k : Option Dig} (hR : ∀ k', RoleK tags k' → k' ≠ k)
include hlo hR

/-- **The first rung's replay**, from its own fresh start under `some K_open`, returns a batch keyed `some K_open`. -/
theorem ko_firstBlockReplayOC (Gf : FirstGeo) (kO : Dig) (hk : some kO ≠ k) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    KO G k (OQJ fun b : Batch => b.tr.key = some kO)
      (firstBlockReplayOC lo tags Gf kO nttLog allowZero src parent ws aRoot hRoot p) := by
  unfold firstBlockReplayOC
  refine ko_jcOGuard _ fun _ => ?_
  split
  · exact ko_none _
  refine ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ?_
  refine ko_bind (ko_jcFirstT0OC kO hk Gf parent) fun t0 h0 => ?_
  refine ko_bind (ko_jOpsOC hk h0 _) fun t1 h1 => ?_
  refine ko_bind (ko_jcChFp2OC hk h1) fun e he => ?_
  refine ko_jcOGuard _ fun _ => ?_
  refine ko_jcOBind (ko_jcFoldRoundsOC hk he _ _ _ _) fun r2 h2 => ?_
  refine ko_bind (ko_jcAbOC hk h2 _ _) fun t3 h3 => ?_
  refine ko_jcOBind (ko_jcChIdxOC hk h3 _ _) fun r3 h4 => ?_
  refine ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ?_
  refine ko_jcOBind (P1 := fun _ => True) (ko_mono (fun _ _ _ _ => trivial)
    (ko_allQ (RoleK tags) hR (oldColsOC_keysQ lo hlo tags _ _ _ _ _))) fun gens _ => ?_
  refine ko_jcOGuard _ fun _ => ?_
  refine ko_bind (ko_jOpsOC hk h4 _) fun t4 h5 => ?_
  refine ko_jcOBind (ko_jcDrawsOC hk h5 _ _ _ _) fun r5 h6 => ko_ret _ fun b hb => ?_
  unfold jcBatTail at hb
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact h6

/-- **A later rung's replay** from a batch keyed `kk ≠ k` returns a batch keyed `kk`. -/
theorem ko_replayOC {kk : Option Dig} (hk : kk ≠ k) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP)
    (hb : b.tr.key = kk) : KO G k (OQJ fun b' : Batch => b'.tr.key = kk) (replayOC lo tags nttLog T root b p) := by
  unfold replayOC
  refine ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ?_
  refine ko_bind (ko_jOpsOC hk hb _) fun t0 h0 => ?_
  refine ko_jcOBind (ko_jcDrawFieldOC hk h0 _) fun r1 h1 => ?_
  refine ko_jcOGuard _ fun _ => ?_
  refine ko_jcOBind (ko_jcFoldRoundsOC hk h1 _ _ _ _) fun r2 h2 => ?_
  refine ko_bind (ko_jcAbOC hk h2 _ _) fun t3 h3 => ?_
  refine ko_jcOBind (ko_jcChIdxOC hk h3 _ _) fun r3 h4 => ?_
  refine ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ?_
  refine ko_jcOBind (P1 := fun _ => True) (ko_mono (fun _ _ _ _ => trivial)
    (ko_allQ (RoleK tags) hR (laterColsOC_keysQ lo hlo tags _ _ _ _))) fun gens _ => ?_
  refine ko_jcOGuard _ fun _ => ?_
  refine ko_bind (ko_jOpsOC hk h4 _) fun t4 h5 => ?_
  refine ko_jcOBind (ko_jcDrawsOC hk h5 _ _ _ _) fun r5 h6 => ko_ret _ fun b' hb' => ?_
  obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hb'
  exact h6

/-- **The base line's check** from a batch keyed `kk ≠ k`. -/
theorem ko_verifyBaseOC {kk : Option Dig} (hk : kk ≠ k) (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (hb : b.tr.key = kk) : KO G k (OQJ fun t : Tr => t.key = kk) (verifyBaseOC lo tags s root b p) := by
  unfold verifyBaseOC
  refine ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ?_
  refine ko_bind (ko_jOpsOC hk hb _) fun t1 h1 => ?_
  refine ko_jcOBind (ko_jcDrawFieldOC hk h1 _) fun r1 h2 => ?_
  refine ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ?_
  refine ko_bind (ko_jOpsOC hk h2 _) fun t2 h3 => ?_
  refine ko_jcOBind (ko_jcChIdxOC hk h3 _ _) fun r3 h4 => ?_
  refine ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ko_jcOGuard _ fun _ => ?_
  refine ko_jcOBind (P1 := fun _ => True) (ko_mono (fun _ _ _ _ => trivial)
    (ko_allQ (RoleK tags) hR (baseColsOC_keysQ lo hlo tags _ _ _ _ _ _ _))) fun _ _ => ?_
  exact ko_ret _ fun t ht => by cases ht; exact h4

/-- **The later chain** from W2's batch keyed `kk ≠ k`. -/
theorem ko_laterChainOC {kk : Option Dig} (hk : kk ≠ k) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (p : LaterTail) (hb : b2.tr.key = kk) :
    KO G k (OQJ fun t : Tr => t.key = kk) (laterChainOC lo tags nttLog Gm w2Root b2 p) := by
  unfold laterChainOC
  exact ko_jcOBind (ko_replayOC lo hlo tags hR hk _ _ _ _ _ hb) fun b3 h3 =>
    ko_jcOBind (ko_replayOC lo hlo tags hR hk _ _ _ _ _ h3) fun b4 h4 => ko_verifyBaseOC lo hlo tags hR hk _ _ _ _ h4

end Rungs

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a key; premise: it is not the run key `none`; conclusion: a fresh transcript under it asks no
squeeze under `none` and is keyed as asked; failure control: a fresh transcript under `none` itself asks a query under
`none` (the key separation is load-bearing). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Option Dig
  premises kk := kk = some zeroDig
  honestAccepts kk := KO (L := 64) (fun _ => zeroDig) none (fun t : Tr => t.key = kk) (jcNewOC [] kk) ∧
    ∃ q ∈ OC.queries (fun _ => zeroDig) (jcNewOC (L := 64) [] none), q.1 = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨some zeroDig, rfl, ko_jcNewOC (by simp) [], ?_⟩
  unfold jcNewOC
  split
  · exact ⟨_, by rw [OC.queries_ask]; exact List.mem_cons_self .., rfl⟩
  · rename_i h
    exact absurd (by decide) h

end ZK60.Lib.SegmentRun.JHonest.FreshKeyJ
