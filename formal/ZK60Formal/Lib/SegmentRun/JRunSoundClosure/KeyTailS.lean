/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C (the coordinator's ruling on the reduction lane's
FINDING 28, correction 28a): **the terminal part's tower tail keeps its transcripts at `some K_open`, so at S none of
its queries is a link of the run's chain.**

The terminal part of every block of S's recording pass (`TwTerm.jcTermTowerOCHT` at `auLeaf lrV2OC.oc` and
`SBAuS.firstOCTA lrV2OC`) asks, after the bind on the run transcript, the plan digest (`jcContextOC`, a fresh transcript
under `some K_open`), the first rung's recording replay (`jcFirstReplayOCT`, a fresh transcript under `some K_open`, its
Merkle checks under the roles' tag keys) and the later chain (`jcLaterChainOCT`, continuing the batch transcript the
first rung hands over). The multi-block account (`PosCh`) needs every such query keyed outside the run key. Here, per
oracle (the account is per oracle):

* the twin triples **`HT`** (every query at a key in `Kp`, a post-condition of the twin's value), `ht_wRet`,
  `ht_wLift`, `ht_wBind`, `ht_wOBind`, `ht_wOGuard`, `ht_mono`, **`ht_rep`** (a twin whose projection is an
  `SrcSkip.RepP` replay from a transcript keyed in `Kp`: its queries at that key, its output transcript keyed alike),
  `ht_new` (a fresh transcript);
* the column loops at an authenticator asking only at the roles' tag keys: `oldColsA_keysQ`, `laterColsA_keysQ`,
  `baseColsA_keysQ`; `auLeaf_keysQ` (the authenticator of a leaf computation asking at its tag's keys);
* **the batch-key invariant** (`TwK kO tags`: `some kO` or a role's tag key): `ht_replayT`, `ht_verifyBaseT`,
  **`ht_laterChainT`** (from a batch whose transcript is keyed `some kO`, every query `TwK` and the output transcript
  keyed `some kO`), `ht_firstT0`, **`ht_firstReplayT`** (from its own fresh start), **`ht_tailT`** (the first rung's
  recording replay, then the later chain), `ht_contextT` (the plan digest), `firstDecodeOC_keysQ`, `decTowerS_keysQ`;
* at S (`firstOCTA lrV2OC (cfg.pubAt s)`, `auLeaf lrV2OC.oc`, the tags `(cfg.pubAt sJ).tags`, `K_open =
  (cfg.pubAt sJ).blockKey`): `pubAt_tags`, `pubAt_blockKey` (statement-free), **`twK_ne_key`** (from the pinned v2
  keys: `TwK` keys are not the run key), **`tailS_keys`**, **`tailS_ldec_none`** (no query of S's terminal tower tail is
  a link of the run's chain), `contextS_ldec_none`, `decTowerS_ldec_none`.

Named premises: none beyond the configuration. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the pinned v2 keys and the zero oracle, the first rung's start twin
asks a nonempty log, every entry `TwK` (`ht_firstT0`), and the run key itself is not `TwK` (failure control
`runKey_not_twK`: the invariant is load-bearing, a run-key query would break it).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TailRep
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBAuS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyFrS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHBr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS

open ZK60 ZK60.Sound ZK60.Exec ZK60.B6b.TowerExec ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP repP_ops repP_ab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep (repP_chFp2 repP_fold repP_chIdx repP_draws repP_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (repP_drawField jcDecTowerOC_allQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs (jOpsOC_allQ_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono allQ_log KQ TagK RoleK
  jcFoldPathOC_keysQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)

/-! ## 1. Per-oracle twin triples -/

section HT

variable {L : ℕ} {α β : Type} (H : QB L → Dig) (Kp : Option Dig → Prop)

/-- **Every entry of a log is asked at a key satisfying `Kp`.** -/
def KL (LV : List (QB L × Dig)) : Prop := ∀ e ∈ LV, Kp e.1.1

/-- **A per-oracle twin triple**: at `H`, every query of the twin `x` is asked at a key in `Kp`, and `Q` holds of its
value. -/
def HT (x : OC (QB L) Dig (α × List Op)) (Q : α → Prop) : Prop := KL Kp (x.runLog H).2 ∧ Q (x.run H).1

/-- The post-condition of an optional value: `Q` of the value when there is one. -/
def OQ (Q : α → Prop) (o : Option α) : Prop := ∀ a, o = some a → Q a

theorem kl_append {a b : List (QB L × Dig)} (ha : KL Kp a) (hb : KL Kp b) : KL Kp (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

theorem kl_allQ {x : OC (QB L) Dig α} (hx : AllQ (KQ (L := L) Kp) x) : KL Kp (x.runLog H).2 :=
  fun e he => allQ_log H hx e he

theorem wBind_log (x : OC (QB L) Dig (α × List Op)) (f : α → OC (QB L) Dig (β × List Op)) :
    ((wBind x f).runLog H).2 = (x.runLog H).2 ++ ((f (x.run H).1).runLog H).2 := by
  unfold wBind
  rw [OC.runLog_bind]
  exact congrArg _ (runLog_bindRet H (f (x.run H).1) (fun q => (q.1, (x.run H).2 ++ q.2)))

theorem wBind_run (x : OC (QB L) Dig (α × List Op)) (f : α → OC (QB L) Dig (β × List Op)) :
    ((wBind x f).run H).1 = ((f (x.run H).1).run H).1 := by
  unfold wBind
  rw [OC.run_bind, OC.run_bind]
  rfl

theorem ht_wRet {Q : α → Prop} (a : α) (h : Q a) : HT H Kp (wRet a) Q :=
  ⟨fun e he => by simp [wRet, OC.runLog] at he, h⟩

theorem ht_wLift {A : OC (QB L) Dig α} {Q : α → Prop} (hA : KL Kp (A.runLog H).2) (hQ : Q (A.run H)) :
    HT H Kp (wLift A) Q := by
  refine ⟨?_, ?_⟩
  · rw [log_of_prj H _ A (prj_wLift A)]
    exact hA
  · rw [run_of_prj H _ A (prj_wLift A)]
    exact hQ

theorem ht_mono {x : OC (QB L) Dig (α × List Op)} {Q Q' : α → Prop} (hQ : ∀ a, Q a → Q' a) (h : HT H Kp x Q) :
    HT H Kp x Q' :=
  ⟨h.1, hQ _ h.2⟩

theorem ht_wBind {x : OC (QB L) Dig (α × List Op)} {f : α → OC (QB L) Dig (β × List Op)} {Q1 : α → Prop}
    {Q2 : β → Prop} (hx : HT H Kp x Q1) (hf : ∀ a, Q1 a → HT H Kp (f a) Q2) : HT H Kp (wBind x f) Q2 := by
  obtain ⟨k1, q1⟩ := hx
  obtain ⟨k2, q2⟩ := hf _ q1
  refine ⟨?_, ?_⟩
  · rw [wBind_log]
    exact kl_append Kp k1 k2
  · rw [wBind_run]
    exact q2

theorem ht_wOBind {x : OC (QB L) Dig (Option α × List Op)} {k : α → OC (QB L) Dig (Option β × List Op)}
    {Q1 : α → Prop} {Q2 : β → Prop} (hx : HT H Kp x (OQ Q1)) (hk : ∀ a, Q1 a → HT H Kp (k a) (OQ Q2)) :
    HT H Kp (wOBind x k) (OQ Q2) := by
  unfold wOBind
  refine ht_wBind H Kp hx fun o ho => ?_
  rcases o with _ | a
  · exact ht_wRet H Kp _ (fun _ h => by cases h)
  · exact hk a (ho a rfl)

theorem ht_wOGuard (p : Prop) [Decidable p] {k : OC (QB L) Dig (Option β × List Op)} {Q : β → Prop}
    (hk : p → HT H Kp k (OQ Q)) : HT H Kp (wOGuard p k) (OQ Q) := by
  unfold wOGuard
  split_ifs with hp
  · exact hk hp
  · exact ht_wRet H Kp _ (fun _ h => by cases h)

/-- **A twin whose projection is a transcript replay** from a transcript keyed in `Kp`: every query at that key; when
the replay's `ok` holds, its output transcript has that key. -/
theorem ht_rep {T : OC (QB L) Dig (α × List Op)} {A : OC (QB L) Dig α} (hp : prj T = A) {t : Tr} {ops : List Op}
    {ok : α → Prop} {out : α → Tr} (hr : RepP H A t ops ok out) (hK : Kp t.key) :
    HT H Kp T (fun v => ok v → (out v).key = t.key) := by
  refine ⟨fun e he => ?_, fun h => ?_⟩
  · rw [log_of_prj H T A hp] at he
    obtain ⟨n, hn⟩ := hr.pfx
    rw [hn] at he
    have h1 : e.1.1 = t.key := allQ_log H (jOpsOC_allQ_key t (ops.take n)) e he
    rw [h1]
    exact hK
  · rw [run_of_prj H T A hp] at h ⊢
    exact repP_key H hr h

/-- An optional replay output, keyed. -/
theorem oq_map {γ : Type} {o : Option γ} {f : γ → Tr} {d : Tr} {k k' : Option Dig} (hk : k = k')
    (h : o.isSome = true → ((o.map f).getD d).key = k) : OQ (fun r => (f r).key = k') o := by
  rintro a rfl
  exact (h rfl).trans hk

/-- An optional batch built from a keyed transcript. -/
theorem oq_omap {γ : Type} (o : Option γ) (f : γ → Batch) (k : Option Dig) (hf : ∀ g, (f g).tr.key = k) :
    OQ (fun b : Batch => b.tr.key = k) (o.map f) := by
  intro b hb
  cases o with
  | none => cases hb
  | some g =>
    have hb' : f g = b := Option.some.inj hb
    rw [← hb']
    exact hf g

/-- **A fresh transcript under the key `k`**: its start query at `k`, the transcript keyed `k`. -/
theorem jcNewOC_kl (domain : List UInt8) (k : Option Dig) (hK : Kp k) :
    KL Kp ((jcNewOC (L := L) domain k).runLog H).2 ∧ ((jcNewOC (L := L) domain k).run H).key = k := by
  unfold jcNewOC
  by_cases h : (startMsg domain).length ≤ L
  · rw [dite_cond_eq_true (eq_true h)]
    refine ⟨fun e he => ?_, rfl⟩
    have hl : ((OC.ask (k, ⟨startMsg domain, h⟩) fun d => OC.ret (⟨d, 0, k⟩ : Tr) : OC (QB L) Dig Tr).runLog H).2
        = [((k, ⟨startMsg domain, h⟩), H (k, ⟨startMsg domain, h⟩))] := rfl
    rw [hl, List.mem_singleton] at he
    subst he
    exact hK
  · rw [dite_cond_eq_false (eq_false h)]
    exact ⟨fun e he => by simp [OC.runLog] at he, rfl⟩

theorem ht_new (domain : List UInt8) (k : Option Dig) (hK : Kp k) :
    HT H Kp (wLift (jcNewOC (L := L) domain k)) (fun t => t.key = k) :=
  ht_wLift H Kp (jcNewOC_kl H Kp domain k hK).1 (jcNewOC_kl H Kp domain k hK).2

end HT

/-! ## 2. The column loops at an authenticator -/

section Cols

variable {L : ℕ} (au : AuOC L) (tags : Role → MTag)
  (hau : ∀ s root pos c, AllQ (KQ (L := L) (RoleK tags)) (au tags s root pos c))
include hau

theorem oldColsA_keysQ (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × OldCol), AllQ (KQ (L := L) (RoleK tags)) (jcOldColsOCA au tags G aRoot hRoot point xs)
  | [] => trivial
  | x :: xs => by
    rw [jcOldColsOCA]
    refine allQ_bind (hau _ _ _ _) fun okA => allQ_bind (hau _ _ _ _) fun okH => ?_
    rcases jcOldStep G point x okA okH with _ | y
    · trivial
    · exact allQ_bind (oldColsA_keysQ G aRoot hRoot point xs) fun _ => trivial

theorem laterColsA_keysQ (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × Opened), AllQ (KQ (L := L) (RoleK tags)) (jcLaterColsOCA au tags T root point xs)
  | [] => trivial
  | x :: xs => by
    rw [jcLaterColsOCA]
    refine allQ_bind (hau _ _ _ _) fun ok => ?_
    rcases jcColStep T point x ok with _ | y
    · trivial
    · exact allQ_bind (laterColsA_keysQ T root point xs) fun _ => trivial

theorem baseColsA_keysQ (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig) (msg pads : List Fp2) :
    ∀ xs : List (ℕ × BaseCol), AllQ (KQ (L := L) (RoleK tags))
      (jcBaseColsOCA au tags s root lam maskRoot msg pads xs)
  | [] => trivial
  | x :: xs => by
    rw [jcBaseColsOCA]
    refine allQ_bind (hau _ _ _ _) fun ok1 => allQ_bind (hau _ _ _ _) fun ok2 => ?_
    rcases jcBaseStep s lam msg pads x ok1 ok2 with _ | y
    · trivial
    · exact allQ_bind (baseColsA_keysQ s root lam maskRoot msg pads xs) fun _ => trivial

end Cols

/-- **The authenticator of a leaf computation asking at its tag's keys asks only at the roles' tag keys.** -/
theorem auLeaf_keysQ {L : ℕ} (lf : MTag → Dig → List UInt8 → OC (QB L) Dig Dig)
    (hlf : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) (lf tag s b)) (tags : Role → MTag) :
    ∀ s root pos c, AllQ (KQ (L := L) (RoleK tags)) (auLeaf lf tags s root pos c) := by
  intro s root pos c
  unfold auLeaf
  split_ifs
  · exact allQ_bind (allQ_mono (fun z hz => ⟨s.role, hz⟩) (hlf (tags s.role) c.salt (colBytes c.words))) fun _ =>
      allQ_bind (jcFoldPathOC_keysQ _ _ ⟨s.role, Or.inr (Or.inr rfl)⟩ _ _ _) fun _ => trivial
  · trivial
  · trivial

/-! ## 3. The batch-key invariant through the rungs -/

/-- **A key of the tower tail**: the first-opening key `some kO` or a role's tag key. -/
def TwK (kO : Dig) (tags : Role → MTag) (k : Option Dig) : Prop := k = some kO ∨ RoleK tags k

/-- A computation asking only at the roles' tag keys asks only tower-tail keys. -/
theorem kl_cols {L : ℕ} {α : Type} (H : QB L → Dig) (tags : Role → MTag) (kO : Dig) {A : OC (QB L) Dig α}
    (hA : AllQ (KQ (L := L) (RoleK tags)) A) : KL (TwK kO tags) (A.runLog H).2 :=
  fun e he => Or.inr (allQ_log H hA e he)

section Rungs

variable {L : ℕ} (H : QB L → Dig) (au : AuOC L) (tags : Role → MTag)
  (hau : ∀ s root pos c, AllQ (KQ (L := L) (RoleK tags)) (au tags s root pos c)) (kO : Dig)
include hau

/-- **A later rung keeps the batch key.** -/
theorem ht_replayT (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (hb : b.tr.key = some kO) :
    HT H (TwK kO tags) (jcReplayOCT au tags nttLog T root b p) (OQ fun b' : Batch => b'.tr.key = some kO) := by
  unfold jcReplayOCT
  refine ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ?_
  refine ht_wBind H _ (ht_rep H _ (prj_wOps _ _) (repP_ops H _ _) (Or.inl hb)) fun t0 h0 => ?_
  have k0 : t0.key = some kO := (h0 trivial).trans hb
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k0 h)
    (ht_rep H _ (prj_jcDrawFieldOCT t0 b.allowZero) (repP_drawField H t0 b.allowZero) (Or.inl k0)))
    fun r1 k1 => ?_
  refine ht_wOGuard H _ _ fun _ => ?_
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k1 h)
    (ht_rep H _ (prj_jcFoldRoundsOCT _ _ _ _ _) (repP_fold H r1.2 _ _ _ r1.2 _) (Or.inl k1))) fun r2 k2 => ?_
  refine ht_wBind H _ (ht_rep H _ (prj_jcAbOCT _ _ _) (repP_ab H _ _ _) (Or.inl k2)) fun t3 h3 => ?_
  have k3 : t3.key = some kO := (h3 trivial).trans k2
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k3 h)
    (ht_rep H _ (prj_jcChIdxOCT _ _ _) (repP_chIdx H t3 _ _) (Or.inl k3))) fun r3 k4 => ?_
  refine ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ?_
  refine ht_wOBind H _ (Q1 := fun _ => True) (ht_wLift H _ (kl_cols H tags kO (laterColsA_keysQ au tags hau _ _ _ _))
    (fun _ _ => trivial)) fun gens _ => ?_
  refine ht_wOGuard H _ _ fun _ => ?_
  refine ht_wBind H _ (ht_rep H _ (prj_wOps _ _) (repP_ops H _ _) (Or.inl k4)) fun t4 h4 => ?_
  have k5 : t4.key = some kO := (h4 trivial).trans k4
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k5 h)
    (ht_rep H _ (prj_jcDrawsOCT _ _ _ _ _) (repP_draws H t4 _ _ _ _) (Or.inl k5))) fun r5 k6 => ?_
  exact ht_wRet H _ _ (oq_omap _ _ _ fun _ => k6)

/-- **BASE keeps the batch key.** -/
theorem ht_verifyBaseT (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (hb : b.tr.key = some kO) :
    HT H (TwK kO tags) (jcVerifyBaseOCT au tags s root b p) (OQ fun t : Tr => t.key = some kO) := by
  unfold jcVerifyBaseOCT
  refine ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ?_
  refine ht_wBind H _ (ht_rep H _ (prj_wOps _ _) (repP_ops H _ _) (Or.inl hb)) fun t1 h1 => ?_
  have k1 : t1.key = some kO := (h1 trivial).trans hb
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k1 h)
    (ht_rep H _ (prj_jcDrawFieldOCT t1 b.allowZero) (repP_drawField H t1 b.allowZero) (Or.inl k1)))
    fun r1 k2 => ?_
  refine ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ?_
  refine ht_wBind H _ (ht_rep H _ (prj_wOps _ _) (repP_ops H _ _) (Or.inl k2)) fun t2 h2 => ?_
  have k3 : t2.key = some kO := (h2 trivial).trans k2
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k3 h)
    (ht_rep H _ (prj_jcChIdxOCT _ _ _) (repP_chIdx H t2 _ _) (Or.inl k3))) fun r3 k4 => ?_
  refine ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ?_
  refine ht_wOBind H _ (Q1 := fun _ => True) (ht_wLift H _ (kl_cols H tags kO (baseColsA_keysQ au tags hau _ _ _ _ _ _ _))
    (fun _ _ => trivial)) fun _ _ => ?_
  exact ht_wRet H _ _ (fun t ht => by cases ht; exact k4)

/-- **THE LATER CHAIN KEEPS THE BATCH KEY**: from W2's batch keyed `some kO`, every query `TwK` and its output
transcript keyed `some kO`. -/
theorem ht_laterChainT (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail)
    (hb : b2.tr.key = some kO) :
    HT H (TwK kO tags) (jcLaterChainOCT au tags nttLog Gm w2Root b2 p) (OQ fun t : Tr => t.key = some kO) := by
  unfold jcLaterChainOCT
  refine ht_wOBind H _ (ht_replayT H au tags hau kO nttLog _ _ b2 _ hb) fun b3 k3 => ?_
  refine ht_wOBind H _ (ht_replayT H au tags hau kO nttLog _ _ b3 _ k3) fun b4 k4 => ?_
  exact ht_verifyBaseT H au tags hau kO _ _ b4 _ k4

/-- The first rung's start: a fresh transcript under `some kO`, then its five absorbs. -/
theorem ht_firstT0 (G : FirstGeo) (parent : Dig) :
    HT H (TwK kO tags) (jcFirstT0OCT kO G parent) (fun t : Tr => t.key = some kO) := by
  unfold jcFirstT0OCT
  exact ht_wBind H _ (ht_new H _ _ (some kO) (Or.inl rfl)) fun t ht =>
    ht_mono H _ (fun t' h => (h trivial).trans ht) (ht_rep H _ (prj_wOps t _) (repP_ops H t _) (Or.inl ht))

/-- **THE FIRST RUNG'S RECORDING REPLAY STARTS AND KEEPS `some kO`**: every query `TwK`, the batch it hands over keyed
`some kO`. -/
theorem ht_firstReplayT (G : FirstGeo) (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc) (parent : Dig)
    (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    HT H (TwK kO tags) (jcFirstReplayOCT au tags G kO nttLog allowZero src parent ws aRoot hRoot p)
      (OQ fun b : Batch => b.tr.key = some kO) := by
  unfold jcFirstReplayOCT
  refine ht_wOGuard H _ _ fun _ => ?_
  generalize claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = cb
  rcases cb with _ | ⟨tgt, ts⟩
  · exact ht_wRet H _ _ (fun _ h => by cases h)
  dsimp only
  refine ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ?_
  refine ht_wBind H _ (ht_firstT0 H au tags hau kO G parent) fun t0 k0 => ?_
  refine ht_wBind H _ (ht_rep H _ (prj_wOps _ _) (repP_ops H _ _) (Or.inl k0)) fun t1 h1 => ?_
  have k1 : t1.key = some kO := (h1 trivial).trans k0
  refine ht_wBind H _ (ht_rep H _ (prj_jcChFp2OCT t1) (repP_chFp2 H t1) (Or.inl k1)) fun e h2 => ?_
  have k2 : e.2.key = some kO := (h2 trivial).trans k1
  refine ht_wOGuard H _ _ fun _ => ?_
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k2 h)
    (ht_rep H _ (prj_jcFoldRoundsOCT _ _ _ _ _) (repP_fold H e.2 _ _ _ e.2 _) (Or.inl k2))) fun r2 k3 => ?_
  refine ht_wBind H _ (ht_rep H _ (prj_jcAbOCT _ _ _) (repP_ab H _ _ _) (Or.inl k3)) fun t3 h3 => ?_
  have k4 : t3.key = some kO := (h3 trivial).trans k3
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k4 h)
    (ht_rep H _ (prj_jcChIdxOCT _ _ _) (repP_chIdx H t3 _ _) (Or.inl k4))) fun r3 k5 => ?_
  refine ht_wOGuard H _ _ fun _ => ht_wOGuard H _ _ fun _ => ?_
  refine ht_wOBind H _ (Q1 := fun _ => True) (ht_wLift H _ (kl_cols H tags kO (oldColsA_keysQ au tags hau _ _ _ _ _))
    (fun _ _ => trivial)) fun gens _ => ?_
  refine ht_wOGuard H _ _ fun _ => ?_
  refine ht_wBind H _ (ht_rep H _ (prj_wOps _ _) (repP_ops H _ _) (Or.inl k5)) fun t4 h4 => ?_
  have k6 : t4.key = some kO := (h4 trivial).trans k5
  refine ht_wOBind H _ (ht_mono H _ (fun o h => oq_map k6 h)
    (ht_rep H _ (prj_jcDrawsOCT _ _ _ _ _) (repP_draws H t4 _ _ _ _) (Or.inl k6))) fun r5 k7 => ?_
  exact ht_wRet H _ _ (oq_omap _ _ _ fun _ => k7)

end Rungs

/-! ## 4. The terminal part's keyed pieces -/

section Term

variable {L : ℕ} (H : QB L → Dig) {SrcC FP : Type}

/-- **The tower tail** of the terminal part: the first rung's recording replay, then the later chain. -/
def tailT (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (sc : SrcC) (cx : Dig)
    (ws : List Fp2) (aRoot hRoot : Dig) (d : FP × LaterTail) : OC (QB L) Dig (Option Tr × List Op) :=
  wOBind (F.repT sc cx ws aRoot hRoot d.1) fun b2 => jcLaterChainOCT au tags cfg.nttLog cfg.later (F.w2 sc d.1) b2 d.2

/-- **The tower tail keeps `some kO`** when the first rung's recording replay does. -/
theorem ht_tailT (au : AuOC L) (tags : Role → MTag)
    (hau : ∀ s root pos c, AllQ (KQ (L := L) (RoleK tags)) (au tags s root pos c)) (kO : Dig) (cfg : BlockCfg)
    (F : FirstOCT L SrcC FP)
    (hF : ∀ sc cx ws a h fp, HT H (TwK kO tags) (F.repT sc cx ws a h fp) (OQ fun b : Batch => b.tr.key = some kO))
    (sc : SrcC) (cx : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (d : FP × LaterTail) :
    HT H (TwK kO tags) (tailT au tags cfg F sc cx ws aRoot hRoot d) (OQ fun t : Tr => t.key = some kO) :=
  ht_wOBind H _ (hF sc cx ws aRoot hRoot d.1) fun b2 k2 => ht_laterChainT H au tags hau kO _ _ _ b2 d.2 k2

theorem kl_bind {γ δ : Type} (Kp : Option Dig → Prop) {x : OC (QB L) Dig γ} {f : γ → OC (QB L) Dig δ}
    (hx : KL Kp (x.runLog H).2) (hf : KL Kp ((f (x.run H)).runLog H).2) : KL Kp ((x.bind f).runLog H).2 := by
  rw [OC.runLog_bind]
  exact kl_append Kp hx hf

/-- **An absorb from a transcript keyed in `Kp`**, then any continuation at a transcript of the same key. -/
theorem kl_ab {γ : Type} (Kp : Option Dig → Prop) (t : Tr) (l x : List UInt8) (f : Tr → OC (QB L) Dig γ)
    (hK : Kp t.key) (hf : ∀ t' : Tr, t'.key = t.key → KL Kp ((f t').runLog H).2) :
    KL Kp (((jcAbOC t l x).bind f).runLog H).2 := by
  have hr := repP_ab H t l x
  refine kl_bind H Kp (fun e he => ?_) (hf _ (repP_key H hr trivial))
  obtain ⟨n, hn⟩ := hr.pfx
  rw [hn] at he
  have h1 : e.1.1 = t.key := allQ_log H (jOpsOC_allQ_key t _) e he
  rw [h1]
  exact hK

/-- **The plan digest asks only under `some kO`.** -/
theorem contextT_keys (kO : Dig) (Gm : LaterGeo) (parent : Dig) (Kp : Option Dig → Prop) (hK : Kp (some kO)) :
    KL Kp ((jcContextOC (L := L) kO Gm parent).runLog H).2 := by
  unfold jcContextOC
  obtain ⟨n1, n2⟩ := jcNewOC_kl H Kp (L := L) (ascii "b6b-native-tower-plan") (some kO) hK
  refine kl_bind H Kp n1 (kl_ab H Kp _ _ _ _ (by rw [n2]; exact hK) fun t1 h1 =>
    kl_ab H Kp _ _ _ _ (by rw [h1, n2]; exact hK) fun t2 h2 =>
      kl_ab H Kp _ _ _ _ (by rw [h2, h1, n2]; exact hK) fun t3 _ => fun e he => by simp [OC.runLog] at he)

end Term

/-- **The first-rung decoder by queries asks only at the A and H roles' tag keys.** -/
theorem firstDecodeOC_keysQ {L : ℕ} {lr : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.LeafRule}
    (lo : ZK60.Lib.SegmentRun.JPrivacy.QLTree.LeafOC lr L)
    (hlo : ∀ tag s b, AllQ (KQ (L := L) (TagK tag)) (lo.oc tag s b)) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (bytes : List UInt8) :
    AllQ (KQ (L := L) (RoleK tags))
      (ZK60.Lib.SegmentRun.JPrivacy.QLFirstW.firstDecodeOC lo tags G aRoot hRoot bytes) := by
  unfold ZK60.Lib.SegmentRun.JPrivacy.QLFirstW.firstDecodeOC
  split
  · trivial
  · refine allQ_bind (allQ_mono (fun z hz => ⟨G.a.role, hz⟩)
      (ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS.expandOCR_keysQ lo hlo _ _ _ _)) fun aRes => ?_
    split
    · trivial
    · refine allQ_bind (allQ_mono (fun z hz => ⟨G.h.role, hz⟩)
        (ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS.expandOCR_keysQ lo hlo _ _ _ _)) fun hRes => ?_
      split
      · trivial
      · trivial

/-- **The terminal tower's twin is the wire decode, the bind, the plan digest, then the tower tail** (`rfl`). -/
theorem termTowerT_eq {L : ℕ} {SrcC FP : Type} (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg)
    (F : FirstOCT L SrcC FP) (sc : SrcC) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm.jcTermTowerOCHT au tags cfg F sc outer aRoot hRoot va vh bytes
      = wOBind (wLift (jcDecTowerOC cfg.later (F.dec sc aRoot hRoot) bytes)) fun d =>
          wOBind (wLift (jcBindBlockOC cfg.kOpen outer aRoot hRoot va vh cfg.allowZero)) fun r =>
            wBind (wLift (jcContextOC cfg.kOpen cfg.later r.2.1)) fun cx =>
              tailT au tags cfg F sc cx r.2.2 aRoot hRoot d := rfl

/-! ## 5. At S -/

/-- **No pinned tower-tail key is the run key**: the first-opening key differs from the stage transcript key, and no
v2 tower tag key is it. -/
theorem twK_ne_pinned : ∀ k, TwK ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.jV1OpeningTranscript
    ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.jV2TowerTags k
    → k ≠ some ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.jV2StageTranscript := by
  rintro k (rfl | ⟨r, h⟩)
  · intro h
    exact ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.dig_ne_of_toList_ne (by
      unfold ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.jV1OpeningTranscript
        ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys.jV2StageTranscript
      decide) (Option.some.inj h)
  · rcases h with rfl | rfl | rfl <;> cases r <;> decide

/-- A query keyed outside the run key is no link of the run's chain. -/
theorem ldec_none_of_ne {L : ℕ} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (z : QB L) (h : z.1 ≠ key) : (chainEncB key domain hs L hL).ldec z = none := by
  simp [chainEncB, h]

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.J.Blk (jCfgV2)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- S's tower tags are statement-free. -/
theorem pubAt_tags (s : ClsStmt Hdr) : (cfg.pubAt s).tags = cfg.P₀.towerTags := rfl

/-- S's first-opening key is statement-free. -/
theorem pubAt_blockKey (s : ClsStmt Hdr) : (cfg.pubAt s).blockKey = cfg.P₀.blockKey := rfl

/-- **At S no tower-tail key is the run key** (`JDeployedConfigS.hkeys`). -/
theorem twK_ne_key : ∀ k, TwK cfg.P₀.blockKey cfg.P₀.towerTags k → k ≠ cfg.key := by
  rw [cfg.hkeys.blockKey, cfg.hkeys.towerTags, cfg.hkeys.key]
  exact twK_ne_pinned

/-- S's authenticator (`auLeaf lrV2OC.oc`) asks only at the roles' tag keys. -/
theorem hauS (tags : Role → MTag) :
    ∀ s root pos c, AllQ (KQ (L := Lq) (RoleK tags)) (auLeaf (lrV2OC (L := Lq)).oc tags s root pos c) :=
  auLeaf_keysQ _ (fun tag s b => ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS.lrV2OC_keysQ tag s b) tags

/-- **S'S TOWER TAIL KEEPS `some K_open`**: on S's objects (the block computation's tags and configuration at `sJ`,
the first rung `firstOCTA lrV2OC (cfg.pubAt s)`), every query is at `some K_open` or a v2 tower tag key, and the
transcript it ends on is keyed `some K_open`. -/
theorem tailS_keys (G : QB Lq → Dig) (sJ s : ClsStmt Hdr) (sc : BlockSrc) (cx : Dig) (ws : List Fp2) (aRoot hRoot : Dig)
    (d : FirstRungP × LaterTail) :
    HT G (TwK cfg.P₀.blockKey cfg.P₀.towerTags)
      (tailT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
        (firstOCTA lrV2OC (cfg.pubAt s)) sc cx ws aRoot hRoot d) (OQ fun t : Tr => t.key = some cfg.P₀.blockKey) :=
  ht_tailT G (auLeaf (lrV2OC (L := Lq)).oc) cfg.P₀.towerTags (hauS Lq cfg.P₀.towerTags) cfg.P₀.blockKey _ _
    (fun sc cx ws a h fp => ht_firstReplayT G (auLeaf (lrV2OC (L := Lq)).oc) cfg.P₀.towerTags
      (hauS Lq cfg.P₀.towerTags) cfg.P₀.blockKey _ _ true sc cx ws a h fp) sc cx ws aRoot hRoot d

/-- **No query of S's tower tail is a link of the run's chain.** -/
theorem tailS_ldec_none (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (sJ s : ClsStmt Hdr) (sc : BlockSrc) (cx : Dig) (ws : List Fp2) (aRoot hRoot : Dig)
    (d : FirstRungP × LaterTail) :
    ∀ e ∈ ((tailT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
        (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s)) sc cx ws aRoot hRoot
        d).runLog G).2, (chainEncB cfg.key cfg.domain hs Lq hL).ldec e.1 = none :=
  fun e he => ldec_none_of_ne cfg.key cfg.domain hs hL e.1
    (twK_ne_key cfg _ ((tailS_keys Lq cfg G sJ s sc cx ws aRoot hRoot d).1 e he))

/-- **No query of S's plan digest is a link of the run's chain.** -/
theorem contextS_ldec_none (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (sJ : ClsStmt Hdr) (parent : Dig) :
    ∀ e ∈ ((jcContextOC (L := Lq) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen
        (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later parent).runLog G).2,
      (chainEncB cfg.key cfg.domain hs Lq hL).ldec e.1 = none :=
  fun e he => ldec_none_of_ne cfg.key cfg.domain hs hL e.1
    (twK_ne_key cfg _ (contextT_keys G cfg.P₀.blockKey _ parent (TwK cfg.P₀.blockKey cfg.P₀.towerTags) (Or.inl rfl)
      e he))

/-- **No query of S's tower wire decode is a link of the run's chain.** -/
theorem decTowerS_ldec_none (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (G : QB Lq → Dig) (sJ s : ClsStmt Hdr) (sc : BlockSrc) (aRoot hRoot : Dig) (bytes : List UInt8) :
    ∀ e ∈ ((jcDecTowerOC (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
        ((firstOCTA (lrV2OC (L := Lq)) (cfg.pubAt s)).dec sc aRoot hRoot) bytes).runLog G).2,
      (chainEncB cfg.key cfg.domain hs Lq hL).ldec e.1 = none :=
  fun e he => ldec_none_of_ne cfg.key cfg.domain hs hL e.1 (twK_ne_key cfg _ (Or.inr (allQ_log G
    (jcDecTowerOC_allQ _ _ (fun x => firstDecodeOC_keysQ lrV2OC
      (fun tag s b => ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS.lrV2OC_keysQ tag s b) cfg.P₀.towerTags _ _ _ x)
      bytes) e he)))

end AtS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV1OpeningTranscript jV2TowerTags jV2StageTranscript)

/-- **Failure control**: the run key itself is no tower-tail key at the pinned v2 keys. -/
theorem runKey_not_twK : ¬ TwK jV1OpeningTranscript jV2TowerTags (some jV2StageTranscript) :=
  fun h => twK_ne_pinned _ h rfl

/-- The fixture's first-rung start at the zero oracle. -/
def fxT0 : OC (QB 256) Dig (Tr × List Op) := jcFirstT0OCT jV1OpeningTranscript ncFirstGeo zeroDig

/-- **The start's log is not empty** (its fresh start query). -/
theorem fxT0_ne : ((fxT0.runLog (fun _ => zeroDig)).2) ≠ [] := by
  unfold fxT0 jcFirstT0OCT
  rw [wBind_log, log_of_prj _ _ _ (prj_wLift _)]
  unfold jcNewOC
  rw [dite_cond_eq_true (eq_true (by decide +kernel : (startMsg (ascii firstOpeningProfile)).length ≤ 256))]
  exact List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _

/-- The component's non-vacuity (gate convention): at the pinned v2 keys and the zero oracle the first rung's start
twin asks a nonempty log, every entry a tower-tail key, ending on a transcript keyed `some K_open` (`ht_firstT0`); the
run key is no tower-tail key (failure control `runKey_not_twK`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 256 → Dig
  premises G := (fxT0.runLog G).2 ≠ []
  honestAccepts G := HT G (TwK jV1OpeningTranscript jV2TowerTags) fxT0 (fun t : Tr => t.key = some jV1OpeningTranscript)
    ∧ ¬ TwK jV1OpeningTranscript jV2TowerTags (some jV2StageTranscript)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, fxT0_ne, ht_firstT0 _ (au := jcAuthOC) jV2TowerTags
    (fun s root pos c => ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ.jcAuthOC_keysQ jV2TowerTags s root pos c)
    jV1OpeningTranscript ncFirstGeo zeroDig, runKey_not_twK⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS
