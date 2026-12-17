/-
J8 completeness, the squeeze-freshness premise `SealedFreshRJ.JDeployedSqueezeFreshSR`, part 1: **the counter
discipline of a query log** (the generic layer of its discharge by query-log models of the v2 site contexts).

A site's squeeze point is `squeezeIn tr = (tr.key, squeezeMsg tr.state tr.counter)`, 47 bytes. A query log is *below*
counter `n` under key `k` when each of its `k`-keyed 47-byte queries is a squeeze query at a counter below `n`. A log
below the site transcript's own counter never contains the site's point (the counter is the message's last eight
bytes, `HonestClassify.squeezeMsg_inj`), at EVERY oracle: no probability and no exception event.

* `SqBelow`, `LogBelow`; `sqBelow_mono`, `logBelow_mono`; `sqBelow_key_ne` (another key), `sqBelow_len_ne` (not 47
  bytes: every absorb, `HonestClassify.absorbMsg_length`), `sqBelow_sq` (a squeeze at a lower counter);
* composition: `logBelow_ret`, **`logBelow_bind`**, `logBelow_bind_iff`, `logBelow_obind`, `logBelow_ebind`;
* **`squeezeIn_not_mem`**: a log below `tr.counter` under `tr.key` does not contain `tr`'s squeeze point;
* the transcript primitives with their counters: `opSq` (the squeezes of an op list), **`logBelow_jOpsOC`** and
  `runOps_counter_toNat` (a replay of `ops` from `t` is below `t.counter + opSq ops` and ends there, when no counter
  wraps), `logBelow_jcSqOC`, **`logBelow_jcChVecOC`**, `jcChVec_counter_toNat`, `logBelow_jcNewOC` (the start query is
  not 47 bytes when the domain is not 35 bytes), `logBelow_liftHashOC_key` / `_len`;
* `logBelow_posOC`: a position tag (`posTag`, two squeezes of a CLONE) is below `t.counter + 2`; the run's transcript
  is NOT advanced by it, so a later run squeeze at `t.counter` or `t.counter + 1` may repeat one of its queries
  (failure control below): the site models leave the tags out (the tags' values reach only the frame bytes);
* **`squeezeFreshSR_of_log`**: `JDeployedSqueezeFreshSR` with the empty collision predicate holds when each v2 site
  context is computed by a query-log model returning the site's transcript and bad digests, whose log at every oracle
  is below that transcript's counter under its key (through `CompleteSVJ.squeezeFreshSR_of_oc`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a concrete start and oracle, after an absorb and a squeeze the next
squeeze point is not in the replay's log (`squeezeIn_not_mem` at work); failure control: the next squeeze point of an
un-advanced transcript IS in the log of its position tag (`posOC`), so the counter discipline is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CompleteSVJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosOC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Replay
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SlotRep
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBase

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshLogJ

open ZK60 ZK60.Exec
open ZK60.J.Run (jOpsOC jOpsOC_run)
open ZK60.HonestClassify (squeezeMsg_length absorbMsg_length squeezeMsg_inj)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (squeezeIn)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Fresh (toQB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcChVecOC jcChVecOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind ebind obind_queries ebind_queries queries_ret)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Queries and logs below a counter -/

section Gen

variable {L : ℕ} {α β ε : Type}

/-- A query is **below counter `n` under key `k`**: if it carries `k` and is 47 bytes long, it is a squeeze query at a
counter below `n`. -/
def SqBelow (k : Option Dig) (n : ℕ) (q : QB L) : Prop :=
  q.1 = k → q.2.1.length = 47 → ∃ (st : Dig) (c : UInt64), q.2.1 = squeezeMsg st c ∧ c.toNat < n

/-- **A log below counter `n` under key `k`**: every query the computation asks at `G` is below `n`. -/
def LogBelow (k : Option Dig) (n : ℕ) (G : QB L → Dig) (A : OC (QB L) Dig α) : Prop :=
  ∀ q ∈ OC.queries G A, SqBelow k n q

theorem sqBelow_mono {k : Option Dig} {n m : ℕ} {q : QB L} (h : n ≤ m) (hq : SqBelow k n q) : SqBelow k m q :=
  fun h1 h2 => by
    obtain ⟨st, c, e, hc⟩ := hq h1 h2
    exact ⟨st, c, e, lt_of_lt_of_le hc h⟩

theorem logBelow_mono {k : Option Dig} {n m : ℕ} {G : QB L → Dig} {A : OC (QB L) Dig α} (h : n ≤ m)
    (hA : LogBelow k n G A) : LogBelow k m G A :=
  fun q hq => sqBelow_mono h (hA q hq)

theorem sqBelow_key_ne {k : Option Dig} {n : ℕ} {q : QB L} (h : q.1 ≠ k) : SqBelow k n q :=
  fun h1 => absurd h1 h

theorem sqBelow_len_ne {k : Option Dig} {n : ℕ} {q : QB L} (h : q.2.1.length ≠ 47) : SqBelow k n q :=
  fun _ h2 => absurd h2 h

theorem sqBelow_sq {k key : Option Dig} {n : ℕ} {st : Dig} {c : UInt64}
    (h : (squeezeMsg st c).length ≤ L) (hc : c.toNat < n) :
    SqBelow k n ((key, ⟨squeezeMsg st c, h⟩) : QB L) :=
  fun _ _ => ⟨st, c, rfl, hc⟩

/-- An absorb query is below every counter (it has at least 48 bytes). -/
theorem sqBelow_absorb {k key : Option Dig} {n : ℕ} {st : Dig} {l x : List UInt8}
    (h : (absorbMsg st l x).length ≤ L) :
    SqBelow k n ((key, ⟨absorbMsg st l x, h⟩) : QB L) :=
  sqBelow_len_ne (by have := absorbMsg_length st l x; dsimp only; omega)

theorem logBelow_ret {k : Option Dig} {n : ℕ} {G : QB L → Dig} (a : α) :
    LogBelow k n G (OC.ret a : OC (QB L) Dig α) := by
  intro q hq
  rw [queries_ret] at hq
  cases hq

theorem logBelow_bind_iff {k : Option Dig} {n : ℕ} {G : QB L → Dig} (A : OC (QB L) Dig α)
    (f : α → OC (QB L) Dig β) :
    LogBelow k n G (A.bind f) ↔ LogBelow k n G A ∧ LogBelow k n G (f (A.run G)) := by
  unfold LogBelow
  simp only [OC.queries_bind, List.mem_append]
  exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩,
    fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

/-- **Sequential composition.** -/
theorem logBelow_bind {k : Option Dig} {n : ℕ} {G : QB L → Dig} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : LogBelow k n G A) (hf : LogBelow k n G (f (A.run G))) : LogBelow k n G (A.bind f) :=
  (logBelow_bind_iff A f).mpr ⟨hA, hf⟩

theorem logBelow_obind {k : Option Dig} {n : ℕ} {G : QB L → Dig} {A : OC (QB L) Dig (Option α)}
    {f : α → OC (QB L) Dig (Option β)} (hA : LogBelow k n G A)
    (hf : ∀ a, A.run G = some a → LogBelow k n G (f a)) : LogBelow k n G (obind A f) := by
  intro q hq
  rw [obind_queries, List.mem_append] at hq
  rcases hq with hq | hq
  · exact hA q hq
  · cases e : A.run G with
    | none => rw [e] at hq; cases hq
    | some a => rw [e] at hq; exact hf a e q hq

theorem logBelow_ebind {k : Option Dig} {n : ℕ} {G : QB L → Dig} {A : OC (QB L) Dig (Except ε α)}
    {f : α → OC (QB L) Dig (Except ε β)} (hA : LogBelow k n G A)
    (hf : ∀ a, A.run G = .ok a → LogBelow k n G (f a)) : LogBelow k n G (ebind A f) := by
  intro q hq
  rw [ebind_queries, List.mem_append] at hq
  rcases hq with hq | hq
  · exact hA q hq
  · cases e : A.run G with
    | error x => rw [e] at hq; cases hq
    | ok a => rw [e] at hq; exact hf a e q hq

/-- **The site's point is fresh**: a log below the transcript's own counter, under its key, does not contain the
transcript's squeeze point, at every oracle. -/
theorem squeezeIn_not_mem {G : QB L → Dig} {A : OC (QB L) Dig α} (tr : Tr) (y : QB L)
    (hy : toQB L (squeezeIn tr) = some y) (hlog : LogBelow tr.key tr.counter.toNat G A) :
    y ∉ OC.queries G A := by
  intro hmem
  unfold toQB at hy
  split at hy
  · rename_i hl
    cases hy
    obtain ⟨st, c, e, hc⟩ := hlog _ hmem rfl (squeezeMsg_length _ _)
    have := squeezeMsg_inj e
    change tr.counter = c at this
    subst this
    exact lt_irrefl _ hc
  · cases hy

end Gen

/-! ## 2. The transcript primitives and their counters -/

section Prim

variable {L : ℕ}

/-- The squeezes of a list of transcript operations. -/
def opSq : List Op → ℕ
  | [] => 0
  | .absorb _ _ :: ops => opSq ops
  | .squeeze :: ops => opSq ops + 1

theorem uint64_succ_toNat (c : UInt64) (h : c.toNat + 1 < 2 ^ 64) : (c + 1).toNat = c.toNat + 1 := by
  rw [UInt64.toNat_add]
  simp only [UInt64.toNat_one]
  exact Nat.mod_eq_of_lt h

/-- **A replay's log is below its end counter**, when no counter wraps. -/
theorem logBelow_jOpsOC (G : QB L → Dig) (k : Option Dig) :
    ∀ (t : Tr) (ops : List Op), t.counter.toNat + opSq ops < 2 ^ 64 →
      LogBelow k (t.counter.toNat + opSq ops) G (jOpsOC t ops)
  | t, [], _ => logBelow_ret t
  | t, .absorb l x :: ops, hw => by
    unfold jOpsOC
    split
    · rename_i h
      intro q hq
      rw [OC.queries_ask, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact sqBelow_absorb h
      · exact logBelow_jOpsOC G k { t with state := G (t.key, ⟨absorbMsg t.state l x, h⟩) } ops hw q hq
    · exact logBelow_jOpsOC G k { t with state := zeroDig } ops hw
  | t, .squeeze :: ops, hw => by
    have hw' : t.counter.toNat + 1 < 2 ^ 64 := by simp only [opSq] at hw; omega
    have hc := uint64_succ_toNat t.counter hw'
    have hb : (t.counter + 1).toNat + opSq ops = t.counter.toNat + opSq (.squeeze :: ops) := by
      rw [hc]; simp only [opSq]; omega
    have hw2 : (t.counter + 1).toNat + opSq ops < 2 ^ 64 := by rw [hb]; exact hw
    unfold jOpsOC
    split
    · rename_i h
      intro q hq
      rw [OC.queries_ask, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact sqBelow_sq h (by simp only [opSq]; omega)
      · have := logBelow_jOpsOC G k
          { t with state := G (t.key, ⟨squeezeMsg t.state t.counter, h⟩), counter := t.counter + 1 } ops hw2 q hq
        rw [hb] at this
        exact this
    · have := logBelow_jOpsOC G k { t with state := zeroDig, counter := t.counter + 1 } ops hw2
      rw [hb] at this
      exact this

/-- **A replay ends at its start counter plus its squeezes**, when no counter wraps. -/
theorem runOps_counter_toNat (H : HIn → Dig) :
    ∀ (t : Tr) (ops : List Op), t.counter.toNat + opSq ops < 2 ^ 64 →
      (runOps H t ops).counter.toNat = t.counter.toNat + opSq ops
  | t, [], _ => rfl
  | t, .absorb l x :: ops, hw => runOps_counter_toNat H (t.absorb H l x) ops hw
  | t, .squeeze :: ops, hw => by
    have hw' : t.counter.toNat + 1 < 2 ^ 64 := by simp only [opSq] at hw; omega
    have hc := uint64_succ_toNat t.counter hw'
    have hw2 : (t.squeeze H).2.counter.toNat + opSq ops < 2 ^ 64 := by
      change (t.counter + 1).toNat + opSq ops < 2 ^ 64
      rw [hc]; simp only [opSq] at hw; omega
    rw [runOps, runOps_counter_toNat H _ ops hw2]
    change (t.counter + 1).toNat + opSq ops = t.counter.toNat + (opSq ops + 1)
    rw [hc]; omega

/-- **One squeeze** is below `t.counter + 1`. -/
theorem logBelow_jcSqOC (G : QB L → Dig) (k : Option Dig) (t : Tr) :
    LogBelow k (t.counter.toNat + 1) G (jcSqOC t) := by
  unfold jcSqOC
  split
  · rename_i h
    intro q hq
    rw [OC.queries_ask, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact sqBelow_sq h (by omega)
    · exact logBelow_ret _ q hq
  · exact logBelow_ret _

theorem jcSq_counter_toNat (H : HIn → Dig) (t : Tr) (hw : t.counter.toNat + 1 < 2 ^ 64) :
    (t.squeeze H).2.counter.toNat = t.counter.toNat + 1 :=
  uint64_succ_toNat t.counter hw

/-- **`n` challenges** are below `t.counter + n`, when no counter wraps. -/
theorem logBelow_jcChVecOC (G : QB L → Dig) (k : Option Dig) :
    ∀ (t : Tr) (n : ℕ), t.counter.toNat + n < 2 ^ 64 → LogBelow k (t.counter.toNat + n) G (jcChVecOC t n)
  | t, 0, _ => logBelow_ret _
  | t, n + 1, hw => by
    have hc := jcSq_counter_toNat (liftH G) t (by omega)
    unfold jcChVecOC
    refine logBelow_bind (logBelow_mono (by omega) (logBelow_jcSqOC G k t)) (logBelow_bind ?_ (logBelow_ret _))
    rw [jcSqOC_run]
    have := logBelow_jcChVecOC G k (t.squeeze (liftH G)).2 n (by rw [hc]; omega)
    rw [hc] at this
    exact logBelow_mono (by omega) this

theorem jcChVec_counter_toNat (H : HIn → Dig) :
    ∀ (t : Tr) (n : ℕ), t.counter.toNat + n < 2 ^ 64 → (t.challengeFp2Vec H n).2.counter.toNat = t.counter.toNat + n
  | t, 0, _ => rfl
  | t, n + 1, hw => by
    have hc := jcSq_counter_toNat H t (by omega)
    have := jcChVec_counter_toNat H (t.squeeze H).2 n (by rw [hc]; omega)
    simp only [Tr.challengeFp2Vec, Tr.challengeFp2]
    rw [this, hc]
    omega

/-- **The transcript's creation** is below every counter when the start message is not 47 bytes. -/
theorem logBelow_jcNewOC (G : QB L → Dig) (k : Option Dig) (n : ℕ) (domain : List UInt8) (key : Option Dig)
    (hd : (startMsg domain).length ≠ 47) : LogBelow k n G (jcNewOC domain key) := by
  unfold jcNewOC
  split
  · intro q hq
    rw [OC.queries_ask, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact sqBelow_len_ne hd
    · exact logBelow_ret _ q hq
  · exact logBelow_ret _

/-- An outside query under another key is below every counter. -/
theorem logBelow_liftHashOC_key (G : QB L → Dig) (k : Option Dig) (n : ℕ) (q : HIn) (hk : q.key ≠ k) :
    LogBelow k n G (liftHashOC (L := L) q) := by
  unfold liftHashOC
  split
  · intro y hy
    rw [OC.queries_ask, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact sqBelow_key_ne hk
    · exact logBelow_ret _ y hy
  · exact logBelow_ret _

/-- An outside query that is not 47 bytes is below every counter. -/
theorem logBelow_liftHashOC_len (G : QB L → Dig) (k : Option Dig) (n : ℕ) (q : HIn) (hl : q.msg.length ≠ 47) :
    LogBelow k n G (liftHashOC (L := L) q) := by
  unfold liftHashOC
  split
  · intro y hy
    rw [OC.queries_ask, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact sqBelow_len_ne hl
    · exact logBelow_ret _ y hy
  · exact logBelow_ret _

/-- A squeeze query through `liftHashOC` at a counter below `n`. -/
theorem logBelow_liftHashOC_sq (G : QB L → Dig) (k key : Option Dig) (n : ℕ) (st : Dig) (c : UInt64)
    (hc : c.toNat < n) : LogBelow k n G (liftHashOC (L := L) ⟨key, squeezeMsg st c⟩) := by
  unfold liftHashOC
  split
  · rename_i h
    intro y hy
    rw [OC.queries_ask, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact sqBelow_sq h hc
    · exact logBelow_ret _ y hy
  · exact logBelow_ret _

/-- **A position tag** (two squeezes of a clone of `t`) is below `t.counter + 2`, when no counter wraps. The run's
transcript stays at `t`. -/
theorem logBelow_posOC (G : QB L → Dig) (k : Option Dig) (t : Tr) (hw : t.counter.toNat + 1 < 2 ^ 64) :
    LogBelow k (t.counter.toNat + 2) G (posOC (L := L) t) := by
  have hc := uint64_succ_toNat t.counter hw
  unfold posOC
  exact logBelow_bind (logBelow_liftHashOC_sq G k _ _ _ _ (by omega))
    (logBelow_bind (logBelow_liftHashOC_sq G k _ _ _ _ (by omega)) (logBelow_ret _))

end Prim

/-! ## 3. The premise from counter-disciplined site models -/

section Assembly

open ZK60.J
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2
open ZK60.Lib.SegmentRun.JHonest.SealedFreshRJ (JDeployedSqueezeFreshSR deployedCtxSR)
open ZK60.Lib.SegmentRun.JHonest.CompleteSVJ (squeezeFreshSR_of_oc)

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (rJ : Level1View.JJointFirstRung) (tJ : Level1View.JJointTailChain)
  (rB : Fin blocks → Level1View.JBlkFirstRung) (tB : Fin blocks → Level1View.JBlkTailChain)

/-- The context a site model's value names: the point of its transcript, and its bad digests. -/
def ctxOfTB (o : Option (Tr × Finset Dig)) : Option (QB Lq × Finset Dig) :=
  o.bind fun p => (toQB Lq (squeezeIn p.1)).map fun y => (y, p.2)

/-- **The squeeze-freshness premise from counter-disciplined site models**: if each v2 site context is computed by a
query-log model `M` returning the site's transcript and bad digests, and at every oracle where the model reaches its
site the log is below that transcript's counter under its key, then `JDeployedSqueezeFreshSR` holds with the empty
collision predicate. -/
theorem squeezeFreshSR_of_log (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)
    (M : (c : JRunInterface.Cursor) → (kind : Fin 7) → Fin (InstalledCover28.cursorSiteCounts c kind) →
      JFullSaltedCoins rJ tJ rB tB → OC (QB Lq) Dig (Option (Tr × Finset Dig)))
    (hrun : ∀ c kind idx cs G,
      deployedCtxSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv c kind idx G cs =
        ctxOfTB Lq ((M c kind idx cs).run G))
    (hlog : ∀ c kind idx cs G tr B, (M c kind idx cs).run G = some (tr, B) →
      LogBelow tr.key tr.counter.toNat G (M c kind idx cs)) :
    JDeployedSqueezeFreshSR Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
      (fun _ _ _ _ _ => False) := by
  refine squeezeFreshSR_of_oc Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB tok v hv
    (fun c kind idx cs => (M c kind idx cs).bind fun o => .ret (ctxOfTB Lq o)) ?_ ?_
  · intro c kind idx cs G
    rw [hrun, OC.run_bind]
    rfl
  · intro c kind idx cs G q B hq
    rw [OC.run_bind] at hq
    change ctxOfTB Lq ((M c kind idx cs).run G) = some (q, B) at hq
    rw [OC.queries_bind, List.mem_append, not_or]
    refine ⟨?_, by rw [queries_ret]; simp⟩
    unfold ctxOfTB at hq
    cases e : (M c kind idx cs).run G with
    | none => rw [e] at hq; cases hq
    | some p =>
      obtain ⟨tr, B'⟩ := p
      rw [e] at hq
      change (toQB Lq (squeezeIn tr)).map (fun y => (y, B')) = some (q, B) at hq
      obtain ⟨y, hy, hyq⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨rfl, -⟩ := Prod.mk.inj hyq
      exact squeezeIn_not_mem tr y hy (hlog c kind idx cs G tr B' e)

end Assembly

/-! ## Non-vacuity -/

/-- The toy start: zero state, counter `0`, no key. -/
def toyT : Tr := ⟨zeroDig, 0, none⟩

/-- The toy replay: one absorb, one squeeze. -/
def toyOps : List Op := [.absorb [] [], .squeeze]

/-- Non-vacuity. Fixture: a start transcript and an oracle at `L = 64`; premise: the start is the toy start;
conclusion: after the toy replay the next squeeze point is not in the replay's log, and (failure control) the next
squeeze point of the un-advanced start IS in the log of its position tag. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Tr × (QB 64 → Dig)
  premises p := p.1 = toyT
  honestAccepts p :=
    (∀ y, toQB 64 (squeezeIn (runOps (liftH p.2) p.1 toyOps)) = some y →
      y ∉ OC.queries p.2 (jOpsOC p.1 toyOps)) ∧
    (∃ y, toQB 64 (squeezeIn p.1) = some y ∧ y ∈ OC.queries p.2 (posOC (L := 64) p.1))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(toyT, fun _ => zeroDig), rfl, fun y hy => ?_, ?_⟩
  · have hc : (runOps (liftH (fun _ : QB 64 => zeroDig)) toyT toyOps).counter.toNat = toyT.counter.toNat + opSq toyOps :=
      runOps_counter_toNat _ toyT toyOps (by decide)
    have hk : (runOps (liftH (fun _ : QB 64 => zeroDig)) toyT toyOps).key = toyT.key := rfl
    refine squeezeIn_not_mem _ y hy ?_
    rw [hc, hk]
    exact logBelow_jOpsOC _ _ toyT toyOps (by decide)
  · have hl : (squeezeMsg zeroDig 0).length ≤ 64 := by rw [squeezeMsg_length]; omega
    refine ⟨(none, ⟨squeezeMsg zeroDig 0, hl⟩), ?_, ?_⟩
    · unfold toQB
      split
      · rfl
      · rename_i h; exact absurd hl h
    · unfold posOC
      rw [OC.queries_bind]
      refine List.mem_append_left _ ?_
      unfold liftHashOC
      split
      · rw [OC.queries_ask]; exact List.mem_cons.mpr (Or.inl rfl)
      · rename_i h; exact absurd hl h

end ZK60.Lib.SegmentRun.JHonest.FreshLogJ
