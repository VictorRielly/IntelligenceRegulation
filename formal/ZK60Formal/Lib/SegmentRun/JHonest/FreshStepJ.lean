/-
J8 completeness, the squeeze-freshness premise, part 6 (item 2 of the session-41 plan, piece (a)): **the counter
discipline of a step**, the composition invariant for the run's computations.

A computation started at counter `n` is *disciplined* (`Disc k G n e ctr A`) when, at oracle `G`, every counter `m` its
result names (`ctr`, `none` on a refusal) satisfies `n + e ≤ m ≤ n + |log|` and the log is below `m` under key `k`
(`FreshLogJ.LogBelow`), provided `n + |log| < 2^64`. The no-wrap proviso is discharged at the end from a query budget
(`OC.Bounded`, `OC.length_queries_le`): every squeeze of the run is a query (`47 ≤ L`), so no counter passes
`n + |log|`. `DiscX k G n d ctr A` is the exact form (`m = n + d`), used on the side of a FORK.

* `DiscX.disc`, `disc_mono_e`, `disc_ctr`, `discX_d_eq`, `disc_ret`, `discX_ret`;
* sequential composition: **`disc_bindT`**, **`discX_bindT`** (total counters), `disc_bind`, `disc_obind`,
  `disc_ebind`, `discX_ebind`; a prefix with no counter effect (`disc_bind_free`, `discX_bind_free`: trees, other
  keys);
* **forks** (`disc_fork`, `disc_ebind_fork`): a computation from `n` whose result is dropped or read only, then a
  computation from the SAME `n`; the fork's exact advance must not exceed the continuation's least advance;
* the transcript primitives at `47 ≤ L`: `opSq_le_length`, **`discX_jOpsOC`**, `discX_jcAbOC`, **`discX_jcSqOC`**,
  **`discX_jcChVecOC`**, `discX_jcIdxLoopOC` and `discX_jcChIdxOC` (the index loop, `TailRep.idxSq` squeezes);
* `logBelow_of_disc`: the site form (`LogBelow` at the result's counter);
* **`discX_of_repP`**, **`discX_of_repPK`**: the bridge from the soundness side's replay representations
  (`SrcSkip.RepP`, `TailKs.RepPK`: an accepted run's log, filtered to the keys `Ks ∋ k`, is the log of replaying an
  op list `ops`): exact discipline with advance `opSq ops`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): two challenges from the toy start advance the counter by exactly `2`;
failure control: "at least `3`" is false for them (so the lower bound is load-bearing for forks).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshTreeJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPrim
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TailRep

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshStepJ

open ZK60 ZK60.Exec ZK60.J
open ZK60.J.Run (jOpsOC jOpsOC_run)
open ZK60.HonestClassify (squeezeMsg_length)
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcSqOC_run jcSqOC_bounded jcAbOC jcChVecOC jcChVecOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcIdxLoopOC jcChIdxOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep (idxSq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs (RepPK fKs)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind ebind)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The invariant and its composition -/

section Gen

variable {L : ℕ} {α β ε : Type}

/-- **Counter discipline from `n`, advancing at least `e`.** -/
def Disc (k : Option Dig) (G : QB L → Dig) (n e : ℕ) (ctr : α → Option ℕ) (A : OC (QB L) Dig α) : Prop :=
  ∀ m, ctr (A.run G) = some m → n + (OC.queries G A).length < 2 ^ 64 →
    n + e ≤ m ∧ m ≤ n + (OC.queries G A).length ∧ LogBelow k m G A

/-- **Exact counter discipline from `n`, advancing exactly `d`.** -/
def DiscX (k : Option Dig) (G : QB L → Dig) (n d : ℕ) (ctr : α → Option ℕ) (A : OC (QB L) Dig α) : Prop :=
  ∀ m, ctr (A.run G) = some m → n + (OC.queries G A).length < 2 ^ 64 →
    m = n + d ∧ d ≤ (OC.queries G A).length ∧ LogBelow k m G A

/-- The counter of an optional result. -/
def oC (c : α → ℕ) : Option α → Option ℕ := fun o => o.map c

/-- The counter of an accepted result; none on a refusal. -/
def eC (c : α → ℕ) : Except ε α → Option ℕ
  | .ok a => some (c a)
  | .error _ => none

variable {k : Option Dig} {G : QB L → Dig}

theorem DiscX.disc {n d : ℕ} {ctr : α → Option ℕ} {A : OC (QB L) Dig α} (h : DiscX k G n d ctr A) :
    Disc k G n d ctr A := fun m hm hw => by
  obtain ⟨h1, h2, h3⟩ := h m hm hw
  exact ⟨by omega, by omega, h3⟩

theorem disc_mono_e {n e e' : ℕ} {ctr : α → Option ℕ} {A : OC (QB L) Dig α} (he : e' ≤ e) (h : Disc k G n e ctr A) :
    Disc k G n e' ctr A := fun m hm hw => by
  obtain ⟨h1, h2, h3⟩ := h m hm hw
  exact ⟨by omega, h2, h3⟩

theorem disc_ctr {n e : ℕ} {c c' : α → Option ℕ} {A : OC (QB L) Dig α} (h : Disc k G n e c A)
    (hc : ∀ m, c' (A.run G) = some m → c (A.run G) = some m) : Disc k G n e c' A :=
  fun m hm hw => h m (hc m hm) hw

theorem discX_ctr {n d : ℕ} {c c' : α → Option ℕ} {A : OC (QB L) Dig α} (h : DiscX k G n d c A)
    (hc : ∀ m, c' (A.run G) = some m → c (A.run G) = some m) : DiscX k G n d c' A :=
  fun m hm hw => h m (hc m hm) hw

theorem discX_d_eq {n d d' : ℕ} {ctr : α → Option ℕ} {A : OC (QB L) Dig α} (hd : d = d') (h : DiscX k G n d ctr A) :
    DiscX k G n d' ctr A := hd ▸ h

theorem disc_ret {n : ℕ} {ctr : α → Option ℕ} (a : α) (h : ∀ m, ctr a = some m → m = n) :
    Disc k G n 0 ctr (OC.ret a : OC (QB L) Dig α) := fun m hm _ => by
  have := h m hm
  exact ⟨by omega, by omega, logBelow_ret a⟩

theorem discX_ret {n : ℕ} {ctr : α → Option ℕ} (a : α) (h : ∀ m, ctr a = some m → m = n) :
    DiscX k G n 0 ctr (OC.ret a : OC (QB L) Dig α) := fun m hm _ => by
  have := h m hm
  exact ⟨by omega, Nat.zero_le _, logBelow_ret a⟩

/-- **Sequential composition.** -/
theorem disc_bind {n e1 e2 : ℕ} {cA : α → Option ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α}
    {f : α → OC (QB L) Dig β} (hA : Disc k G n e1 cA A)
    (hf : ∀ m', cB ((f (A.run G)).run G) = some m' → ∃ mA, cA (A.run G) = some mA ∧ Disc k G mA e2 cB (f (A.run G))) :
    Disc k G n (e1 + e2) cB (A.bind f) := by
  intro m' hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  obtain ⟨mA, hmA, hD⟩ := hf m' hm
  obtain ⟨h1, h2, h3⟩ := hA mA hmA (by omega)
  obtain ⟨h4, h5, h6⟩ := hD m' hm (by omega)
  exact ⟨by omega, by omega, logBelow_bind (logBelow_mono (by omega) h3) h6⟩

/-- **Exact sequential composition.** -/
theorem discX_bind {n d1 d2 : ℕ} {cA : α → Option ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α}
    {f : α → OC (QB L) Dig β} (hA : DiscX k G n d1 cA A)
    (hf : ∀ m', cB ((f (A.run G)).run G) = some m' → ∃ mA, cA (A.run G) = some mA ∧ DiscX k G mA d2 cB (f (A.run G))) :
    DiscX k G n (d1 + d2) cB (A.bind f) := by
  intro m' hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  obtain ⟨mA, hmA, hD⟩ := hf m' hm
  obtain ⟨h1, h2, h3⟩ := hA mA hmA (by omega)
  obtain ⟨h4, h5, h6⟩ := hD m' hm (by omega)
  exact ⟨by omega, by omega, logBelow_bind (logBelow_mono (by omega) h3) h6⟩

/-- Sequential composition at a total counter `c`. -/
theorem disc_bindT {n e1 e2 : ℕ} {c : α → ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : Disc k G n e1 (fun a => some (c a)) A) (hf : Disc k G (c (A.run G)) e2 cB (f (A.run G))) :
    Disc k G n (e1 + e2) cB (A.bind f) :=
  disc_bind hA fun _ _ => ⟨_, rfl, hf⟩

/-- Exact sequential composition at a total counter `c`. -/
theorem discX_bindT {n d1 d2 : ℕ} {c : α → ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : DiscX k G n d1 (fun a => some (c a)) A) (hf : DiscX k G (c (A.run G)) d2 cB (f (A.run G))) :
    DiscX k G n (d1 + d2) cB (A.bind f) :=
  discX_bind hA fun _ _ => ⟨_, rfl, hf⟩

/-- **A prefix with no counter effect** (all its queries below every counter: trees, other keys). -/
theorem disc_bind_free {n e : ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : ∀ m, LogBelow k m G A) (hf : Disc k G n e cB (f (A.run G))) : Disc k G n e cB (A.bind f) := by
  intro m' hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  obtain ⟨h4, h5, h6⟩ := hf m' hm (by omega)
  exact ⟨h4, by omega, logBelow_bind (hA m') h6⟩

theorem discX_bind_free {n d : ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : ∀ m, LogBelow k m G A) (hf : DiscX k G n d cB (f (A.run G))) : DiscX k G n d cB (A.bind f) := by
  intro m' hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  obtain ⟨h4, h5, h6⟩ := hf m' hm (by omega)
  exact ⟨h4, by omega, logBelow_bind (hA m') h6⟩

/-- **A fork**: `A` from `n` (exact advance `d`, its result read but its transcript dropped), then `f` from the SAME
`n`, advancing at least `e ≥ d`. -/
theorem disc_fork {n d e : ℕ} {c : α → ℕ} {cB : β → Option ℕ} {A : OC (QB L) Dig α} {f : α → OC (QB L) Dig β}
    (hA : DiscX k G n d (fun a => some (c a)) A) (hf : Disc k G n e cB (f (A.run G))) (hd : d ≤ e) :
    Disc k G n e cB (A.bind f) := by
  intro m' hm hw
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  obtain ⟨h1, h2, h3⟩ := hA _ rfl (by omega)
  obtain ⟨h4, h5, h6⟩ := hf m' hm (by omega)
  exact ⟨h4, by omega, logBelow_bind (logBelow_mono (by omega) h3) h6⟩

theorem disc_obind {n e1 e2 : ℕ} {cA : α → ℕ} {cB : β → ℕ} {A : OC (QB L) Dig (Option α)}
    {f : α → OC (QB L) Dig (Option β)} (hA : Disc k G n e1 (oC cA) A)
    (hf : ∀ a, A.run G = some a → Disc k G (cA a) e2 (oC cB) (f a)) : Disc k G n (e1 + e2) (oC cB) (obind A f) := by
  unfold obind
  refine disc_bind hA fun m' hm' => ?_
  revert hm'
  cases hr : A.run G with
  | none => intro hm'; cases hm'
  | some a => intro _; exact ⟨cA a, rfl, hf a hr⟩

theorem disc_ebind {n e1 e2 : ℕ} {cA : α → ℕ} {cB : β → ℕ} {A : OC (QB L) Dig (Except ε α)}
    {f : α → OC (QB L) Dig (Except ε β)} (hA : Disc k G n e1 (eC cA) A)
    (hf : ∀ a, A.run G = .ok a → Disc k G (cA a) e2 (eC cB) (f a)) : Disc k G n (e1 + e2) (eC cB) (ebind A f) := by
  unfold ebind
  refine disc_bind hA fun m' hm' => ?_
  revert hm'
  cases hr : A.run G with
  | error x => intro hm'; cases hm'
  | ok a => intro _; exact ⟨cA a, rfl, hf a hr⟩

theorem discX_ebind {n d1 d2 : ℕ} {cA : α → ℕ} {cB : β → ℕ} {A : OC (QB L) Dig (Except ε α)}
    {f : α → OC (QB L) Dig (Except ε β)} (hA : DiscX k G n d1 (eC cA) A)
    (hf : ∀ a, A.run G = .ok a → DiscX k G (cA a) d2 (eC cB) (f a)) : DiscX k G n (d1 + d2) (eC cB) (ebind A f) := by
  unfold ebind
  refine discX_bind hA fun m' hm' => ?_
  revert hm'
  cases hr : A.run G with
  | error x => intro hm'; cases hm'
  | ok a => intro _; exact ⟨cA a, rfl, hf a hr⟩

/-- **A fork with an accepted result**: `A` from `n` (exact advance `d` on acceptance), then `f a` from the SAME `n`,
advancing at least `e ≥ d`. -/
theorem disc_ebind_fork {n d e : ℕ} {cA : α → ℕ} {cB : β → ℕ} {A : OC (QB L) Dig (Except ε α)}
    {f : α → OC (QB L) Dig (Except ε β)} (hA : DiscX k G n d (eC cA) A)
    (hf : ∀ a, A.run G = .ok a → Disc k G n e (eC cB) (f a)) (hd : d ≤ e) : Disc k G n e (eC cB) (ebind A f) := by
  intro m' hm hw
  unfold ebind at hm hw ⊢
  rw [OC.run_bind] at hm
  rw [OC.queries_bind, List.length_append] at hw ⊢
  revert hm hw
  cases hr : A.run G with
  | error x => intro hm; cases hm
  | ok a =>
    intro hm hw
    dsimp only at hm hw ⊢
    obtain ⟨h1, h2, h3⟩ := hA (cA a) (by rw [hr]; rfl) (by omega)
    obtain ⟨h4, h5, h6⟩ := hf a hr m' hm (by omega)
    refine ⟨h4, by omega, ?_⟩
    have h7 := logBelow_bind (f := fun e => match e with | .error x => .ret (.error x) | .ok a => f a)
      (logBelow_mono (show cA a ≤ m' by omega) h3)
    rw [hr] at h7
    exact h7 h6

/-- **The site form**: a disciplined computation from `n` whose result names counter `m` has its log below `m`. -/
theorem logBelow_of_disc {n e m : ℕ} {ctr : α → Option ℕ} {A : OC (QB L) Dig α} (h : Disc k G n e ctr A)
    (hm : ctr (A.run G) = some m) (hw : n + (OC.queries G A).length < 2 ^ 64) : LogBelow k m G A :=
  (h m hm hw).2.2

end Gen

/-! ## 2. The transcript primitives -/

section Prim

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

/-- **Every squeeze of a replay is a query** when squeezes fit. -/
theorem opSq_le_length : ∀ (t : Tr) (ops : List Op), opSq ops ≤ (OC.queries G (jOpsOC t ops)).length
  | t, [] => Nat.zero_le _
  | t, .absorb l x :: ops => by
    unfold jOpsOC
    split
    · rw [OC.queries_ask, List.length_cons]
      simp only [opSq]
      exact Nat.le_succ_of_le (opSq_le_length _ ops)
    · simp only [opSq]
      exact opSq_le_length _ ops
  | t, .squeeze :: ops => by
    unfold jOpsOC
    split
    · rw [OC.queries_ask, List.length_cons]
      simp only [opSq]
      exact Nat.succ_le_succ (opSq_le_length _ ops)
    · rename_i h
      exact absurd (by rw [squeezeMsg_length]; omega) h

/-- **A replay advances exactly its squeezes.** -/
theorem discX_jOpsOC (t : Tr) (ops : List Op) :
    DiscX k G t.counter.toNat (opSq ops) (fun t' : Tr => some t'.counter.toNat) (jOpsOC t ops) := by
  intro m hm hw
  have hle := opSq_le_length G h47 t ops
  have hw' : t.counter.toNat + opSq ops < 2 ^ 64 := by omega
  dsimp only at hm
  rw [jOpsOC_run] at hm
  have hm' := Option.some.inj hm
  subst hm'
  rw [runOps_counter_toNat (liftH G) t ops hw']
  exact ⟨rfl, hle, logBelow_jOpsOC G k t ops hw'⟩

/-- An absorb does not advance the counter. -/
theorem discX_jcAbOC (t : Tr) (l x : List UInt8) :
    DiscX k G t.counter.toNat 0 (fun t' : Tr => some t'.counter.toNat) (jcAbOC t l x) := by
  unfold jcAbOC
  exact discX_jOpsOC G k h47 t _

theorem jcSqOC_length (t : Tr) : (OC.queries G (jcSqOC (L := L) t)).length = 1 := by
  unfold jcSqOC
  split
  · rw [OC.queries_ask]
    rfl
  · rename_i h
    exact absurd (by rw [squeezeMsg_length]; omega) h

/-- **A squeeze advances exactly one.** -/
theorem discX_jcSqOC (t : Tr) :
    DiscX k G t.counter.toNat 1 (fun r : Dig × Tr => some r.2.counter.toNat) (jcSqOC t) := by
  intro m hm hw
  rw [jcSqOC_length G h47 t] at hw ⊢
  dsimp only at hm
  rw [jcSqOC_run] at hm
  have hm' := Option.some.inj hm
  subst hm'
  have hc := jcSq_counter_toNat (liftH G) t hw
  rw [hc]
  exact ⟨rfl, le_refl _, logBelow_jcSqOC G k t⟩

/-- **`n` challenges advance exactly `n`.** -/
theorem discX_jcChVecOC : ∀ (t : Tr) (n : ℕ),
    DiscX k G t.counter.toNat n (fun r : List Fp2 × Tr => some r.2.counter.toNat) (jcChVecOC t n)
  | t, 0 => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | t, n + 1 => by
    unfold jcChVecOC
    refine discX_d_eq (by omega : 1 + (n + 0) = n + 1) (discX_bindT (discX_jcSqOC G k h47 t) ?_)
    exact discX_bindT (discX_jcChVecOC _ n) (discX_ret _ fun _ hm => (Option.some.inj hm).symm)

end Prim

section Idx

variable {L : ℕ}

variable (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)
include h47

/-- **The index loop advances exactly `idxSq`.** -/
theorem discX_jcIdxLoopOC (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    DiscX k G t.counter.toNat (idxSq fuel rem) (fun r : List ℕ × Tr => some r.2.counter.toNat)
      (jcIdxLoopOC bound fuel t rem acc)
  | 0, t, rem, acc => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | fuel + 1, t, rem, acc => by
    unfold jcIdxLoopOC
    by_cases h0 : rem = 0
    · simp only [h0, ↓reduceIte, idxSq]
      exact discX_ret _ fun _ hm => (Option.some.inj hm).symm
    · by_cases h4 : rem ≤ 4
      · simp only [h0, h4, ↓reduceIte, idxSq]
        refine discX_d_eq (by omega : 1 + 0 = 1) (discX_bindT (discX_jcSqOC G k h47 t) ?_)
        exact discX_ret _ fun _ hm => (Option.some.inj hm).symm
      · simp only [h0, h4, ↓reduceIte, idxSq]
        exact discX_d_eq (by omega) (discX_bindT (discX_jcSqOC G k h47 t) (discX_jcIdxLoopOC bound fuel _ (rem - 4) _))

/-- **`challenge_indices` advances exactly `idxSq n n`** when it accepts. -/
theorem discX_jcChIdxOC (t : Tr) (n bound : ℕ) :
    DiscX k G t.counter.toNat (idxSq n n) (oC fun r : List ℕ × Tr => r.2.counter.toNat) (jcChIdxOC t n bound) := by
  unfold jcChIdxOC
  split
  · refine discX_d_eq (by omega : idxSq n n + 0 = idxSq n n) (discX_bindT (discX_jcIdxLoopOC G k h47 bound n t n []) ?_)
    exact discX_ret _ fun _ hm => (Option.some.inj hm).symm
  · intro m hm
    cases hm

end Idx

/-! ## 3. From a replay representation -/

section Rep

variable {L : ℕ} {α β : Type} (G : QB L → Dig) (k : Option Dig)

theorem queries_eq_of_log {x : OC (QB L) Dig α} {y : OC (QB L) Dig β} (h : (x.runLog G).2 = (y.runLog G).2) :
    OC.queries G x = OC.queries G y := by
  unfold OC.queries
  rw [h]

theorem logBelow_of_queries_eq {n : ℕ} {x : OC (QB L) Dig α} {y : OC (QB L) Dig β}
    (h : OC.queries G x = OC.queries G y) (hy : LogBelow k n G y) : LogBelow k n G x := by
  unfold LogBelow
  rw [h]
  exact hy

variable (h47 : 47 ≤ L)
include h47

/-- **A replay representation gives exact discipline**: a computation whose accepted runs replay `ops` from `t`
(`SrcSkip.RepP`) advances exactly `opSq ops` on them. -/
theorem discX_of_repP {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (h : RepP G x t ops ok out) (ctr : α → Option ℕ)
    (hc : ∀ m, ctr (x.run G) = some m → ok (x.run G) ∧ m = (out (x.run G)).counter.toNat) :
    DiscX k G t.counter.toNat (opSq ops) ctr x := by
  intro m hm hw
  obtain ⟨hok, rfl⟩ := hc m hm
  obtain ⟨hl, ho⟩ := h.full hok
  have hq := queries_eq_of_log G hl
  rw [hq] at hw ⊢
  have hle := opSq_le_length G h47 t ops
  have hw' : t.counter.toNat + opSq ops < 2 ^ 64 := by omega
  rw [ho, jOpsOC_run, runOps_counter_toNat (liftH G) t ops hw']
  exact ⟨rfl, hle, logBelow_of_queries_eq G k hq (logBelow_jOpsOC G k t ops hw')⟩

/-- **A key-filtered replay representation gives exact discipline** under a key of the filter (`TailKs.RepPK`: the
log's entries under keys of `Ks` replay `ops` from `t`; the other entries are under other keys). -/
theorem discX_of_repPK (Ks : Option Dig → Prop) [DecidablePred Ks] (hk : Ks k) {x : OC (QB L) Dig α} {t : Tr}
    {ops : List Op} {ok : α → Prop} {out : α → Tr} (h : RepPK Ks G x t ops ok out) (ctr : α → Option ℕ)
    (hc : ∀ m, ctr (x.run G) = some m → ok (x.run G) ∧ m = (out (x.run G)).counter.toNat) :
    DiscX k G t.counter.toNat (opSq ops) ctr x := by
  intro m hm hw
  obtain ⟨hok, rfl⟩ := hc m hm
  obtain ⟨hl, ho⟩ := h.full hok
  have hsub : OC.queries G (jOpsOC t ops) = ((x.runLog G).2.filter (fun e => decide (Ks e.1.1))).map Prod.fst := by
    unfold OC.queries
    rw [← hl]
    rfl
  have hlen : (OC.queries G (jOpsOC t ops)).length ≤ (OC.queries G x).length := by
    rw [hsub, List.length_map]
    unfold OC.queries
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hle := opSq_le_length G h47 t ops
  have hw' : t.counter.toNat + opSq ops < 2 ^ 64 := by omega
  rw [ho, jOpsOC_run, runOps_counter_toNat (liftH G) t ops hw']
  refine ⟨rfl, le_trans hle hlen, fun q hq => ?_⟩
  by_cases hK : Ks q.1
  · refine logBelow_jOpsOC G k t ops hw' q ?_
    rw [hsub]
    unfold OC.queries at hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using hK⟩, rfl⟩
  · exact sqBelow_key_ne fun he => hK (he ▸ hk)

end Rep

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a start transcript; premise: it is the toy start (counter `0`, no key); conclusion: two
challenges from it advance exactly `2` under its key at the oracle `0`, and (failure control) they do NOT advance at
least `3`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = toyT
  honestAccepts t :=
    DiscX (L := 64) t.key (fun _ => zeroDig) t.counter.toNat 2 (fun r : List Fp2 × Tr => some r.2.counter.toNat)
      (jcChVecOC t 2) ∧
    ¬ Disc (L := 64) t.key (fun _ => zeroDig) t.counter.toNat 3 (fun r : List Fp2 × Tr => some r.2.counter.toNat)
      (jcChVecOC t 2)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hx := discX_jcChVecOC (L := 64) (fun _ => zeroDig) toyT.key (by omega) toyT 2
  refine ⟨toyT, rfl, hx, fun h => ?_⟩
  have hl := OC.length_queries_le (fun _ : QB 64 => zeroDig) (jcChVecOC (L := 64) toyT 2) 2 (jcChVecOC_bounded toyT 2)
  have h0 : toyT.counter.toNat = 0 := rfl
  obtain ⟨h1, -, -⟩ := h _ rfl (by omega)
  obtain ⟨h2, -, -⟩ := hx _ rfl (by omega)
  omega

end ZK60.Lib.SegmentRun.JHonest.FreshStepJ
