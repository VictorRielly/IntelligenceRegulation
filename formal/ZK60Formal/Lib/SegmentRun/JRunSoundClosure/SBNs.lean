/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-anc1, item 1 of session 20: **the census replay's no-step
property** (`SBXz.hLaterJ_ASLZ`'s `hpos`, first disjunct) at the census forest keyed by the joint key.

The census window's forest is `forestC kJ hLJ` (`ForestJ.forestJ` with the single root `(some kJ, startMsg
jointOpening)` and transcript keys `KsC kJ := (· = some kJ)`: the census chain's items are all `std (some kJ) _`).
Under it, a query whose key is not `some kJ` is no link (`ForestJ.forestJ_chgF_zero`), so the census replay
`SBRb.RbC PreOC kJ J b` is uncharged at every position when:

* every query of the run's replay `PreOC b` and its output transcript are under keys other than `some kJ` (the named
  inputs `hPreK`, `hPreT`: facts of `PreOC`'s queries, to be discharged at S by the reduction lane's key clause);
* the outer bind and its draws ask only under the outer transcript's key (`jOpsOC_keyC`, `jcDrawFieldsOC_keys`);
* the child's start query is no link, and its eight header absorbs trace back (under no collision) to the census root
  through at most seven items (**`CAt`**, **`traceBackF_len`**), before the window start `n0 ≥ 8` (`chgF_zero_hdr`).

Generic pieces: `CAt` (a logged chain of `n` steps from a root), `cAt_mono`, **`traceBackF_len`** (the trace-back of its
last digest is nothing or that root with `n` items), `PosZ` (every position of a log segment is charged `0`),
`posZ_cons`, `posZ_append`, the triple `PZ` (`pz_ret`, `pz_bind`, `pz_ask`, `pz_mono`).
At the census forest: `KsC`, `stC`, **`forestC`**, `itAbsK`, `ldecC_abs`, `pz_keys`, `pz_new`, **`pz_hdr`**,
**`pz_bindJoint`**, **`pz_RbC`**, and **`hposC`** (`hLaterJ_ASLZ`'s `hpos` at `Rb := RbC PreOC kJ J`).

No premise carries a conclusion (`hPreK`, `hPreT` are facts of the replay's own queries and output; `hfitC` is a length
fact of the eight header operations; `hin` is the window's range). No probability bound; the constant is unchanged.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 2^20`, the census root's start query logged gives a chain of
zero steps (`CAt .. 0`) at every oracle; failure control: the empty log gives none.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRz
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRb
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtRd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins eF chgF chgF_of_ldec_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF ldecF ldecF_link forestJ forestJ_chgF_zero)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRz (chgF_zero_of_trace)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChgJ (RepAt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (noColl_eq)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (R_J bindJointOC jointChildOps jointChildOps_length
  jointOpening_start_noLink)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldOC jcDrawFieldsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOGuard)
open scoped ENNReal

/-! ## 1. Logged chains and their trace-back (generic) -/

section Gen

variable {W ι It Q D α : Type} [DecidableEq Q] [DecidableEq D]

/-- **`d` ends a logged chain of `n` steps from root `c`**: a logged start of `c` answered `d` (`n = 0`), or a logged
link from a digest that ends a logged chain of `n - 1` steps, answered `d`. -/
def CAt (C : ChainEncF ι It Q D) (H : Q → D) (P : List (Q × D)) (c : ι) : ℕ → D → Prop
  | 0, d => ∃ s0, s0 ∈ P.map Prod.fst ∧ C.startOf s0 = some c ∧ H s0 = d
  | n + 1, d => ∃ y, y ∈ P.map Prod.fst ∧ ∃ d' it, C.ldec y = some (d', it) ∧ CAt C H P c n d' ∧ H y = d

/-- A logged chain stays one in a longer log. -/
theorem cAt_mono (C : ChainEncF ι It Q D) (H : Q → D) {P P' : List (Q × D)}
    (hP : ∀ z ∈ P.map Prod.fst, z ∈ P'.map Prod.fst) (c : ι) :
    ∀ n d, CAt C H P c n d → CAt C H P' c n d
  | 0, _, ⟨s0, hs, h1, h2⟩ => ⟨s0, hP _ hs, h1, h2⟩
  | n + 1, _, ⟨y, hy, d', it, h1, h2, h3⟩ => ⟨y, hP _ hy, d', it, h1, cAt_mono C H hP c n d' h2, h3⟩

/-- A link is no start. -/
theorem startOf_none_of_ldec (C : ChainEncF ι It Q D) {y : Q} {p : D × It} (h : C.ldec y = some p) :
    C.startOf y = none := by
  cases hs : C.startOf y with
  | none => rfl
  | some c =>
    have he := C.start_of_startOf y c hs
    rw [← he, C.ldec_start] at h
    cases h

/-- **THE TRACE-BACK OF A LOGGED CHAIN'S END**: under no collision in a log answered by `H`, it is nothing, or the
chain's root with exactly `n` items. -/
theorem traceBackF_len (C : ChainEncF ι It Q D) (H : Q → D) {P : List (Q × D)} (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : NoCollL P) (c : ι) :
    ∀ n d, CAt C H P c n d → ∀ f, C.traceBackF P f d = none
      ∨ ∃ τ, C.traceBackF P f d = some (c, τ) ∧ τ.length = n
  | 0, d, ⟨s0, hs, hst, hd⟩, f => by
    rcases f with _ | f
    · exact Or.inl rfl
    · rcases hf : findPre P d with _ | y
      · left
        simp only [ChainEncF.traceBackF, hf]
      · obtain ⟨e, he, rfl, he2⟩ := findPre_some hf
        have hy : e.1 = s0 := noColl_eq H hP hnc he hs (he2.trans hd.symm)
        right
        refine ⟨[], ?_, rfl⟩
        simp only [ChainEncF.traceBackF, hf, hy, hst]
  | n + 1, d, ⟨y, hy, d', it, hld, hc, hd⟩, f => by
    rcases f with _ | f
    · exact Or.inl rfl
    · rcases hf : findPre P d with _ | y'
      · left
        simp only [ChainEncF.traceBackF, hf]
      · obtain ⟨e, he, rfl, he2⟩ := findPre_some hf
        have hy' : e.1 = y := noColl_eq H hP hnc he hy (he2.trans hd.symm)
        have hs := startOf_none_of_ldec C hld
        rcases traceBackF_len C H hP hnc c n d' hc f with h | ⟨τ, hτ, hl⟩
        · left
          simp only [ChainEncF.traceBackF, hf, hy', hs, hld, h, Option.map_none]
        · right
          refine ⟨τ ++ [(it, d)], ?_, by simp [hl]⟩
          simp only [ChainEncF.traceBackF, hf, hy', hs, hld, hτ, Option.map_some]

variable [Fintype W]

/-- **A step from the end of a logged chain shorter than the window start is uncharged.** -/
theorem chgF_zero_hdr (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (H : Q → D) (P : List (Q × D))
    (hP : ∀ e ∈ P, e.2 = H e.1) (c : ι) (n n0 : ℕ) (hn : n < n0)
    (hin : ∀ w its, Wd.inW w its → n0 ≤ its.length) (y : Q) (d : D) (it : It) (hy : C.ldec y = some (d, it))
    (hc : CAt C H P c n d) : chgF C Wd ℓ P y = 0 := by
  refine chgF_zero_of_trace C Wd ℓ P y ?_
  by_cases hnc : NoCollL P
  · refine Or.inr (Or.inr (Or.inr ⟨(d, it), hy, ?_⟩))
    rcases traceBackF_len C H hP hnc c n d hc (ℓ + 1) with h | ⟨τ, hτ, hl⟩
    · exact Or.inl h
    · refine Or.inr ⟨(c, τ), hτ, ?_⟩
      unfold eF
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [if_neg]
      rintro ⟨-, hw⟩
      have h0 := hin w _ hw
      simp only [List.length_map, hl] at h0
      omega
  · exact Or.inr (Or.inl hnc)

/-- **Every position of a log segment is uncharged** (`LV` logged after `pre`). -/
def PosZ (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ) (pre LV : List (Q × D)) : Prop :=
  ∀ t e, LV[t]? = some e → chgF C Wd ℓ (pre ++ LV.take t) e.1 = 0

variable (C : ChainEncF ι It Q D) (Wd : Wins W ι It Q D α) (ℓ : ℕ)

theorem posZ_nil (pre : List (Q × D)) : PosZ C Wd ℓ pre [] := fun t e h => by simp at h

theorem posZ_cons {pre : List (Q × D)} {e : Q × D} {rest : List (Q × D)} (h0 : chgF C Wd ℓ pre e.1 = 0)
    (hr : PosZ C Wd ℓ (pre ++ [e]) rest) : PosZ C Wd ℓ pre (e :: rest) := by
  intro t e' h
  rcases t with _ | t
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simpa using h0
  · simp only [List.getElem?_cons_succ] at h
    have h1 := hr t e' h
    simpa [List.take_succ_cons, List.append_assoc] using h1

theorem posZ_append {pre a b : List (Q × D)} (ha : PosZ C Wd ℓ pre a) (hb : PosZ C Wd ℓ (pre ++ a) b) :
    PosZ C Wd ℓ pre (a ++ b) := by
  intro t e h
  by_cases hta : t < a.length
  · rw [List.getElem?_append_left hta] at h
    rw [List.take_append_of_le_length hta.le]
    exact ha t e h
  · push_neg at hta
    rw [List.getElem?_append_right hta] at h
    rw [List.take_append, List.take_of_length_le hta, ← List.append_assoc]
    exact hb _ e h

/-- **The triple**: from every log `pre` answered by `H` and meeting `Pre`, every position of the computation's log is
uncharged, and `Post` holds of the longer log and the value. -/
def PZ (H : Q → D) {β : Type} (Pre : List (Q × D) → Prop) (x : OC Q D β) (Post : List (Q × D) → β → Prop) :
    Prop :=
  ∀ pre, (∀ e ∈ pre, e.2 = H e.1) → Pre pre → PosZ C Wd ℓ pre (x.runLog H).2 ∧ Post (pre ++ (x.runLog H).2) (x.run H)

variable {C Wd ℓ} {H : Q → D}

theorem pz_ret {β : Type} {Pre : List (Q × D) → Prop} {Post : List (Q × D) → β → Prop} (a : β)
    (h : ∀ lg, Pre lg → Post lg a) : PZ C Wd ℓ H Pre (OC.ret a) Post := by
  intro pre _ hp
  refine ⟨posZ_nil C Wd ℓ pre, ?_⟩
  simpa [OC.runLog, OC.run] using h pre hp

theorem pz_bind {β γ : Type} {Pre : List (Q × D) → Prop} {Mid : List (Q × D) → β → Prop}
    {Post : List (Q × D) → γ → Prop} {x : OC Q D β} {f : β → OC Q D γ} (hx : PZ C Wd ℓ H Pre x Mid)
    (hf : ∀ a, PZ C Wd ℓ H (fun lg => Mid lg a) (f a) Post) : PZ C Wd ℓ H Pre (x.bind f) Post := by
  intro pre hpa hp
  obtain ⟨h1, h2⟩ := hx pre hpa hp
  have hpa' : ∀ e ∈ pre ++ (x.runLog H).2, e.2 = H e.1 := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hpa e h
    · exact OC.runLog_answer H x e h
  obtain ⟨h3, h4⟩ := hf (x.run H) _ hpa' h2
  rw [OC.runLog_bind, OC.run_bind]
  exact ⟨posZ_append C Wd ℓ h1 h3, by rw [← List.append_assoc]; exact h4⟩

theorem pz_mono {β : Type} {Pre Pre' : List (Q × D) → Prop} {Post Post' : List (Q × D) → β → Prop} {x : OC Q D β}
    (h : PZ C Wd ℓ H Pre x Post) (hpre : ∀ lg, Pre' lg → Pre lg) (hpost : ∀ lg a, Post lg a → Post' lg a) :
    PZ C Wd ℓ H Pre' x Post' := by
  intro pre hpa hp
  obtain ⟨h1, h2⟩ := h pre hpa (hpre pre hp)
  exact ⟨h1, hpost _ _ h2⟩

theorem pz_ask {β : Type} {Pre : List (Q × D) → Prop} {Post : List (Q × D) → β → Prop} (q : Q) (k : D → OC Q D β)
    (hq : ∀ lg, (∀ e ∈ lg, e.2 = H e.1) → Pre lg → chgF C Wd ℓ lg q = 0)
    (hk : PZ C Wd ℓ H (fun lg => ∃ lg0, Pre lg0 ∧ lg = lg0 ++ [(q, H q)]) (k (H q)) Post) :
    PZ C Wd ℓ H Pre (OC.ask q k) Post := by
  intro pre hpa hp
  have hpa' : ∀ e ∈ pre ++ [(q, H q)], e.2 = H e.1 := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hpa e h
    · rw [List.mem_singleton] at h
      rw [h]
  obtain ⟨h1, h2⟩ := hk (pre ++ [(q, H q)]) hpa' ⟨pre, hp, rfl⟩
  simp only [OC.runLog, OC.run]
  refine ⟨posZ_cons C Wd ℓ (hq pre hpa hp) h1, ?_⟩
  have he : pre ++ (q, H q) :: ((k (H q)).runLog H).2 = pre ++ [(q, H q)] ++ ((k (H q)).runLog H).2 := by simp
  rw [he]
  exact h2

end Gen

/-! ## 2. The queries' keys of the outer bind and its draws -/

section Keys

variable {L : ℕ} (G : QB L → Dig)

/-- **The replay of operations asks only under its transcript's key.** -/
theorem jOpsOC_keyC : ∀ (t : Tr) (ops : List Op), ∀ e ∈ ((jOpsOC (L := L) t ops).runLog G).2, e.1.1 = t.key
  | t, [], e, he => by simp [jOpsOC, OC.runLog] at he
  | t, .absorb l x :: ops, e, he => by
    rw [jOpsOC] at he
    split_ifs at he with h
    · simp only [OC.runLog, List.mem_cons] at he
      rcases he with he | he
      · rw [he]
      · have h' := jOpsOC_keyC _ ops e he
        exact h'
    · have h' := jOpsOC_keyC _ ops e he
      exact h'
  | t, .squeeze :: ops, e, he => by
    rw [jOpsOC] at he
    split_ifs at he with h
    · simp only [OC.runLog, List.mem_cons] at he
      rcases he with he | he
      · rw [he]
      · have h' := jOpsOC_keyC _ ops e he
        exact h'
    · have h' := jOpsOC_keyC _ ops e he
      exact h'

/-- **The replay of operations keeps the transcript's key.** -/
theorem jOpsOC_runKey : ∀ (t : Tr) (ops : List Op), ((jOpsOC (L := L) t ops).run G).key = t.key
  | t, [] => rfl
  | t, .absorb l x :: ops => by
    rw [jOpsOC]
    split_ifs with h
    · exact jOpsOC_runKey _ ops
    · exact jOpsOC_runKey _ ops
  | t, .squeeze :: ops => by
    rw [jOpsOC]
    split_ifs with h
    · exact jOpsOC_runKey _ ops
    · exact jOpsOC_runKey _ ops

/-- One squeeze asks under the transcript's key and keeps it. -/
theorem jcSqOC_keys (t : Tr) : (∀ e ∈ ((jcSqOC (L := L) t).runLog G).2, e.1.1 = t.key)
    ∧ ((jcSqOC (L := L) t).run G).2.key = t.key := by
  unfold jcSqOC
  split_ifs with h
  · refine ⟨fun e he => ?_, rfl⟩
    simp only [OC.runLog, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]
  · exact ⟨fun e he => by simp [OC.runLog] at he, rfl⟩

/-- One draw asks under the transcript's key and keeps it. -/
theorem jcDrawFieldOC_keys (t : Tr) (z : Bool) :
    (∀ e ∈ ((jcDrawFieldOC (L := L) t z).runLog G).2, e.1.1 = t.key)
    ∧ ∀ x, (jcDrawFieldOC (L := L) t z).run G = some x → x.2.key = t.key := by
  obtain ⟨h1, h2⟩ := jcSqOC_keys G t
  unfold jcDrawFieldOC
  rw [OC.runLog_bind, OC.run_bind]
  refine ⟨fun e he => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact h1 e h
    · simp [OC.runLog] at h
  · simp only [OC.run] at hx
    split_ifs at hx
    cases hx
    exact h2

/-- **The draws ask only under the transcript's key.** -/
theorem jcDrawFieldsOC_keys : ∀ (t : Tr) (n : ℕ) (z : Bool),
    ∀ e ∈ ((jcDrawFieldsOC (L := L) t n z).runLog G).2, e.1.1 = t.key
  | t, 0, z, e, he => by simp [jcDrawFieldsOC, OC.runLog] at he
  | t, n + 1, z, e, he => by
    obtain ⟨h1, h2⟩ := jcDrawFieldOC_keys G t z
    rw [jcDrawFieldsOC, OC.runLog_bind] at he
    rcases List.mem_append.mp he with h | h
    · exact h1 e h
    · rcases hr : (jcDrawFieldOC (L := L) t z).run G with _ | ⟨w, t'⟩
      · rw [hr] at h
        simp [OC.runLog] at h
      · rw [hr] at h
        rw [OC.runLog_bind] at h
        rcases List.mem_append.mp h with h' | h'
        · exact (jcDrawFieldsOC_keys t' n z e h').trans (h2 _ hr)
        · simp [OC.runLog] at h'

end Keys

/-! ## 3. The census forest and the census replay's no-step property -/

section Forest

variable {L : ℕ}

/-- The census forest's transcript keys: the joint key only. -/
def KsC (kJ : Dig) : Option Dig → Prop := fun k => k = some kJ

instance (kJ : Dig) : DecidablePred (KsC kJ) := fun k => inferInstanceAs (Decidable (k = some kJ))

/-- The census root's start query. -/
def stC (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L) : Unit → QB L :=
  fun _ => (some kJ, ⟨startMsg (ascii jointOpening), hLJ⟩)

theorem stC_inj (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L) :
    Function.Injective (stC kJ hLJ) := fun _ _ _ => rfl

/-- **THE CENSUS FOREST**: one root (the joint opening under `kJ`), links under the joint key only. -/
noncomputable abbrev forestC (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L) :
    ChainEncF Unit (ItF R_J (KsC kJ) L) (QB L) Dig :=
  forestJ R_J (KsC kJ) L (stC kJ hLJ) (stC_inj kJ hLJ) (fun _ => jointOpening_start_noLink)

theorem absMsgLen (s : Dig) (l x : List UInt8) : (absorbMsg s l x).length = 48 + l.length + x.length := by
  have h := TItem.msg_length s (TItem.absorb l x)
  simpa only [TItem.msg, TItem.len] using h

/-- An absorb item under the joint key. -/
def itAbsK (kJ : Dig) (l x : List UInt8) (hL64 : L < 2 ^ 64) (hfit : 48 + l.length + x.length ≤ L) :
    ItF R_J (KsC kJ) L :=
  ⟨⟨NIt.std (some kJ) (TItem.absorb l x), ⟨⟨by omega, by omega⟩, hfit, fun h => by simp [rekeyShaped, R_J] at h⟩⟩,
    rfl⟩

theorem ldecC_abs (kJ s : Dig) (l x : List UInt8) (hL64 : L < 2 ^ 64) (hfit : 48 + l.length + x.length ≤ L)
    (h : (absorbMsg s l x).length ≤ L) :
    ldecF R_J (KsC kJ) L (some kJ, ⟨absorbMsg s l x, h⟩) = some (s, itAbsK kJ l x hL64 hfit) :=
  ldecF_link R_J (KsC kJ) L s (itAbsK kJ l x hL64 hfit)

variable {kJ : Dig} {hLJ : (startMsg (ascii jointOpening)).length ≤ L} {W α : Type} [Fintype W]
  (Wd : Wins W Unit (ItF R_J (KsC kJ) L) (QB L) Dig α) (ℓ : ℕ) (G : QB L → Dig)

/-- **A computation asking only under keys other than `some kJ` is uncharged** (no link of the census forest). -/
theorem pz_keys {β : Type} (F : List (QB L × Dig) → Prop) (x : OC (QB L) Dig β)
    (hk : ∀ e ∈ (x.runLog G).2, e.1.1 ≠ some kJ) (Qr : β → Prop) (hq : Qr (x.run G)) :
    PZ (forestC kJ hLJ) Wd ℓ G F x (fun _ a => Qr a) := by
  intro pre _ _
  refine ⟨fun t e h => forestJ_chgF_zero Wd ℓ _ _ (hk e (List.mem_of_getElem? h)), hq⟩

/-- **The child's start query** is no link; it starts a logged chain of zero steps. -/
theorem pz_new :
    PZ (forestC kJ hLJ) Wd ℓ G (fun _ => True) (jcNewOC (L := L) (ascii jointOpening) (some kJ))
      (fun lg ch0 => ch0.key = some kJ ∧ CAt (forestC kJ hLJ) G lg () 0 ch0.state) := by
  unfold jcNewOC
  rw [dif_pos hLJ]
  refine pz_ask _ _ (fun lg _ _ => chgF_of_ldec_none _ Wd ℓ ((forestC kJ hLJ).ldec_start ())) ?_
  refine pz_ret _ (fun lg h => ?_)
  obtain ⟨lg0, -, rfl⟩ := h
  exact ⟨rfl, (some kJ, ⟨startMsg (ascii jointOpening), hLJ⟩), by simp, (forestC kJ hLJ).startOf_start (), rfl⟩

/-- **THE CHILD'S HEADER ABSORBS ARE UNCHARGED**: from a joint-keyed transcript ending a logged census chain of `n`
steps, absorbs that fit, as long as `n + |ops| ≤ n0` (the window starts at `n0`). -/
theorem pz_hdr (hL64 : L < 2 ^ 64) (n0 : ℕ) (hin : ∀ w its, Wd.inW w its → n0 ≤ its.length) :
    ∀ (ops : List Op) (t : Tr) (n : ℕ), t.key = some kJ →
      (∀ op ∈ ops, ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L) → n + ops.length ≤ n0 →
      PZ (forestC kJ hLJ) Wd ℓ G (fun lg => CAt (forestC kJ hLJ) G lg () n t.state) (jOpsOC t ops)
        (fun _ _ => True)
  | [], _, _, _, _, _ => pz_ret _ (fun _ _ => trivial)
  | op :: ops, t, n, hk, hops, hn => by
    obtain ⟨l, x, rfl, hfit⟩ := hops op List.mem_cons_self
    have h : (absorbMsg t.state l x).length ≤ L := by rw [absMsgLen]; exact hfit
    have hn' : n + 1 + ops.length ≤ n0 := by simp only [List.length_cons] at hn; omega
    rw [jOpsOC, dif_pos h]
    have hld : (forestC kJ hLJ).ldec (t.key, ⟨absorbMsg t.state l x, h⟩)
        = some (t.state, itAbsK kJ l x hL64 hfit) := by
      rw [hk]
      exact ldecC_abs kJ t.state l x hL64 hfit h
    refine pz_ask _ _ (fun lg hlg hc => chgF_zero_hdr _ Wd ℓ G lg hlg () n n0 (by omega) hin _ _ _ hld hc) ?_
    refine pz_mono (pz_hdr hL64 n0 hin ops { t with state := G (t.key, ⟨absorbMsg t.state l x, h⟩) } (n + 1) hk
      (fun op h' => hops op (List.mem_cons_of_mem _ h')) hn') ?_ (fun _ _ _ => trivial)
    rintro lg ⟨lg0, hc, rfl⟩
    refine ⟨_, by simp, t.state, _, hld, cAt_mono _ G (fun z hz => ?_) () n _ hc, rfl⟩
    rw [List.map_append]
    exact List.mem_append_left _ hz

/-- A guard on a computation whose triple holds. -/
theorem pz_guard {β : Type} (p : Prop) [Decidable p] {k : OC (QB L) Dig (Option β)}
    (hk : p → PZ (forestC kJ hLJ) Wd ℓ G (fun _ => True) k (fun _ _ => True)) :
    PZ (forestC kJ hLJ) Wd ℓ G (fun _ => True) (jcOGuard p k) (fun _ _ => True) := by
  unfold jcOGuard
  split_ifs with hp
  · exact hk hp
  · exact pz_ret _ (fun _ _ => trivial)

/-- **THE OUTER BIND IS UNCHARGED**: its absorbs and draws are under the outer key (not `some kJ`), the child's start
is no link, and its eight header absorbs end census chains of at most seven steps (window start `n0 ≥ 8`). -/
theorem pz_bindJoint (hL64 : L < 2 ^ 64) (n0 : ℕ) (hin : ∀ w its, Wd.inW w its → n0 ≤ its.length) (h8 : 8 ≤ n0)
    (J : JointGeo) (outer : Tr) (root : Dig) (sites : List SiteJ) (hko : outer.key ≠ some kJ)
    (hfitC : ∀ (key : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key J root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L) :
    PZ (forestC kJ hLJ) Wd ℓ G (fun _ => True) (bindJointOC (L := L) kJ J 54 outer root sites)
      (fun _ _ => True) := by
  unfold bindJointOC
  refine pz_guard Wd ℓ G _ (fun _ => ?_)
  cases hk : outer.key with
  | none => exact pz_ret _ (fun _ _ => trivial)
  | some key =>
    refine pz_guard Wd ℓ G _ (fun _ => pz_guard Wd ℓ G _ (fun _ => ?_))
    refine pz_bind (Mid := fun _ (t1 : Tr) => t1.key = outer.key)
      (pz_keys Wd ℓ G (fun _ => True) _ (fun e he => by rw [jOpsOC_keyC G _ _ e he]; exact hko)
        (fun t1 : Tr => t1.key = outer.key) (jOpsOC_runKey G _ _)) (fun t1 => ?_)
    refine pz_bind (Mid := fun _ _ => True) (fun pre hpa hp => ?_) (fun r => ?_)
    · exact pz_keys Wd ℓ G (fun _ => True) _ (fun e he => by
        rw [jcDrawFieldsOC_keys G _ _ _ e he, hp]; exact hko) (fun _ => True) trivial pre hpa trivial
    · rcases r with _ | ⟨ws, t2⟩
      · exact pz_ret _ (fun _ _ => trivial)
      · refine pz_bind (pz_new Wd ℓ G) (fun ch0 => ?_)
        by_cases hk0 : ch0.key = some kJ
        · refine pz_bind (pz_mono (pz_hdr Wd ℓ G hL64 n0 hin _ ch0 0 hk0 (hfitC key t2)
            (by rw [jointChildOps_length]; omega)) (fun lg h => h.2) (fun _ _ h => h)) (fun _ => ?_)
          exact pz_ret _ (fun _ _ => trivial)
        · intro pre _ hp
          exact absurd hp.1 hk0

/-- **THE CENSUS REPLAY IS UNCHARGED** (from the replay's key facts `hPreK`, `hPreT`). -/
theorem pz_RbC (hL64 : L < 2 ^ 64) (n0 : ℕ) (hin : ∀ w its, Wd.inW w its → n0 ≤ its.length) (h8 : 8 ≤ n0)
    {σ : Type} (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (J : JointGeo) (b : σ × List (List UInt8))
    (hPreK : ∀ e ∈ ((PreOC b).runLog G).2, e.1.1 ≠ some kJ)
    (hPreT : ∀ x, (PreOC b).run G = some x → x.1.key ≠ some kJ)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key J root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L) :
    PZ (forestC kJ hLJ) Wd ℓ G (fun _ => True) (RbC PreOC kJ J b) (fun _ _ => True) := by
  unfold RbC
  refine pz_bind (pz_keys Wd ℓ G (fun _ => True) _ hPreK (fun r => ∀ x, r = some x → x.1.key ≠ some kJ)
    (fun x hx => hPreT x hx)) (fun r => ?_)
  rcases r with _ | x
  · exact pz_ret _ (fun _ _ => trivial)
  · by_cases hx : x.1.key ≠ some kJ
    · exact pz_bind (pz_mono (pz_bindJoint Wd ℓ G hL64 n0 hin h8 J x.1 x.2.1 x.2.2.1 hx (fun key => hfitC key x.2.1))
        (fun _ _ => trivial) (fun _ _ h => h)) (fun _ => pz_ret _ (fun _ _ => trivial))
    · intro pre _ hp
      exact absurd (hp x rfl) hx

/-- **`SBXz.hLaterJ_ASLZ`'s `hpos` AT THE CENSUS REPLAY**: every position of `RbC PreOC kJ J (Ar.run G)` after the
prover's log is uncharged (the first disjunct), for every counted set and listed chains. -/
theorem hposC (hL64 : L < 2 ^ 64) (n0 : ℕ) (hin : ∀ w its, Wd.inW w its → n0 ≤ its.length) (h8 : 8 ≤ n0)
    {σ : Type} (PreOC : σ × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (J : JointGeo) {β' : Type} (Ar : OC (QB L) Dig β') (fb : β' → σ × List (List UInt8))
    (hPreK : ∀ b G, ∀ e ∈ ((PreOC b).runLog G).2, e.1.1 ≠ some kJ)
    (hPreT : ∀ b G x, (PreOC b).run G = some x → x.1.key ≠ some kJ)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key J root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    (S : ZK60.Sound.Steps (ItF R_J (KsC kJ) L)) (rep : (QB L → Dig) → List (Unit × List (ItF R_J (KsC kJ) L)))
    (X : (QB L → Dig) → Finset ℕ) :
    ∀ G t e, ((RbC PreOC kJ J (fb (Ar.run G))).runLog G).2[t]? = some e → chgF (forestC kJ hLJ) Wd ℓ
        ((Ar.runLog G).2 ++ ((RbC PreOC kJ J (fb (Ar.run G))).runLog G).2.take t) e.1 = 0
      ∨ t ∈ X G ∨ RepAt (forestC kJ hLJ) S G (rep G)
        ((Ar.runLog G).2 ++ ((RbC PreOC kJ J (fb (Ar.run G))).runLog G).2.take t) e.1 := by
  intro G t e he
  refine Or.inl ?_
  exact ((pz_RbC Wd ℓ G hL64 n0 hin h8 PreOC J (fb (Ar.run G)) (hPreK _ G) (hPreT _ G) hfitC)
    (Ar.runLog G).2 (OC.runLog_answer G Ar) trivial).1 t e he

end Forest

/-! ## Non-vacuity -/

section NonVac

theorem hLJ20 : (startMsg (ascii jointOpening)).length ≤ 2 ^ 20 := by decide +kernel

/-- Honest: at `L = 2^20`, the census root's start query logged ends a census chain of zero steps at every oracle;
control: the empty log ends none. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises kJ := (stC (L := 2 ^ 20) kJ hLJ20 ()).1 = some kJ
  honestAccepts kJ := ∀ G : QB (2 ^ 20) → Dig,
    CAt (forestC kJ hLJ20) G [(stC kJ hLJ20 (), G (stC kJ hLJ20 ()))] () 0 (G (stC kJ hLJ20 ()))
      ∧ ¬ CAt (forestC kJ hLJ20) G [] () 0 (G (stC kJ hLJ20 ()))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨zeroDig, rfl, fun G => ⟨⟨stC zeroDig hLJ20 (), by simp, (forestC zeroDig hLJ20).startOf_start (), rfl⟩, ?_⟩⟩
  rintro ⟨s0, hs, -, -⟩
  simp at hs

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs
