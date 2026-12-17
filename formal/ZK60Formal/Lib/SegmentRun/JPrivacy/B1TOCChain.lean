/-
Route (b1), D110: the prover's re-run of the later chain (`QLAuth.laterChainOC`: W2 → W3, W3 → W4, BASE), tagged as
re-queries of the prover's own suffix.

The prover builds the suffix first (`QLTowerP.proveSuffixOC`): each later rung re-runs its own `replayOC` and the BASE
line re-runs `verifyBaseOC`. Then it re-runs the whole tower verifier (`QLFirstW.towerVerifyOC`, `QLJoint.jointVerifyXOC`),
whose later chain asks the SAME three computations again. In the first (in-rung) re-run a replay's tail (`laterT3`, the
BAT draws) was a fresh point; in the chain re-run it is asked a second time, so the chain re-run adds NO fresh point. Here:

* the stopping bind of tagged programs: **`obindT t k`** (`bindC` with a count-independent continuation that stops on
  `none`), `toOC_obindT` (forgetting the tags gives `QLBase.obind`), `jcOBind_eq_obind`, `run_obindT`, `rlog_obindT`,
  **`honest_obindT`** (honesty on the path taken), `wf_obindT`; generic `bindC_count_irrel`, `toOC_bindC_const`,
  `wfc_mono`, `wfc_reaskL`;
* re-asking a computation already run as a twin: **`reaskOk_mono`** (a longer log keeps the named points) and
  **`reaskOk_again`** (the earlier twin's list, then its fresh tail at the positions `c, c + 1, …` where it was logged);
  `rlog_reaskL_nil_of_bounded` (a list as long as the budget leaves no fresh point on any oracle);
* **`laterChainT`** (the chain's twin: three `reaskL` twins joined by `obindT`, the later lists read from the values
  passed on), `toOC_laterChainT` (its untagged form IS `laterChainOC`, so run, log and budget are the chain's),
  **`honest_laterChainT`**, **`rlog_laterChainT_nil`** (lists as long as the budgets: no fresh point on any oracle).

Fixture: a two-query computation whose in-rung twin re-asked the first query and logged the second fresh at position 1;
re-asked again with the list `[0] ++ [1]` it is honest and adds no fresh point. Failure fixture: the tail named at
position `0` instead of `1` is not honest.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCReplay

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

open ZK60
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)

variable {Q D α β : Type}

/-! ## 1. Count-independent continuations and the stopping bind -/

/-- A continuation that ignores the count gives the same bind at every starting count. -/
theorem bindC_count_irrel : ∀ (t : TOC Q D α) (c c' : ℕ) (k : α → TOC Q D β),
    bindC t c (fun a _ => k a) = bindC t c' (fun a _ => k a)
  | ret _, _, _, _ => rfl
  | fresh q k', c, c', k => by
    show fresh q (fun d => bindC (k' d) (c + 1) (fun a _ => k a))
      = fresh q fun d => bindC (k' d) (c' + 1) (fun a _ => k a)
    congr 1
    funext d
    exact bindC_count_irrel (k' d) (c + 1) (c' + 1) k
  | again p q k', c, c', k => by
    show again p q (fun d => bindC (k' d) c (fun a _ => k a)) = again p q fun d => bindC (k' d) c' (fun a _ => k a)
    congr 1
    funext d
    exact bindC_count_irrel (k' d) c c' k

/-- **Forgetting the tags of a count-independent bind** gives the untagged bind. -/
theorem toOC_bindC_const : ∀ (t : TOC Q D α) (c : ℕ) (k : α → TOC Q D β),
    toOC (bindC t c fun a _ => k a) = (toOC t).bind fun a => toOC (k a)
  | ret _, _, _ => rfl
  | fresh q k', c, k => by
    show OC.ask q (fun d => toOC (bindC (k' d) (c + 1) fun a _ => k a))
      = OC.ask q fun d => (toOC (k' d)).bind fun a => toOC (k a)
    congr 1
    funext d
    exact toOC_bindC_const (k' d) (c + 1) k
  | again p q k', c, k => by
    show OC.ask q (fun d => toOC (bindC (k' d) c fun a _ => k a))
      = OC.ask q fun d => (toOC (k' d)).bind fun a => toOC (k a)
    congr 1
    funext d
    exact toOC_bindC_const (k' d) c k

/-- The stopping continuation of an optional result. -/
def oK (k : α → TOC Q D (Option β)) : Option α → TOC Q D (Option β)
  | none => ret none
  | some a => k a

/-- **The stopping bind of tagged programs**: on `none` stop with `none` (no further query). -/
def obindT (t : TOC Q D (Option α)) (k : α → TOC Q D (Option β)) : TOC Q D (Option β) :=
  bindC t 0 fun o _ => oK k o

theorem toOC_obindT (t : TOC Q D (Option α)) (k : α → TOC Q D (Option β)) :
    toOC (obindT t k) = obind (toOC t) fun a => toOC (k a) := by
  unfold obindT obind
  rw [toOC_bindC_const]
  congr 1
  funext o
  cases o <;> rfl

theorem run_obindT (H : Q → D) (t : TOC Q D (Option α)) (k : α → TOC Q D (Option β)) :
    (obindT t k).run H = (t.run H).bind fun a => (k a).run H := by
  unfold obindT
  rw [run_bindC]
  cases t.run H <;> rfl

theorem rlog_obindT (H : Q → D) (t : TOC Q D (Option α)) (k : α → TOC Q D (Option β)) :
    rlog H (obindT t k) = rlog H t ++ ((t.run H).map fun a => rlog H (k a)).getD [] := by
  unfold obindT
  rw [rlog_bindC]
  cases t.run H <;> rfl

/-- **Honesty of a stopping bind** on the path taken. -/
theorem honest_obindT [Inhabited Q] (H : Q → D) (t : TOC Q D (Option α)) (k : α → TOC Q D (Option β))
    (log : List Q) :
    Honest H (obindT t k) log ↔
      Honest H t log ∧ ∀ a, t.run H = some a → Honest H (k a) (log ++ rlog H t) := by
  unfold obindT
  rw [honest_bindC]
  cases t.run H with
  | none => simp [oK, Honest]
  | some a => simp [oK]

/-- Well-formedness conditions are monotone. -/
theorem wfc_mono {P P' : α → ℕ → Prop} (hP : ∀ a m, P a m → P' a m) :
    ∀ (t : TOC Q D α) (n : ℕ), WFC P t n → WFC P' t n
  | ret a, n, h => hP a n h
  | fresh _ k, n, h => fun d => wfc_mono hP (k d) (n + 1) (h d)
  | again _ _ k, n, h => ⟨h.1, fun d => wfc_mono hP (k d) n (h.2 d)⟩

theorem wf_obindT (t : TOC Q D (Option α)) (k : α → TOC Q D (Option β)) (n : ℕ)
    (h : WFC (fun o m => ∀ a, o = some a → WF (k a) m) t n) : WF (obindT t k) n := by
  unfold obindT
  rw [bindC_count_irrel t 0 n (oK k)]
  refine wf_bindC t n _ (wfc_mono (fun o m hm => ?_) t n h)
  cases o with
  | none => trivial
  | some a => exact hm a rfl

/-- **A re-asking twin is well formed** at every return, past every count it can reach. -/
theorem wfc_reaskL (P : α → ℕ → Prop) : ∀ (ps : List ℕ) (A : OC Q D α) (n : ℕ),
    (∀ p ∈ ps, p < n) → (∀ a m, n ≤ m → P a m) → WFC P (reaskL ps A) n
  | _, .ret a, n, _, hP => hP a n le_rfl
  | [], .ask q k, n, _, hP => fun d =>
    wfc_reaskL P [] (k d) (n + 1) (fun _ h => absurd h List.not_mem_nil) fun a m hm => hP a m (by omega)
  | p :: ps, .ask q k, n, h, hP =>
    ⟨h p (by simp), fun d => wfc_reaskL P ps (k d) n (fun x hx => h x (by simp [hx])) hP⟩

/-! ## 2. Re-asking a computation already run as a twin -/

/-- **A longer log keeps the named points.** -/
theorem reaskOk_mono [Inhabited Q] (H : Q → D) (ps : List ℕ) (A : OC Q D α) (log₀ log : List Q)
    (h : ReaskOk H ps A log₀) (hpre : log₀ <+: log) : ReaskOk H ps A log := by
  intro i hi hiA
  obtain ⟨h1, h2⟩ := h i hi hiA
  refine ⟨lt_of_lt_of_le h1 hpre.length_le, ?_⟩
  rw [← h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  obtain ⟨t, rfl⟩ := hpre
  rw [List.getElem?_append_left h1]

/-- **Re-asking again**: a computation run earlier as the twin `reaskL ps A` (honest at `log₀`, its fresh tail
`(queries A).drop |ps|` logged at `c, c + 1, …`) is re-asked honestly by the same list followed by the tail's
positions. -/
theorem reaskOk_again [Inhabited Q] (H : Q → D) (ps : List ℕ) (A : OC Q D α) (log₀ log : List Q) (c n : ℕ)
    (h : ReaskOk H ps A log₀) (hpre : log₀ <+: log)
    (htail : ∀ i < ((OC.queries H A).drop ps.length).length,
      log[c + i]? = ((OC.queries H A).drop ps.length)[i]?) :
    ReaskOk H (ps ++ (List.range n).map (c + ·)) A log := by
  intro i hi hiA
  by_cases hi1 : i < ps.length
  · rw [List.getElem_append_left hi1]
    exact reaskOk_mono H ps A log₀ log h hpre i hi1 hiA
  · have hn : i - ps.length < n := by
      simp only [List.length_append, List.length_map, List.length_range] at hi
      omega
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_map, List.getElem_range]
    have hd : i - ps.length < ((OC.queries H A).drop ps.length).length := by
      rw [List.length_drop]
      omega
    have h1 := htail _ hd
    rw [List.getElem?_drop, show ps.length + (i - ps.length) = i by omega, List.getElem?_eq_getElem hiA] at h1
    refine ⟨(List.getElem?_eq_some_iff.mp h1).1, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, List.getElem?_eq_getElem hiA]

/-- **No fresh point on any oracle** when the list is as long as the budget. -/
theorem rlog_reaskL_nil_of_bounded (H : Q → D) (ps : List ℕ) (A : OC Q D α) {b : ℕ} (hb : A.Bounded b)
    (hl : b ≤ ps.length) : rlog H (reaskL ps A) = [] :=
  rlog_reaskL_of_le H ps A ((OC.length_queries_le H A b hb).trans hl)

end ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-! ## 3. The later chain's twin -/

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCChain

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayOC replayOC_bounded replayB verifyBaseOC verifyBaseOC_bounded baseB
  laterChainOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC

/-- `jcOBind` is `QLBase.obind`. -/
theorem jcOBind_eq_obind {L : ℕ} {α β : Type} (o : OC (QB L) Dig (Option α)) (k : α → OC (QB L) Dig (Option β)) :
    jcOBind o k = obind o k := by
  unfold jcOBind obind
  rfl

section Chain

variable {L : ℕ} {lr : LeafRule} (lo : LeafOC lr L)

/-- **The later chain's twin**: the two replays and the BASE check re-asked by lists; the later lists read the value
passed on. -/
def laterChainT (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail)
    (ps₁ : List ℕ) (ps₂ ps₃ : Batch → List ℕ) : TOC (QB L) Dig (Option Tr) :=
  obindT (reaskL ps₁ (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second)) fun b3 =>
    obindT (reaskL (ps₂ b3) (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third)) fun b4 =>
      reaskL (ps₃ b4) (verifyBaseOC lo tags Gm.w4 p.third.nextRoot b4 p.base)

/-- **Its untagged form is the chain**: run, log and budget are `laterChainOC`'s. -/
theorem toOC_laterChainT (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (p : LaterTail) (ps₁ : List ℕ) (ps₂ ps₃ : Batch → List ℕ) :
    toOC (laterChainT lo tags nttLog Gm w2Root b2 p ps₁ ps₂ ps₃) = laterChainOC lo tags nttLog Gm w2Root b2 p := by
  unfold laterChainT laterChainOC
  simp only [toOC_obindT, toOC_reaskL, jcOBind_eq_obind]

/-- **The chain's twin is honest** when each part's list names the right points on the path taken. -/
theorem honest_laterChainT (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig)
    (b2 : Batch) (p : LaterTail) (ps₁ : List ℕ) (ps₂ ps₃ : Batch → List ℕ) (log : List (QB L))
    (h₁ : ReaskOk G ps₁ (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second) log)
    (h₂ : ∀ b3, (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second).run G = some b3 →
      ReaskOk G (ps₂ b3) (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third) log)
    (h₃ : ∀ b3 b4, (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second).run G = some b3 →
      (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third).run G = some b4 →
      ReaskOk G (ps₃ b4) (verifyBaseOC lo tags Gm.w4 p.third.nextRoot b4 p.base) log) :
    Honest G (laterChainT lo tags nttLog Gm w2Root b2 p ps₁ ps₂ ps₃) log := by
  unfold laterChainT
  rw [honest_obindT]
  refine ⟨honest_reaskL G _ _ log h₁, fun b3 hb3 => ?_⟩
  rw [run_reaskL] at hb3
  rw [honest_obindT]
  refine ⟨honest_reaskL G _ _ _ (reaskOk_mono G _ _ log _ (h₂ b3 hb3) (List.prefix_append _ _)), fun b4 hb4 => ?_⟩
  rw [run_reaskL] at hb4
  exact honest_reaskL G _ _ _ (reaskOk_mono G _ _ log _ (h₃ b3 b4 hb3 hb4)
    ((List.prefix_append log _).trans (List.prefix_append _ _)))

/-- **No fresh point on any oracle** when every list is as long as its part's budget. -/
theorem rlog_laterChainT_nil (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig)
    (b2 : Batch) (p : LaterTail) (ps₁ : List ℕ) (ps₂ ps₃ : Batch → List ℕ)
    (hl₁ : replayB lo.bd ⟨Gm.w2, Gm.w3⟩ ≤ ps₁.length) (hl₂ : ∀ b, replayB lo.bd ⟨Gm.w3, Gm.w4⟩ ≤ (ps₂ b).length)
    (hl₃ : ∀ b, baseB lo.bd Gm.w4 ≤ (ps₃ b).length) :
    rlog G (laterChainT lo tags nttLog Gm w2Root b2 p ps₁ ps₂ ps₃) = [] := by
  unfold laterChainT
  rw [rlog_obindT, rlog_reaskL_nil_of_bounded G _ _ (replayOC_bounded lo _ _ _ _ _ _) hl₁, List.nil_append]
  cases (reaskL ps₁ (replayOC lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second)).run G with
  | none => rfl
  | some b3 =>
    rw [Option.map_some, Option.getD_some, rlog_obindT,
      rlog_reaskL_nil_of_bounded G _ _ (replayOC_bounded lo _ _ _ _ _ _) (hl₂ b3), List.nil_append]
    cases (reaskL (ps₂ b3) (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third)).run G with
    | none => rfl
    | some b4 =>
      rw [Option.map_some, Option.getD_some]
      exact rlog_reaskL_nil_of_bounded G _ _ (verifyBaseOC_bounded lo _ _ _ _ _) (hl₃ b4)

end Chain

/-! ## 4. Fixture and failure fixture -/

section NonVac

/-- A two-query computation: the second query reads the first answer. -/
def toyA : OC TQ Bool (Option Bool) := .ask (0, true, true) fun a => .ask (1, a, a) fun b => .ret (some b)

/-- The fresh log after the in-rung twin `reaskL [0] toyA`: the first query, then the tail logged at position 1. -/
def toyLog (H : TQ → Bool) : List TQ := [(0, true, true), (1, H (0, true, true), H (0, true, true))]

/-- The chain's re-run of `toyA` with the tail named at `c`. -/
def toyAgain (c : ℕ) : TOC TQ Bool (Option Bool) :=
  obindT (reaskL ([0] ++ (List.range 1).map (c + ·)) toyA) fun b => ret (some b)

theorem toyA_queries (H : TQ → Bool) : OC.queries H toyA = toyLog H := by
  simp [toyA, toyLog, OC.queries_ask, queries_ret]

theorem toyAgain_honest (H : TQ → Bool) : Honest H (toyAgain 1) (toyLog H) := by
  unfold toyAgain
  refine (honest_obindT H _ _ _).mpr ⟨honest_reaskL H _ _ _ ?_, fun _ _ => trivial⟩
  refine reaskOk_again H [0] toyA [(0, true, true)] (toyLog H) 1 1 ?_ ⟨[(1, H (0, true, true), H (0, true, true))], rfl⟩
    ?_
  · intro i hi _
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    rw [toyA_queries]
    simp [toyLog]
  · rw [toyA_queries]
    intro i hi
    simp only [toyLog, List.length_singleton, List.drop_succ_cons, List.drop_zero, Nat.lt_one_iff] at hi
    subst hi
    rfl

theorem toyAgain_fresh (H : TQ → Bool) : rlog H (toyAgain 1) = [] := by
  unfold toyAgain
  rw [rlog_obindT, rlog_reaskL_of_le H _ _ (by rw [toyA_queries]; simp [toyLog])]
  cases (reaskL ([0] ++ (List.range 1).map (1 + ·)) toyA).run H <;> rfl

/-- **Failure fixture**: the tail named at position `0` (the first query) is not honest. -/
theorem toyAgain_wrong (H : TQ → Bool) : ¬ Honest H (toyAgain 0) (toyLog H) := by
  simp [toyAgain, obindT, bindC, reaskL, toyA, toyLog, Honest]

/-- **Non-vacuity**: a computation re-asked a second time, its earlier fresh tail named at position `1`: honest, and
no fresh point; the failure control: the tail named at position `0` is not honest. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises c := c = 1
  honestAccepts c := ∀ H : TQ → Bool, Honest H (toyAgain c) (toyLog H) ∧ rlog H (toyAgain c) = [] ∧
    ¬ Honest H (toyAgain 0) (toyLog H)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, fun H => ⟨toyAgain_honest H, toyAgain_fresh H, toyAgain_wrong H⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCChain
