/-
Profile J v2 (D109), the reduction lane: **the no-trace triple calculus at an arbitrary per-query predicate** (the
census window-step predicate of ruling J7b-anc1 included). `NoTrG` / `NoTrK` state it at `NoTrG.NTq`; every proof
there uses only the predicate's place in the log, so it carries over verbatim. The `NTq` versions are instances
(`trpN_iff`, `ntxG_of_ntx`, `trStep_ntq`).

* `NAft N pre new` (every entry of `new` meets `N` at the log before it), `nAft_nil`, `nAft_append`, `nAft_cons`;
* the triples **`TrpG N Pre x Post`**, `trpG_ret`, **`trpG_bind`**, `trpG_mono`, `trpG_ask`, **`trpG_allQ`**,
  `trpG_log`, **`trpG_monoN`** (weakening the predicate), **`trpG_at`** (the no-step form after any prior log),
  `trpG_obind`, `trpG_obind_ret`, `trpG_bind_ret`; `ntAfter_iff`, **`trpN_iff`** (the `NTq` instance);
* **`NTXG N Iv X`** (`NoTrK.NTX` at `N`), **`ntxG_of_ntx`**, `ntx_of_ntxG`, `ntxG_monoN`; `ofoldM_trpG`,
  **`blockStepOC_trpG`**,
  **`kcTailOC_trpG`**;
* the transcript step interface **`TrStep N TI Ok`** (a transcript invariant `TI`, kept by the absorbs and squeezes of
  operations meeting `Ok`, whose queries meet `N`), **`trStep_ntq`** (`NoTrG.TrOK`, `NoTrG.OpOK` at `NTq`);
  **`jOpsOC_trpG`**, `jcOpsN_trpG`, **`jcNewOC_trpG`**, **`posOC_trpG`**, **`inPreD_trpG`**.

No premise carries a conclusion: the triples' pre- and post-conditions are facts of the log and the transcript, and
`TrStep`'s fields are per-query facts. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the predicate "the query was logged before", one start query and one
squeeze from its answer meet the triple from every log that already holds both queries (`fx_trpG`); failure control:
from the empty log the start query does not meet it (`fx_trpG_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.NoTrK
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrW

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrK (NTX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (liftHashOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcTailOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC PureR PureB ofoldM blockStepOC)

/-! ## 1. Logs -/

section Log

variable {L : ℕ}

/-- Every entry of `new`, logged after `pre`, meets `N` at the log before it. -/
def NAft (N : Lg L → QB L → Prop) (pre new : Lg L) : Prop :=
  ∀ t (ht : t < new.length), N (pre ++ new.take t) new[t].1

variable {N : Lg L → QB L → Prop}

theorem nAft_nil (pre : Lg L) : NAft N pre [] := fun t ht => absurd ht (by simp)

theorem nAft_append {pre a b : Lg L} (ha : NAft N pre a) (hb : NAft N (pre ++ a) b) : NAft N pre (a ++ b) := by
  intro t ht
  by_cases hta : t < a.length
  · have h1 : (a ++ b).take t = a.take t := List.take_append_of_le_length hta.le
    have h2 : (a ++ b)[t] = a[t] := List.getElem_append_left hta
    rw [h1, h2]
    exact ha t hta
  · push_neg at hta
    have htb : t - a.length < b.length := by rw [List.length_append] at ht; omega
    have h1 : (a ++ b).take t = a ++ b.take (t - a.length) := by
      rw [List.take_append, List.take_of_length_le hta]
    have h2 : (a ++ b)[t] = b[t - a.length] := List.getElem_append_right hta
    rw [h1, h2, ← List.append_assoc]
    exact hb _ htb

theorem nAft_cons {pre : Lg L} {e : QB L × Dig} {rest : Lg L} (he : N pre e.1) (hr : NAft N (pre ++ [e]) rest) :
    NAft N pre (e :: rest) := by
  have : e :: rest = [e] ++ rest := rfl
  rw [this]
  refine nAft_append ?_ hr
  intro t ht
  have ht0 : t = 0 := by simp at ht; omega
  subst ht0
  simpa using he

/-- The `NTq` instance. -/
theorem ntAfter_iff (kJ : Dig) (pre new : Lg L) : NTAfter kJ pre new ↔ NAft (NTq kJ) pre new := Iff.rfl

end Log

/-! ## 2. Triples -/

section Trp

variable {L : ℕ} {N : Lg L → QB L → Prop}

/-- **The triple at `N`**: from every log `pre` meeting `Pre`, the computation's entries meet `N` at their prefixes
and `Post` holds of the longer log and the value. -/
def TrpG (N : Lg L → QB L → Prop) {α : Type} (Pre : Lg L → Prop) (x : OC (QB L) Dig α)
    (Post : Lg L → α → Prop) : Prop :=
  ∀ (G : QB L → Dig) (pre : Lg L), Pre pre → NAft N pre (x.runLog G).2 ∧ Post (pre ++ (x.runLog G).2) (x.run G)

/-- **The `NTq` instance**: `NoTrG.TrpN` is `TrpG` at `NTq`. -/
theorem trpN_iff (kJ : Dig) {α : Type} (Pre : Lg L → Prop) (x : OC (QB L) Dig α) (Post : Lg L → α → Prop) :
    TrpN kJ Pre x Post ↔ TrpG (NTq kJ) Pre x Post := Iff.rfl

theorem trpG_ret {α : Type} {Pre : Lg L → Prop} {Post : Lg L → α → Prop} (a : α) (h : ∀ lg, Pre lg → Post lg a) :
    TrpG N Pre (OC.ret a) Post := by
  intro G pre hp
  refine ⟨nAft_nil pre, ?_⟩
  simpa [OC.runLog, OC.run] using h pre hp

theorem trpG_bind {α β : Type} {Pre : Lg L → Prop} {Mid : Lg L → α → Prop} {Post : Lg L → β → Prop}
    {x : OC (QB L) Dig α} {f : α → OC (QB L) Dig β} (hx : TrpG N Pre x Mid)
    (hf : ∀ a, TrpG N (fun lg => Mid lg a) (f a) Post) : TrpG N Pre (x.bind f) Post := by
  intro G pre hp
  obtain ⟨h1, h2⟩ := hx G pre hp
  obtain ⟨h3, h4⟩ := hf (x.run G) G _ h2
  rw [OC.runLog_bind, OC.run_bind]
  exact ⟨nAft_append h1 h3, by rw [← List.append_assoc]; exact h4⟩

theorem trpG_mono {α : Type} {Pre Pre' : Lg L → Prop} {Post Post' : Lg L → α → Prop} {x : OC (QB L) Dig α}
    (h : TrpG N Pre x Post) (hpre : ∀ lg, Pre' lg → Pre lg) (hpost : ∀ lg a, Post lg a → Post' lg a) :
    TrpG N Pre' x Post' := by
  intro G pre hp
  obtain ⟨h1, h2⟩ := h G pre (hpre pre hp)
  exact ⟨h1, hpost _ _ h2⟩

theorem trpG_ask {α : Type} {Pre : Lg L → Prop} {Post : Lg L → α → Prop} (q : QB L) (k : Dig → OC (QB L) Dig α)
    (hq : ∀ lg, Pre lg → N lg q)
    (hk : ∀ o, TrpG N (fun lg => ∃ lg0, Pre lg0 ∧ lg = lg0 ++ [(q, o)]) (k o) Post) :
    TrpG N Pre (OC.ask q k) Post := by
  intro G pre hp
  obtain ⟨h1, h2⟩ := hk (G q) G (pre ++ [(q, G q)]) ⟨pre, hp, rfl⟩
  simp only [OC.runLog, OC.run]
  refine ⟨nAft_cons (hq pre hp) h1, ?_⟩
  have : pre ++ (q, G q) :: ((k (G q)).runLog G).2 = pre ++ [(q, G q)] ++ ((k (G q)).runLog G).2 := by simp
  rw [this]
  exact h2

/-- **A computation asking only queries meeting `N` at every log keeps every append-monotone fact.** -/
theorem trpG_allQ {α : Type} {Qp : QB L → Prop} (hQ : ∀ lg q, Qp q → N lg q) {F : Lg L → Prop} (hF : AppM F) :
    ∀ (x : OC (QB L) Dig α), AllQ Qp x → TrpG N F x (fun lg _ => F lg)
  | .ret a, _ => trpG_ret a (fun _ h => h)
  | .ask q k, hx => by
    refine trpG_ask q k (fun lg _ => hQ lg q hx.1) fun o => ?_
    refine trpG_mono (trpG_allQ hQ hF (k o) (hx.2 o)) ?_ (fun _ _ h => h)
    rintro lg ⟨lg0, h0, rfl⟩
    exact hF _ _ h0

/-- **`TrpG` from a log `P` gives `NAft` of every run's log after `P`.** -/
theorem trpG_log {α : Type} {Post : Lg L → α → Prop} {x : OC (QB L) Dig α} (P : Lg L)
    (h : TrpG N (fun lg => lg = P) x Post) (G : QB L → Dig) : NAft N P (x.runLog G).2 :=
  (h G P rfl).1

/-- **Weakening the predicate.** -/
theorem trpG_monoN {N' : Lg L → QB L → Prop} (hN : ∀ lg q, N lg q → N' lg q) {α : Type} {Pre : Lg L → Prop}
    {x : OC (QB L) Dig α} {Post : Lg L → α → Prop} (h : TrpG N Pre x Post) : TrpG N' Pre x Post := by
  intro G pre hp
  obtain ⟨h1, h2⟩ := h G pre hp
  exact ⟨fun t ht => hN _ _ (h1 t ht), h2⟩

/-- **The no-step form at every prior log** (`SBRz.run_chain_sound_FR0`'s `hpos` shape): a triple from every log
gives `N` at every position of every run, after any prior log `P`. -/
theorem trpG_at {α : Type} {Post : Lg L → α → Prop} {x : OC (QB L) Dig α} (h : TrpG N (fun _ => True) x Post)
    (G : QB L → Dig) (P : Lg L) (t : ℕ) (ht : t < (x.runLog G).2.length) :
    N (P ++ (x.runLog G).2.take t) (x.runLog G).2[t].1 :=
  (h G P trivial).1 t ht

theorem trpG_obind {α β : Type} {Pre : Lg L → Prop} {Mid : Lg L → Option α → Prop} {Post : Lg L → Option β → Prop}
    {A : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)} (hA : TrpG N Pre A Mid)
    (hn : ∀ lg, Mid lg none → Post lg none) (hk : ∀ a, TrpG N (fun lg => Mid lg (some a)) (k a) Post) :
    TrpG N Pre (obind A k) Post := by
  unfold obind
  refine trpG_bind hA fun o => ?_
  cases o with
  | none => exact trpG_ret none hn
  | some a => exact hk a

theorem trpG_obind_ret {α β : Type} {Pre : Lg L → Prop} {Post : Lg L → Option β → Prop} (x : Option α)
    (k : α → OC (QB L) Dig (Option β)) (hn : ∀ lg, Pre lg → Post lg none)
    (hk : ∀ a, x = some a → TrpG N Pre (k a) Post) : TrpG N Pre (obind (.ret x) k) Post := by
  cases x with
  | none => exact trpG_ret none hn
  | some a => exact hk a rfl

theorem trpG_bind_ret {α β : Type} {Pre : Lg L → Prop} {Post : Lg L → β → Prop} (a : α)
    (f : α → OC (QB L) Dig β) (h : TrpG N Pre (f a) Post) : TrpG N Pre ((OC.ret a).bind f) Post := h

end Trp

/-! ## 3. The components' triples at `N` -/

section Comp

variable {L : ℕ} {S : Sig}

/-- **`NoTrK.NTX` at the predicate `N`.** -/
structure NTXG (N : Lg L → QB L → Prop) (Iv : Lg L → S.TS → Prop) (X : StepsOC S (QB L) Dig) : Prop where
  pos : ∀ F, AppM F → ∀ t, (∀ lg, F lg → Iv lg t) → TrpG N F (X.pos t) (fun lg _ => F lg)
  bindRoot : ∀ F, AppM F → ∀ b r t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.bindRoot b r t) (fun lg t' => F lg ∧ Iv lg t')
  decodeFrame : ∀ F, AppM F → ∀ k b d s, TrpG N F (X.decodeFrame k b d s) (fun lg _ => F lg)
  absorbStage : ∀ F, AppM F → ∀ k t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.absorbStage k t) (fun lg t' => F lg ∧ Iv lg t')
  decodeOut : ∀ F, AppM F → ∀ b d s, TrpG N F (X.decodeOut b d s) (fun lg _ => F lg)
  absorbA : ∀ F, AppM F → ∀ k fr t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.absorbA k fr t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  absorbM : ∀ F, AppM F → ∀ fr t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.absorbM fr t) (fun lg t' => F lg ∧ Iv lg t')
  challenges : ∀ F, AppM F → ∀ t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.challenges t) (fun lg y => F lg ∧ Iv lg y.1)
  absorbH : ∀ F, AppM F → ∀ k fr t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.absorbH k fr t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  slots : ∀ F, AppM F → ∀ k blk fr ch t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.slots k blk fr ch t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)
  maskVerify : ∀ F, AppM F → ∀ k fr acc t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.maskVerify k fr acc t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  tower : ∀ F, AppM F → ∀ a h sc pf t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.tower a h sc pf t) (fun lg o => F lg ∧ ∀ t', o = some t' → Iv lg t')
  inC : ∀ F, AppM F → ∀ s t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.inC s t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)
  outC : ∀ F, AppM F → ∀ s t,
    TrpG N (fun lg => F lg ∧ Iv lg t) (X.outC s t) (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1)

variable {Iv : Lg L → S.TS → Prop} {X : StepsOC S (QB L) Dig}

/-- **The `NTq` instance**: `NoTrK.NTX` is `NTXG` at `NTq`. -/
theorem ntxG_of_ntx {kJ : Dig} (h : NTX kJ Iv X) : NTXG (NTq kJ) Iv X :=
  ⟨h.pos, h.bindRoot, h.decodeFrame, h.absorbStage, h.decodeOut, h.absorbA, h.absorbM, h.challenges, h.absorbH,
    h.slots, h.maskVerify, h.tower, h.inC, h.outC⟩

theorem ntx_of_ntxG {kJ : Dig} (h : NTXG (NTq kJ) Iv X) : NTX kJ Iv X :=
  ⟨h.pos, h.bindRoot, h.decodeFrame, h.absorbStage, h.decodeOut, h.absorbA, h.absorbM, h.challenges, h.absorbH,
    h.slots, h.maskVerify, h.tower, h.inC, h.outC⟩

/-- **Weakening the predicate of the components' triples.** -/
theorem ntxG_monoN {N N' : Lg L → QB L → Prop} (hN : ∀ lg q, N lg q → N' lg q) (h : NTXG N Iv X) : NTXG N' Iv X :=
  ⟨fun F hF t ht => trpG_monoN hN (h.pos F hF t ht), fun F hF b r t => trpG_monoN hN (h.bindRoot F hF b r t),
    fun F hF k b d s => trpG_monoN hN (h.decodeFrame F hF k b d s), fun F hF k t => trpG_monoN hN (h.absorbStage F hF k t),
    fun F hF b d s => trpG_monoN hN (h.decodeOut F hF b d s), fun F hF k fr t => trpG_monoN hN (h.absorbA F hF k fr t),
    fun F hF fr t => trpG_monoN hN (h.absorbM F hF fr t), fun F hF t => trpG_monoN hN (h.challenges F hF t),
    fun F hF k fr t => trpG_monoN hN (h.absorbH F hF k fr t),
    fun F hF k blk fr ch t => trpG_monoN hN (h.slots F hF k blk fr ch t),
    fun F hF k fr acc t => trpG_monoN hN (h.maskVerify F hF k fr acc t),
    fun F hF a h' sc pf t => trpG_monoN hN (h.tower F hF a h' sc pf t), fun F hF s t => trpG_monoN hN (h.inC F hF s t),
    fun F hF s t => trpG_monoN hN (h.outC F hF s t)⟩

variable {N : Lg L → QB L → Prop}

theorem ofoldM_trpG {α β : Type} (f : β → α → OC (QB L) Dig (Option β)) (F : Lg L → Prop) (Inv : Lg L → β → Prop)
    (hInv : ∀ lg b, Inv lg b → F lg)
    (hf : ∀ b a, TrpG N (fun lg => Inv lg b) (f b a) (fun lg o => F lg ∧ ∀ b', o = some b' → Inv lg b')) :
    ∀ (b : β) (l : List α),
      TrpG N (fun lg => Inv lg b) (ofoldM f b l) (fun lg o => F lg ∧ ∀ b', o = some b' → Inv lg b')
  | b, [] => trpG_ret (some b) (fun lg h => ⟨hInv lg b h, fun b' hb => by cases hb; exact h⟩)
  | b, a :: l => by
    refine trpG_obind (hf b a) (fun lg h => ⟨h.1, fun _ hb => by cases hb⟩) fun b' => ?_
    refine trpG_mono (ofoldM_trpG f F Inv hInv hf b' l) ?_ (fun _ _ h => h)
    intro lg h
    exact h.2 b' rfl

variable (R : PureR S) (B : PureB S)

/-- **A block of the loop by queries keeps the frame and `Iv` on the loop's transcript** (at `N`). -/
theorem blockStepOC_trpG (hX : NTXG N Iv X) (hIv : ∀ lg l' t, Iv lg t → Iv (lg ++ l') t) (F : Lg L → Prop)
    (hF : AppM F) (segs : List S.Bytes) (binding : S.Dig) (st : S.TS × Census) (k : ℕ) :
    TrpG N (fun lg => F lg ∧ Iv lg st.1) (blockStepOC R B X segs binding st k)
      (fun lg o => F lg ∧ ∀ v, o = some v → Iv lg v.1) := by
  obtain ⟨tr, c⟩ := st
  have hFI : AppM (fun lg => F lg ∧ Iv lg tr) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' tr h.2⟩
  unfold blockStepOC
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun blk _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun raw _ => ?_
  refine trpG_bind (hX.pos _ hFI tr (fun lg h => h.2)) fun p => ?_
  refine trpG_obind (hX.decodeFrame _ hFI k raw binding p) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩)
    fun x => ?_
  obtain ⟨fr, fin⟩ := x
  dsimp only
  refine trpG_bind (hX.absorbStage F hF k tr) fun tr1 => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_obind (hX.absorbA F hF k fr tr1) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr2 => ?_
  refine trpG_bind (trpG_mono (hX.absorbM F hF fr tr2) (fun lg h => ⟨h.1, h.2 tr2 rfl⟩) (fun _ _ h => h))
    fun tr3 => ?_
  refine trpG_bind (hX.challenges F hF tr3) fun y => ?_
  obtain ⟨tr4, ch⟩ := y
  dsimp only
  refine trpG_obind (hX.absorbH F hF k fr tr4) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr5 => ?_
  refine trpG_obind (trpG_mono (hX.slots F hF k blk fr ch tr5) (fun lg h => ⟨h.1, h.2 tr5 rfl⟩)
    (fun _ _ h => h)) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun z => ?_
  obtain ⟨tr6, recs, acc⟩ := z
  dsimp only
  have hz : ∀ lg, (F lg ∧ ∀ v, some (tr6, recs, acc) = some v → Iv lg v.1) → F lg ∧ Iv lg tr6 :=
    fun lg h => ⟨h.1, h.2 _ rfl⟩
  refine trpG_mono ?_ hz (fun _ _ h => h)
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun c1 _ => ?_
  refine trpG_obind (hX.maskVerify F hF k fr acc tr6) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr7 => ?_
  have hm : ∀ lg, (F lg ∧ ∀ t', some tr7 = some t' → Iv lg t') → F lg ∧ Iv lg tr7 := fun lg h => ⟨h.1, h.2 _ rfl⟩
  refine trpG_mono ?_ hm (fun _ _ h => h)
  generalize B.finishClaims k acc = fcl
  obtain ⟨ac, hc, ic, oc⟩ := fcl
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun proof _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun sc _ => ?_
  refine trpG_obind (hX.tower F hF _ _ sc proof tr7) (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun tr8 => ?_
  have hFI8 : AppM (fun lg => F lg ∧ Iv lg tr8) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' tr8 h.2⟩
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg tr8) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  refine trpG_bind (hX.pos _ hFI8 tr8 (fun lg h => h.2)) fun p' => ?_
  refine trpG_obind_ret _ _ (fun lg h => ⟨h.1, fun _ hv => by cases hv⟩) fun _ _ => ?_
  exact trpG_ret _ (fun lg h => ⟨h.1, fun v hv => by cases hv; exact h.2⟩)

/-- **THE VERIFIER'S TAIL BY QUERIES** (`KcS.kcTailOC`) keeps every frame from a transcript meeting `Iv` (at `N`). -/
theorem kcTailOC_trpG (hX : NTXG N Iv X) (hIv : ∀ lg l' t, Iv lg t → Iv (lg ++ l') t) (F : Lg L → Prop)
    (hF : AppM F) (segs : List S.Bytes) (tr0 : S.TS) (d : S.InSeg × S.Dig × S.Dig) :
    TrpG N (fun lg => F lg ∧ Iv lg tr0) (kcTailOC R B X segs tr0 d) (fun lg _ => F lg) := by
  unfold kcTailOC
  refine trpG_bind (hX.bindRoot F hF _ _ tr0) fun tb => ?_
  refine trpG_obind (hX.inC F hF d.1 tb) (fun lg h => h.1) fun y => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg y.1) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun c _ => ?_
  refine trpG_obind (ofoldM_trpG (blockStepOC R B X segs (R.state tr0)) F (fun lg st => F lg ∧ Iv lg st.1)
    (fun _ _ h => h.1) (fun st k => trpG_mono (blockStepOC_trpG R B hX hIv F hF segs (R.state tr0) st k)
      (fun _ h => h) (fun lg o h => ⟨h.1, fun v hv => ⟨h.1, h.2 v hv⟩⟩)) (y.1, c) (List.range blocks))
    (fun lg h => h.1) fun z => ?_
  refine trpG_mono (Pre := fun lg => F lg ∧ Iv lg z.1) ?_ (fun lg h => h.2 _ rfl) (fun _ _ h => h)
  have hFI : AppM (fun lg => F lg ∧ Iv lg z.1) := fun lg l' h => ⟨hF lg l' h.1, hIv lg l' z.1 h.2⟩
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun rawO _ => ?_
  refine trpG_bind (hX.pos _ hFI z.1 (fun lg h => h.2)) fun p => ?_
  refine trpG_obind (hX.decodeOut _ hFI rawO _ p) (fun lg h => h.1) fun w => ?_
  refine trpG_obind (hX.outC F hF w.1 z.1) (fun lg h => h.1) fun u => ?_
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun c' _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun cf _ => ?_
  refine trpG_obind_ret _ _ (fun lg h => h.1) fun wc _ => ?_
  exact trpG_ret _ (fun lg h => h.1)

end Comp

/-! ## 4. Transcripts at `N` -/

section Tr

variable {L : ℕ}

/-- **THE TRANSCRIPT STEP INTERFACE**: the transcript invariant `TI` is append-monotone; an operation meeting `Ok`
fits; an absorb (of an `Ok` operation) and a squeeze from a transcript meeting `TI` ask a query meeting `N`, and the
transcript after the answer meets `TI` on the longer log. -/
structure TrStep (N : Lg L → QB L → Prop) (TI : Lg L → Tr → Prop) (Ok : Op → Prop) : Prop where
  mono : ∀ lg l' t, TI lg t → TI (lg ++ l') t
  fit : ∀ op, Ok op → op.len ≤ L
  absQ : ∀ lg t l x (h : (absorbMsg t.state l x).length ≤ L), Ok (.absorb l x) → TI lg t →
    N lg (t.key, ⟨absorbMsg t.state l x, h⟩)
  absN : ∀ lg t l x (h : (absorbMsg t.state l x).length ≤ L) o, Ok (.absorb l x) → TI lg t →
    TI (lg ++ [((t.key, ⟨absorbMsg t.state l x, h⟩), o)]) { t with state := o }
  sqQ : ∀ lg t (h : (squeezeMsg t.state t.counter).length ≤ L), TI lg t →
    N lg (t.key, ⟨squeezeMsg t.state t.counter, h⟩)
  sqN : ∀ lg t (h : (squeezeMsg t.state t.counter).length ≤ L) o, TI lg t →
    TI (lg ++ [((t.key, ⟨squeezeMsg t.state t.counter, h⟩), o)]) { t with state := o, counter := t.counter + 1 }

/-- **The `NTq` instance**: `NoTrG.TrOK` and `NoTrG.OpOK` meet the step interface at `NTq` (`L < 2^64`, `47 ≤ L`). -/
theorem trStep_ntq (kJ : Dig) (hL64 : L < 2 ^ 64) (h47 : 47 ≤ L) : TrStep (L := L) (NTq kJ) (TrOK kJ) (OpOK L) where
  mono lg l' t h := trOK_mono h l'
  fit _ h := h.1
  absQ lg t l x h _ _ := ntq_abs lg t.key t.state l x hL64 h
  absN _ t l x h _ hok ht :=
    ⟨ht.1, _, List.mem_append_right _ (List.mem_singleton_self _), rfl,
      shapeOK_abs t.key t.state l x hL64 h (hok.2 l x rfl)⟩
  sqQ lg t h ht := ntq_sq lg t h47 h ht
  sqN _ t h _ ht :=
    ⟨ht.1, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, shapeOK_sq t.key t.state t.counter h47 h⟩

variable {N : Lg L → QB L → Prop} {TI : Lg L → Tr → Prop} {Ok : Op → Prop}

/-- **`jOpsOC` keeps the transcript invariant** (and every append-monotone fact `F`), its queries meeting `N`. -/
theorem jOpsOC_trpG (hS : TrStep N TI Ok) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F) :
    ∀ (ops : List Op) (t : Tr), (∀ op ∈ ops, Ok op) →
      TrpG N (fun lg => F lg ∧ TI lg t) (jOpsOC t ops) (fun lg t' => F lg ∧ TI lg t' ∧ t'.key = t.key)
  | [], t, _ => trpG_ret t (fun lg h => ⟨h.1, h.2, rfl⟩)
  | .absorb l x :: ops, t, hops => by
    have hok := hops _ List.mem_cons_self
    have hfit : (absorbMsg t.state l x).length ≤ L := by rw [absMsg_len]; exact hS.fit _ hok
    rw [jOpsOC, dif_pos hfit]
    refine trpG_ask _ _ (fun lg h => hS.absQ lg t l x hfit hok h.2) fun o => ?_
    refine trpG_mono (jOpsOC_trpG hS h47 hF ops _ (fun op hop => hops op (List.mem_cons_of_mem _ hop))) ?_
      (fun lg t' h => ⟨h.1, h.2.1, h.2.2⟩)
    rintro lg ⟨lg0, ⟨hF0, ht0⟩, rfl⟩
    exact ⟨hF _ _ hF0, hS.absN lg0 t l x hfit o hok ht0⟩
  | .squeeze :: ops, t, hops => by
    have hfit : (squeezeMsg t.state t.counter).length ≤ L := by rw [sqMsg_len]; exact h47
    rw [jOpsOC, dif_pos hfit]
    refine trpG_ask _ _ (fun lg h => hS.sqQ lg t hfit h.2) fun o => ?_
    refine trpG_mono (jOpsOC_trpG hS h47 hF ops _ (fun op hop => hops op (List.mem_cons_of_mem _ hop))) ?_
      (fun lg t' h => ⟨h.1, h.2.1, h.2.2⟩)
    rintro lg ⟨lg0, ⟨hF0, ht0⟩, rfl⟩
    exact ⟨hF _ _ hF0, hS.sqN lg0 t hfit o ht0⟩

theorem jcOpsN_trpG (hS : TrStep N TI Ok) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F) (n : ℕ) (ops : List Op)
    (t : Tr) (hops : ∀ op ∈ ops, Ok op) :
    TrpG N (fun lg => F lg ∧ TI lg t) (jcOpsN n t ops) (fun lg t' => F lg ∧ TI lg t' ∧ t'.key = t.key) :=
  jOpsOC_trpG hS h47 hF (ops.take n) t (fun op hop => hops op (List.mem_of_mem_take hop))

/-- **The fresh transcript**: its start query meets `N`, and the transcript after the answer meets `TI`. -/
theorem jcNewOC_trpG {F : Lg L → Prop} (hF : AppM F) (domain : List UInt8) (key : Option Dig)
    (hL : (startMsg domain).length ≤ L) (hq : ∀ lg, F lg → N lg (key, ⟨startMsg domain, hL⟩))
    (hn : ∀ lg o, F lg → TI (lg ++ [((key, ⟨startMsg domain, hL⟩), o)]) ⟨o, 0, key⟩) :
    TrpG N F (jcNewOC domain key) (fun lg t => F lg ∧ TI lg t ∧ t.key = key) := by
  unfold jcNewOC
  rw [dif_pos hL]
  refine trpG_ask _ _ hq fun o => ?_
  refine trpG_ret _ ?_
  rintro lg ⟨lg0, h0, rfl⟩
  exact ⟨hF _ _ h0, hn lg0 o h0, rfl⟩

/-- **The position tag** (two squeezes from `t`, the second from the first's answer) keeps every append-monotone fact
that implies `TI t`. -/
theorem posOC_trpG (hS : TrStep N TI Ok) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F) (t : Tr)
    (hFt : ∀ lg, F lg → TI lg t) : TrpG N F (posOC (L := L) t) (fun lg _ => F lg) := by
  have hfit : (squeezeMsg t.state t.counter).length ≤ L := by rw [sqMsg_len]; exact h47
  unfold posOC liftHashOC
  simp only [dif_pos hfit]
  refine trpG_bind (Mid := fun lg a => F lg ∧ TI lg ⟨a, t.counter + 1, t.key⟩)
    (trpG_ask _ _ (fun lg h => hS.sqQ lg t hfit (hFt lg h)) fun o => trpG_ret o ?_) fun a => ?_
  · rintro lg ⟨lg0, h0, rfl⟩
    exact ⟨hF _ _ h0, hS.sqN lg0 t hfit o (hFt lg0 h0)⟩
  · have hfit2 : (squeezeMsg a (t.counter + 1)).length ≤ L := by rw [sqMsg_len]; exact h47
    simp only [dif_pos hfit2]
    refine trpG_bind (Mid := fun lg _ => F lg) (trpG_ask _ _ ?_ fun o => trpG_ret o ?_) fun b =>
      trpG_ret _ (fun _ h => h)
    · rintro lg ⟨_, ht'⟩
      exact hS.sqQ lg ⟨a, t.counter + 1, t.key⟩ hfit2 ht'
    · rintro lg ⟨lg0, h0, rfl⟩
      exact hF _ _ h0.1

variable {Bytes InSeg : Type}

/-- **THE PREFIX `SBX.inPreD` AT `N`**: the fresh transcript (start query meeting `N`, `TI` after it), the header and
the bind and IN-C operations (`Ok`), the position tag (its triple from a transcript meeting `TI`), the IN-C decoder
(keeping every frame) and the continuation (its triple from the header transcript and the transcript after IN-C, both
meeting `TI`). -/
theorem inPreD_trpG {β : Type} (hS : TrStep N TI Ok) (h47 : 47 ≤ L) (F : Lg L → Prop) (hF : AppM F)
    (domain : List UInt8) (key : Option Dig) (hL : (startMsg domain).length ≤ L)
    (hq : ∀ lg, F lg → N lg (key, ⟨startMsg domain, hL⟩))
    (hn : ∀ lg o, F lg → TI (lg ++ [((key, ⟨startMsg domain, hL⟩), o)]) ⟨o, 0, key⟩)
    (hdr : List Op) (hhdr : ∀ op ∈ hdr, Ok op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (hin : ∀ s r seg, ∀ op ∈ jBindOps (stmtD0 s) r ++ inOps seg, Ok op)
    (posC : Tr → OC (QB L) Dig Dig)
    (hpos : ∀ F', AppM F' → ∀ t, (∀ lg, F' lg → TI lg t) → TrpG N F' (posC t) (fun lg _ => F' lg))
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (hdec : ∀ F', AppM F' → ∀ raw s p, TrpG N F' (decInC raw s p) (fun lg _ => F' lg))
    (segs : List Bytes) (dflt : β) (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β)
    (hcont : ∀ t0 d x, TrpG N (fun lg => F lg ∧ TI lg t0 ∧ TI lg x.1) (cont t0 d x) (fun lg _ => F lg)) :
    TrpG N F (inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont) (fun lg _ => F lg) := by
  unfold inPreD
  refine trpG_bind (jcNewOC_trpG hF domain key hL hq hn) fun tn => ?_
  refine trpG_bind (trpG_mono (jOpsOC_trpG hS h47 hF hdr tn hhdr) (fun lg h => ⟨h.1, h.2.1⟩)
    (fun _ _ h => h)) fun t0 => ?_
  have hF0 : AppM (fun lg => F lg ∧ TI lg t0) := fun lg l' h => ⟨hF lg l' h.1, hS.mono lg l' t0 h.2⟩
  refine trpG_mono (Pre := fun lg => F lg ∧ TI lg t0) ?_ (fun lg h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)
  split
  · exact trpG_ret _ (fun lg h => h.1)
  · rename_i raw0 _
    refine trpG_bind (hpos _ hF0 t0 (fun lg h => h.2)) fun p0 => ?_
    refine trpG_bind (hdec _ hF0 raw0 (st0 t0) p0) fun od => ?_
    cases od with
    | none => exact trpG_ret _ (fun lg h => h.1)
    | some d =>
      refine trpG_bind (trpG_mono (jcOpsN_trpG hS h47 hF0 (2 + inLen) _ t0 (hin _ _ _))
        (fun lg h => ⟨h, h.2⟩) (fun _ _ h => h)) fun t1 => ?_
      exact trpG_mono (hcont t0 d (t1, _)) (fun lg h => ⟨h.1.1, h.1.2, h.2.1⟩) (fun _ _ h => h)

end Tr

/-! ## 5. Non-vacuity -/

section NonVac

/-- The fixture predicate: the query was logged before (a predicate that only a replay of logged queries meets). -/
def NLog (lg : Lg 64) (q : QB 64) : Prop := q ∈ lg.map Prod.fst

/-- The fixture: one start query (key `none`, empty domain). -/
def fxWS : OC (QB 64) Dig Tr := jcNewOC [] none

theorem fx_trpG : TrpG NLog (fun lg => fxStN ∈ lg.map Prod.fst) fxWS (fun _ _ => True) := by
  refine trpG_mono (jcNewOC_trpG (TI := fun _ _ => True) (F := fun lg => fxStN ∈ lg.map Prod.fst)
    (fun lg l' h => by simp only [List.map_append, List.mem_append]; exact Or.inl h) [] none (by decide)
    (fun lg h => h) (fun _ _ _ => trivial)) (fun _ h => h) (fun _ _ _ => trivial)

theorem fx_trpG_fail : ¬ TrpG NLog (fun lg => lg = []) fxWS (fun _ _ => True) := by
  intro h
  have hd : (startMsg ([] : List UInt8)).length ≤ 64 := by decide
  have h1 := (h (fun _ => zeroDig) [] rfl).1
  unfold fxWS jcNewOC at h1
  rw [dif_pos hd] at h1
  have h2 := h1 0 (by simp [OC.runLog])
  simp [OC.runLog, NLog] at h2

/-- Honest: from a log holding the start query, the fixture meets the triple at `NLog`; control: from the empty log
it does not (the predicate is load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := TrpG NLog (fun lg => fxStN ∈ lg.map Prod.fst) fxWS (fun _ _ => True) ∧
    ¬ TrpG NLog (fun lg => lg = []) fxWS (fun _ _ => True)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_trpG, fx_trpG_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrW
