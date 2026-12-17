/-
Profile J v2 (D109), D105's own-query route (3), step (c), item 1 piece 4 (`OpnIS`) part (C), generic layer: **a
stage prover's log that extends a replay's log keeps the replay's cuts at every root the replay absorbed**, so the
opening kinds' doomed-and-alive facts and the salted extraction facts move between the window prover and the IN-C
replay.

* `AbsIn absOf τ P` (every absorb of the trace `τ` is absorbed, under `absOf`, by a query of `P`), `absIn_mono`,
  `absIn_append`, **`cutEq_of_absIn`** (`CutEq absOf τ (P ++ X) P`), **`jOpsOC_absIn`** (replaying operations by queries
  absorbs every absorb of their trace, at any reader that reads the run key's absorb messages);
* **`kr_dm_cutEq`**, **`kr_al_cutEq`**: a kind's doomed-entrant and alive facts at a log move to any log cut alike at the
  trace (the kind's own `hcut`);
* `cutO_app` and the extraction facts' transfer: **`rhXOkS_app`**, **`rhXMOkS_app`**, **`rhXOkCS_app`** (each fact at
  `P` holds at `P ++ X` once the root it reads is absorbed in `P`);
* `inPreD`'s explicit run and log on a decoded segment 0: **`inPreD_runE`**, **`inPreD_logE`**, and
  **`inPreD_absIn`** (every `inPreD` run's log absorbs every absorb of the header-and-IN-C trace).

No premise carries a conclusion (all are facts about the operations' sizes, the reader or the decode). No probability
bound is added.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `AbsIn` holds at the empty trace for every log, and `CutEq` follows there;
failure control: at a one-absorb trace `AbsIn` fails on the empty log (no query absorbs).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnXS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
import ZK60Formal.RunTrKinds
import ZK60Formal.RunChainUOrd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.AliveSJ (RhXOkCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (absOfC_absorbMsg4 runOps_key4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcOpsN)

/-! ## 1. Absorbs logged, and cuts alike -/

section Abs

variable {L : ℕ}

theorem absorbMsg_len (st : Dig) (label data : List UInt8) :
    (absorbMsg st label data).length = 48 + label.length + data.length := by
  simp only [absorbMsg, List.length_append, le64_length, List.Vector.toList_length]; omega

/-- **Every absorb of the trace `τ` is absorbed by a query of `P`** (under the reader `absOf`). -/
def AbsIn (absOf : QB L → Option (List UInt8)) (τ : List (TItem × Dig)) (P : List (QB L × Dig)) : Prop :=
  ∀ i x, Block.absAt τ i = some x → ∃ e ∈ P, absOf e.1 = some x

theorem absIn_mono (absOf : QB L → Option (List UInt8)) (τ : List (TItem × Dig)) (P P' : List (QB L × Dig))
    (hP : ∀ e ∈ P, e ∈ P') (h : AbsIn absOf τ P) : AbsIn absOf τ P' := by
  intro i x hx
  obtain ⟨e, he, h1⟩ := h i x hx
  exact ⟨e, hP e he, h1⟩

theorem absAt_append_lt (τ1 τ2 : List (TItem × Dig)) (i : ℕ) (hi : i < τ1.length) :
    Block.absAt (τ1 ++ τ2) i = Block.absAt τ1 i := by
  unfold Block.absAt
  rw [List.getElem?_append_left hi]

theorem absAt_append_ge (τ1 τ2 : List (TItem × Dig)) (i : ℕ) (hi : τ1.length ≤ i) :
    Block.absAt (τ1 ++ τ2) i = Block.absAt τ2 (i - τ1.length) := by
  unfold Block.absAt
  rw [List.getElem?_append_right hi]

theorem absIn_append (absOf : QB L → Option (List UInt8)) (τ1 τ2 : List (TItem × Dig)) (P : List (QB L × Dig))
    (h1 : AbsIn absOf τ1 P) (h2 : AbsIn absOf τ2 P) : AbsIn absOf (τ1 ++ τ2) P := by
  intro i x hx
  by_cases hi : i < τ1.length
  · rw [absAt_append_lt τ1 τ2 i hi] at hx
    exact h1 i x hx
  · rw [absAt_append_ge τ1 τ2 i (Nat.le_of_not_lt hi)] at hx
    exact h2 _ x hx

/-- **A log extending `P` cuts alike at every root the trace `τ` absorbs, once `P` absorbs them all.** -/
theorem cutEq_of_absIn (absOf : QB L → Option (List UInt8)) (τ : List (TItem × Dig)) (P X : List (QB L × Dig))
    (h : AbsIn absOf τ P) : CutEq absOf τ (P ++ X) P := by
  intro i
  rcases hx : Block.absAt τ i with _ | x
  · rfl
  · obtain ⟨e, he, h1⟩ := h i x hx
    exact cutAt_append absOf x P X ⟨e, he, h1⟩

theorem absAt_nil (i : ℕ) : Block.absAt ([] : List (TItem × Dig)) i = none := by
  unfold Block.absAt
  simp

theorem absAt_cons_zero_abs (l x : List UInt8) (d : Dig) (τ : List (TItem × Dig)) :
    Block.absAt ((TItem.absorb l x, d) :: τ) 0 = some x := rfl

theorem absAt_cons_zero_sq (c : UInt64) (d : Dig) (τ : List (TItem × Dig)) :
    Block.absAt ((TItem.squeeze c, d) :: τ) 0 = none := rfl

theorem absAt_cons_succ (a : TItem × Dig) (τ : List (TItem × Dig)) (j : ℕ) :
    Block.absAt (a :: τ) (j + 1) = Block.absAt τ j := rfl

/-- **REPLAYING OPERATIONS BY QUERIES ABSORBS EVERY ABSORB OF THEIR TRACE** (operations within `L` bytes, from a
transcript under the key `k`, at a reader that reads every absorb message under `k`). -/
theorem jOpsOC_absIn (G : QB L → Dig) (absOf : QB L → Option (List UInt8)) (k : Option Dig)
    (habs : ∀ (st : Dig) (l x : List UInt8) (h : (absorbMsg st l x).length ≤ L),
      absOf (k, ⟨absorbMsg st l x, h⟩) = some x) :
    ∀ (t : Tr) (ops : List Op), t.key = k → (∀ op ∈ ops, op.len ≤ L) →
      AbsIn absOf (opTrace (liftH G) t ops) ((jOpsOC t ops).runLog G).2
  | t, [], _, _ => by
    intro i x hx
    simp only [opTrace] at hx
    rw [absAt_nil] at hx
    cases hx
  | t, .absorb l x :: ops, hk, hfit => by
    have hl : (absorbMsg t.state l x).length ≤ L := by
      have := hfit _ List.mem_cons_self
      simp only [Op.len] at this
      rw [absorbMsg_len]
      exact this
    have hnext : t.absorb (liftH G) l x = { t with state := G (t.key, ⟨absorbMsg t.state l x, hl⟩) } := by
      simp only [Tr.absorb, liftH, hl, ↓reduceDIte]
    have ih := jOpsOC_absIn G absOf k habs { t with state := G (t.key, ⟨absorbMsg t.state l x, hl⟩) } ops hk
      (fun op hop => hfit op (List.mem_cons_of_mem _ hop))
    intro i y hy
    rw [jOpsOC, dite_eq_left_of_eq_true (eq_true hl)]
    simp only [OC.runLog]
    rcases i with _ | j
    · simp only [opTrace] at hy
      rw [absAt_cons_zero_abs] at hy
      cases hy
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [hk]
      exact habs t.state l x hl
    · simp only [opTrace] at hy
      rw [absAt_cons_succ, hnext] at hy
      obtain ⟨e, he, h1⟩ := ih j y hy
      exact ⟨e, List.mem_cons_of_mem _ he, h1⟩
  | t, .squeeze :: ops, hk, hfit => by
    intro i y hy
    rcases i with _ | j
    · simp only [opTrace] at hy
      rw [absAt_cons_zero_sq] at hy
      cases hy
    · simp only [opTrace] at hy
      rw [absAt_cons_succ] at hy
      have hfit' : ∀ op ∈ ops, op.len ≤ L := fun op hop => hfit op (List.mem_cons_of_mem _ hop)
      by_cases hs : (squeezeMsg t.state t.counter).length ≤ L
      · have hnext : (t.squeeze (liftH G)).2
            = { t with state := G (t.key, ⟨squeezeMsg t.state t.counter, hs⟩), counter := t.counter + 1 } := by
          simp only [Tr.squeeze, liftH, hs, ↓reduceDIte]
        rw [hnext] at hy
        obtain ⟨e, he, h1⟩ := jOpsOC_absIn G absOf k habs
          { t with state := G (t.key, ⟨squeezeMsg t.state t.counter, hs⟩), counter := t.counter + 1 } ops hk hfit' j y hy
        rw [jOpsOC, dite_eq_left_of_eq_true (eq_true hs)]
        simp only [OC.runLog]
        exact ⟨e, List.mem_cons_of_mem _ he, h1⟩
      · have hnext : (t.squeeze (liftH G)).2 = { t with state := zeroDig, counter := t.counter + 1 } := by
          simp only [Tr.squeeze, liftH, hs, ↓reduceDIte]
        rw [hnext] at hy
        obtain ⟨e, he, h1⟩ := jOpsOC_absIn G absOf k habs
          { t with state := zeroDig, counter := t.counter + 1 } ops hk hfit' j y hy
        rw [jOpsOC, dite_eq_right_of_eq_false (eq_false hs)]
        exact ⟨e, he, h1⟩

/-- **The code chain's reader reads every absorb message under the run key** (`L < 2^64`). -/
theorem absOfC_absorb (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (st : Dig) (l x : List UInt8)
    (h : (absorbMsg st l x).length ≤ L) :
    Block.absOfC (chainEncB key domain hs L hL) (key, ⟨absorbMsg st l x, h⟩) = some x := by
  have hlen : 48 + l.length + x.length ≤ L := by rw [← absorbMsg_len]; exact h
  exact absOfC_absorbMsg4 key domain hs hL _ st l x rfl rfl ⟨by omega, by omega⟩ hlen

end Abs

/-! ## 2. The kinds' facts at logs cut alike -/

section Kinds

variable {Lq : ℕ} {α : Type} {tr : (QB Lq → Dig) → α → List (TItem × Dig)}

theorem forall₂_mem {β γ : Type} {R : β → γ → Prop} {l₁ : List β} {l₂ : List γ} (h : List.Forall₂ R l₁ l₂)
    {c : β} (hc : c ∈ l₁) : ∃ c' ∈ l₂, R c c' := by
  induction h with
  | nil => cases hc
  | cons hab _ ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨c', hc'', hr⟩ := ih hc'
      exact ⟨c', List.mem_cons_of_mem _ hc'', hr⟩

/-- **A kind's doomed entrant at a log is one at every log cut alike at the trace.** -/
theorem kr_dm_cutEq (K : KindRun tr) (n : ℕ) (P P' : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : CutEq (Block.absOfC K.RC.C) τ P P') (hd : K.Dm n P τ) : K.Dm n P' τ := by
  obtain ⟨i, hi, c, hc, he⟩ := hd
  obtain ⟨c', hc', hag⟩ := forall₂_mem (K.hcut i P P' τ h) hc
  exact ⟨i, hi, c', hc', hag.1.mp he⟩

/-- **A kind alive at a log is alive at every log cut alike at the trace.** -/
theorem kr_al_cutEq (K : KindRun tr) (n : ℕ) (P P' : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : CutEq (Block.absOfC K.RC.C) τ P P') (ha : K.Al n P τ) : K.Al n P' τ := by
  intro i hi k c hc
  rcases forall₂_getElem? (K.hcut i P P' τ h) k with ⟨_, h2⟩ | ⟨x, y, h1, h2, hxy⟩
  · rw [h2] at hc
    cases hc
  · rw [h2] at hc
    obtain rfl := Option.some.inj hc
    exact hxy.2.mp (ha i hi k x h1)

end Kinds

/-! ## 3. The extraction facts at an extended log -/

section Ext

variable (tag : MTag) {L : ℕ} (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **The cut at a root absorbed in `P` is the same on `P ++ X`.** -/
theorem cutO_app (absOf : QB L → Option (List UInt8)) (hdr : List (TItem × Dig)) (i : ℕ) (r : List UInt8)
    (habs : Block.absAt hdr i = some r) (P X : List (QB L × Dig)) (hP : ∃ e ∈ P, absOf e.1 = some r) :
    Block.cutO absOf (Block.absAt hdr i) (P ++ X) = Block.cutO absOf (Block.absAt hdr i) P := by
  rw [habs]
  exact cutAt_append absOf r P X hP

/-- **`RhXOkS` moves to an extended log** once the root is absorbed in `P` (at the header's position). -/
theorem rhXOkS_app (g : RkGeo) (P X : List (QB L × Dig)) (G : QB L → Dig) (hdr : List (TItem × Dig))
    (zo : Block.OpeningZk) (root : Dig) (habs : Block.absAt hdr g.ipos = some root.toList)
    (hP : ∃ e ∈ P, Block.absOfC (chainEncB key domain hs L hL) e.1 = some root.toList)
    (h : RhXOkS tag L h64 key domain hs hL g P G hdr zo root) : RhXOkS tag L h64 key domain hs hL g (P ++ X) G hdr zo root := by
  intro k h1 h2 h3 h4 h5
  have e := cutO_app (Block.absOfC (chainEncB key domain hs L hL)) hdr g.ipos root.toList habs P X hP
  show ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt.cxS tag L h64 g.h g.rows
      (Block.cutO (Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr g.ipos) (P ++ X)) _ _ = _
  rw [e]
  exact h k h1 h2 h3 h4 h5

/-- **`RhXMOkS` moves to an extended log** once the mask root is absorbed in `P` (at `mpos`). -/
theorem rhXMOkS_app (S mpos : ℕ) (P X : List (QB L × Dig)) (G : QB L → Dig) (hdr : List (TItem × Dig)) (tM : Tr)
    (mo : Block.MaskOpening) (root : Dig) (habs : Block.absAt hdr mpos = some root.toList)
    (hP : ∃ e ∈ P, Block.absOfC (chainEncB key domain hs L hL) e.1 = some root.toList)
    (h : RhXMOkS tag L h64 key domain hs hL S mpos P G hdr tM mo) :
    RhXMOkS tag L h64 key domain hs hL S mpos (P ++ X) G hdr tM mo := by
  intro j hj
  have e := cutO_app (Block.absOfC (chainEncB key domain hs L hL)) hdr mpos root.toList habs P X hP
  show ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt.colsG (ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt.cxS tag L h64) S
      (Block.cutO (Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr mpos) (P ++ X)) _ _ = _
  rw [e]
  exact h j hj

/-- **`RhXOkCS` moves to an extended log** once the endpoint root is read (under `rd`) from a query of `P`. -/
theorem rhXOkCS_app (rd : List UInt8 → Option Dig) (g : RkGeo) (hr : 32 + 8 * g.rows ≤ L) (P X : List (QB L × Dig))
    (G : QB L → Dig) (hdr : List (TItem × Dig)) (zo : Block.OpeningZk) (root : Dig)
    (habs : (Block.absAt hdr g.ipos).bind rd = some root)
    (hP : ∃ e ∈ P, absMOf L key domain hs hL rd e.1 = some root)
    (h : RhXOkCS tag L h64 key domain hs hL rd g hr P G hdr zo root) :
    RhXOkCS tag L h64 key domain hs hL rd g hr (P ++ X) G hdr zo root := by
  intro hc k h1 h2 h3 h4 h5
  have e : ∀ j, epxHnS tag L h64 key domain hs hL rd g.h g.ipos g.rows hr (P ++ X) hdr j
      = epxHnS tag L h64 key domain hs hL rd g.h g.ipos g.rows hr P hdr j := by
    intro j
    unfold epxHnS epxAtS
    rw [habs]
    dsimp only
    rw [cutAt_append _ root P X hP]
  rw [e]
  exact h hc k h1 h2 h3 h4 h5

end Ext

/-! ## 4. `inPreD` on a decoded segment 0: its run, its log, its absorbs -/

section Pre

variable {L : ℕ} {Bytes InSeg : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op)
  (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))

/-- **An `inPreD` run whose segment 0 decodes to `d` runs its continuation at the explicit prefix output.** -/
theorem inPreD_runE {β : Type} (segs : List Bytes) (dflt : β)
    (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β)
    (G : QB L → Dig) (raw0 : Bytes) (h0 : segs[0]? = some raw0) (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d) :
    (inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).run G
      = (cont (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) d
          ((jcOpsN (L := L) (2 + inLen) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
              (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
                ++ inOps d.1)).run G,
            hdr ++ jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
              ++ inOps d.1)).run G := by
  have hnew : (jcNewOC (L := L) domain key).run G = Tr.newKeyed (liftH G) domain key := jcNewOC_run domain key G
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).run G
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr := jOpsOC_run G _ hdr
  unfold inPreD
  rw [OC.run_bind, hnew, OC.run_bind, hops0]
  simp only [h0]
  rw [OC.run_bind, OC.run_bind, hd]
  simp only
  rw [OC.run_bind]

/-- **Its log, explicitly**: the fresh transcript's, the header's, the position tag's, the decoder's, the capped IN-C
replay's, then the continuation's. -/
theorem inPreD_logE {β : Type} (segs : List Bytes) (dflt : β)
    (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β)
    (G : QB L → Dig) (raw0 : Bytes) (h0 : segs[0]? = some raw0) (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d) :
    ((inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).runLog G).2
      = ((jcNewOC (L := L) domain key).runLog G).2
        ++ (((jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).runLog G).2
        ++ (((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).runLog G).2
        ++ (((decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
              ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).runLog G).2
        ++ (((jcOpsN (L := L) (2 + inLen) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
              (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
                ++ inOps d.1)).runLog G).2
        ++ ((cont (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr) d
          ((jcOpsN (L := L) (2 + inLen) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
              (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
                ++ inOps d.1)).run G,
            hdr ++ jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
              ++ inOps d.1)).runLog G).2)))) := by
  have hnew : (jcNewOC (L := L) domain key).run G = Tr.newKeyed (liftH G) domain key := jcNewOC_run domain key G
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).run G
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr := jOpsOC_run G _ hdr
  unfold inPreD
  rw [OC.runLog_bind, hnew, OC.runLog_bind, hops0]
  simp only [h0]
  rw [OC.runLog_bind, OC.runLog_bind, hd]
  simp only
  rw [OC.runLog_bind]

/-- **EVERY `inPreD` RUN ON A DECODED SEGMENT 0 ABSORBS EVERY ABSORB OF THE HEADER-AND-IN-C TRACE** (operations within
`L` bytes, the IN-C operations `inLen` long, `L < 2^64`). -/
theorem inPreD_absIn (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hL64 : L < 2 ^ 64) {β : Type} (segs : List Bytes) (dflt : β)
    (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β)
    (G : QB L → Dig) (raw0 : Bytes) (h0 : segs[0]? = some raw0) (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d)
    (hfH : ∀ op ∈ hdr, op.len ≤ L)
    (hfO : ∀ op ∈ jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
      ++ inOps d.1, op.len ≤ L)
    (hlen : (inOps d.1).length = inLen) :
    AbsIn (Block.absOfC (chainEncB key domain hs L hL))
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
          ++ inOps d.1)))
      ((inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).runLog G).2 := by
  rw [inPreD_logE domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont G raw0 h0 d hd,
    Block.opTrace_append]
  have habs := absOfC_absorb key domain hs hL hL64
  refine absIn_append _ _ _ _ ?_ ?_
  · refine absIn_mono _ _ _ _ (fun e he => ?_) (jOpsOC_absIn G _ key habs _ hdr rfl hfH)
    exact List.mem_append_right _ (List.mem_append_left _ he)
  · have htk : (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
        ++ inOps d.1).take (2 + inLen)
        = jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1 ++ inOps d.1 := by
      apply List.take_of_length_le
      rw [List.length_append, hlen]
      simp [jBindOps]
    have hk : (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr).key = key := by
      rw [runOps_key4]
      rfl
    have h2 := jOpsOC_absIn G _ key habs _ _ hk hfO
    refine absIn_mono _ _ _ _ (fun e he => ?_) h2
    have he' : e ∈ ((jcOpsN (L := L) (2 + inLen) (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)
        (jBindOps (stmtD0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))) d.2.1
          ++ inOps d.1)).runLog G).2 := by
      unfold jcOpsN
      rw [htk]
      exact he
    simp only [List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he'))))

end Pre

/-! ## Non-vacuity -/

/-- `AbsIn` holds at the empty trace for every log (and `CutEq` follows); failure control: at a one-absorb trace it
fails on the empty log. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ AbsIn (L := 64) (fun _ => some []) [(TItem.absorb [] [], zeroDig)] []
  honestAccepts _ := ∀ (P X : List (QB 64 × Dig)),
    AbsIn (L := 64) (fun _ => some []) [] P ∧ CutEq (fun _ : QB 64 => some ([] : List UInt8)) [] (P ++ X) P

theorem absIn_fail : ¬ AbsIn (L := 64) (fun _ => some []) [(TItem.absorb [] [], zeroDig)] [] := by
  intro h
  obtain ⟨e, he, -⟩ := h 0 [] rfl
  cases he

theorem absIn_nil (P X : List (QB 64 × Dig)) :
    AbsIn (L := 64) (fun _ => some []) [] P ∧ CutEq (fun _ : QB 64 => some ([] : List UInt8)) [] (P ++ X) P := by
  have h0 : AbsIn (L := 64) (fun _ => some []) [] P := by
    intro i x hx
    rw [absAt_nil] at hx
    cases hx
  exact ⟨h0, cutEq_of_absIn _ [] P X h0⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), absIn_fail, absIn_nil⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg
