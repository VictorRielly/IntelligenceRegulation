/-
Route (b1), D110, item 2c, step 2: the tower verifier's chain lists, built from each later rung's position information
(`B1Later.LInfo`).

The prover's later rung re-runs its own replay (`QLAuth.replayOC`) as `reaskL list replay`, whose fresh tail (the
replay's queries past the list) it logs at the info's tail start. The tower verifier's chain (`B1TOCChain.laterChainT`)
asks the SAME replay again; its list is the rung's list followed by the tail's positions. Here:

* **`reaskOk_of_honest`** (the converse of `honest_reaskL`: an honest re-asking twin names the right points);
  `honest_obindC_some`, `honest_bindC_path` (honesty of a bind passes to the continuation on the path taken);
  **`chainOk_of`** (a computation re-run as `reaskL ps A`, whose fresh tail the stage logged from the count `t`, is
  re-asked honestly by `ps` followed by `t, t + 1, …` at every longer log);
* **`proveLaterT_replayOk`** (on success the rung's list re-asks the replay honestly at the log after the rung; the
  next rung's root is the next commitment's root), **`proveLaterT_chainOk`**;
* **`proveBaseLineT_baseOk`** (the same for the BASE line, with its fresh log ending in the check's fresh tail at the
  info's tail start), **`proveBaseLineT_chainOk`**;
* `chainL i n` (a stage's list then `n` tail positions) and **`honest_laterChainT_suffix`**: at every log extending
  the log after the suffix (`B1Suffix.proveSuffixT`), the tower verifier's chain twin (`B1TOCChain.laterChainT`) with
  the lists `chainL` of the three infos at the part budgets is honest and adds no fresh point on any oracle.

Fixture (`nonVacuity`): an honest re-asking twin of a one-query computation names its point; failure control: the
same list at a log holding another query does not name it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Suffix

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1SuffixChain

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayOC verifyBaseOC replayB baseB)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCChain (laterChainT honest_laterChainT rlog_laterChainT_nil)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (BaseCoins)
open ZK60.Lib.SegmentRun.JPrivacy.B1Suffix (proveBaseLineT proveSuffixT SInfo)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (LInfo proveLaterT proveLaterT_some b1_run_ret b1_rlog_ret)

/-! ## 1. Honest twins name the right points -/

section Gen

variable {Q D α β : Type} [Inhabited Q]

/-- **An honest re-asking twin names the right points** (the converse of `honest_reaskL`). -/
theorem reaskOk_of_honest (H : Q → D) : ∀ (ps : List ℕ) (A : OC Q D α) (log : List Q),
    Honest H (reaskL ps A) log → ReaskOk H ps A log
  | _, .ret _, _, _ => fun i _ hiA => absurd hiA (by simp [OC.queries, OC.runLog])
  | [], .ask _ _, _, _ => fun i hi => absurd hi (by simp)
  | p :: ps, .ask q k, log, h => by
    obtain ⟨h1, h2, h3⟩ := h
    intro i hi hiA
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, OC.queries_ask, List.getD_cons_zero]
      exact ⟨h1, h2⟩
    | succ i =>
      have := reaskOk_of_honest H ps (k (H q)) log h3 i (by simp at hi; omega)
        (by rw [OC.queries_ask, List.length_cons] at hiA; omega)
      simpa [OC.queries_ask] using this

/-- Honesty of a stopping bind passes to the continuation on the path taken; its fresh log splits there. -/
theorem honest_obindC_some (H : Q → D) (t : TOC Q D (Option α)) (c : ℕ) (k : α → ℕ → TOC Q D (Option β))
    (log : List Q) (a : α) (ha : t.run H = some a) (h : Honest H (obindC t c k) log) :
    Honest H (k a (c + (rlog H t).length)) (log ++ rlog H t) ∧
      rlog H (obindC t c k) = rlog H t ++ rlog H (k a (c + (rlog H t).length)) := by
  refine ⟨((honest_obindC H t c k log).mp h).2 a ha, ?_⟩
  rw [rlog_obindC, ha, Option.map_some, Option.getD_some]

/-- Honesty of a plain bind passes to the continuation; its fresh log splits there. -/
theorem honest_bindC_path (H : Q → D) (t : TOC Q D α) (c : ℕ) (k : α → ℕ → TOC Q D β) (log : List Q)
    (h : Honest H (bindC t c k) log) :
    Honest H (k (t.run H) (c + (rlog H t).length)) (log ++ rlog H t) ∧
      rlog H (bindC t c k) = rlog H t ++ rlog H (k (t.run H) (c + (rlog H t).length)) :=
  ⟨((honest_bindC H t c k log).mp h).2, rlog_bindC H t c k⟩

/-- **The chain re-asks a computation re-run earlier**: if the twin's list `ps` re-asks `A` honestly at the log after
the stage and the stage's fresh log ends with `A`'s fresh tail starting at the count `t`, then at every longer log the
list followed by `t, t + 1, …, t + n - 1` re-asks `A` honestly. -/
theorem chainOk_of (H : Q → D) (ps : List ℕ) (A : OC Q D α) (log rl pre logF : List Q) (c t n : ℕ)
    (hc : log.length = c) (hR : ReaskOk H ps A (log ++ rl)) (hrl : rl = pre ++ (OC.queries H A).drop ps.length)
    (ht : t = c + pre.length) (hpre : log ++ rl <+: logF) :
    ReaskOk H (ps ++ (List.range n).map (t + ·)) A logF := by
  refine reaskOk_again H ps A _ logF t n hR hpre fun i hi => ?_
  have h1 : (log ++ rl)[t + i]? = ((OC.queries H A).drop ps.length)[i]? := by
    rw [hrl, show log ++ (pre ++ (OC.queries H A).drop ps.length) = (log ++ pre) ++ (OC.queries H A).drop ps.length by
      simp only [List.append_assoc]]
    exact ZK60.Lib.SegmentRun.JPrivacy.B1Later.b1_getElem?_off _ _ _ i (by rw [List.length_append, hc, ht])
  obtain ⟨u, rfl⟩ := hpre
  have hs : t + i < (log ++ rl).length := by
    rw [hrl, List.length_append, List.length_append, hc, ht]
    omega
  rw [List.getElem?_append_left hs]
  exact h1

theorem b1_pre5 (log a b c d e D : List Q) :
    log ++ a ++ b ++ c ++ d ++ e <+: log ++ (a ++ (b ++ (c ++ (d ++ (e ++ (D ++ [])))))) :=
  ⟨D, by simp only [List.append_assoc, List.append_nil]⟩

theorem b1_pre6 (log a b c d e f D : List Q) :
    log ++ a ++ b ++ c ++ d ++ e ++ f <+: log ++ (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (D ++ []))))))) :=
  ⟨D, by simp only [List.append_assoc, List.append_nil]⟩

theorem b1_split6 (a b c d e f D E : List Q) (hE : E = []) :
    a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (D ++ E)))))) = (a ++ b ++ c ++ d ++ e ++ f) ++ D := by
  subst hE
  simp only [List.append_assoc, List.append_nil]

end Gen

/-! ## 2. The later rung's replay, re-asked -/

section Later

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The rung's list re-asks the replay honestly** at the log after the rung. -/
theorem proveLaterT_replayOk (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) (x : (LaterP × Committed × Batch) × LInfo)
    (log : List (QB L)) (hH : Honest G (proveLaterT lo tags nttLog T data batch coins offD cL c) log)
    (h : (proveLaterT lo tags nttLog T data batch coins offD cL c).run G = some x) :
    ReaskOk G x.2.2.1 (replayOC lo tags nttLog T data.oracle.root batch x.1.1)
      (log ++ rlog G (proveLaterT lo tags nttLog T data batch coins offD cL c)) ∧
      x.1.1.nextRoot = x.1.2.1.oracle.root := by
  unfold proveLaterT at hH h ⊢
  split_ifs at hH h ⊢ with g
  swap
  · exact absurd h (by simp [TOC.run])
  rw [run_obindC] at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hH, e1⟩ := honest_obindC_some G _ c _ log r hr hH
  rw [e1]
  rw [run_obindC, run_ofOC] at h
  obtain ⟨next, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hH, e2⟩ := honest_obindC_some G _ _ _ _ next (by rw [run_ofOC]; exact hA) hH
  rw [e2]
  obtain ⟨hH, e3⟩ := honest_bindC_path G _ _ _ _ hH
  rw [e3]
  rw [run_ofOC] at hH ⊢
  rw [run_bindC, run_ofOC, run_obindC, run_ofOC] at h
  obtain ⟨r2, hr2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hH, e4⟩ := honest_obindC_some G _ _ _ _ r2 (by rw [run_ofOC]; exact hr2) hH
  rw [e4]
  rw [run_obindC, b1_run_ret] at h
  obtain ⟨cols, hcols, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hH, e5⟩ := honest_obindC_some G _ _ _ _ cols (by rw [b1_run_ret]; exact hcols) hH
  rw [e5]
  rw [run_obindC, run_reaskL] at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  have hR := reaskOk_of_honest G _ _ _ ((honest_obindC G _ _ _ _).mp hH).1
  obtain ⟨-, e6⟩ := honest_obindC_some G _ _ _ _ b (by rw [run_reaskL]; exact hb) hH
  rw [e6, b1_rlog_ret]
  rw [b1_run_ret] at h
  have hx := Option.some.inj h
  subst hx
  exact ⟨reaskOk_mono G _ _ _ _ hR (b1_pre5 _ _ _ _ _ _ _), rfl⟩

/-- **The rung's chain list**: at every log extending the log after the rung, the rung's list followed by the positions
`t, …, t + n - 1` (`t` the info's tail start) re-asks the replay honestly. -/
theorem proveLaterT_chainOk (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) (x : (LaterP × Committed × Batch) × LInfo)
    (log : List (QB L)) (hc : log.length = c)
    (hH : Honest G (proveLaterT lo tags nttLog T data batch coins offD cL c) log)
    (h : (proveLaterT lo tags nttLog T data batch coins offD cL c).run G = some x) (n : ℕ) (logF : List (QB L))
    (hpre : log ++ rlog G (proveLaterT lo tags nttLog T data batch coins offD cL c) <+: logF) :
    ReaskOk G (x.2.2.1 ++ (List.range n).map (x.2.2.2 + ·)) (replayOC lo tags nttLog T data.oracle.root batch x.1.1)
      logF := by
  obtain ⟨rf, rc, ra, ri, hrl, -, h2, -, -, -⟩ := proveLaterT_some lo G tags nttLog T data batch coins offD cL c x h
  refine chainOk_of G _ _ log _ (rf ++ rc ++ ra ++ ri) logF c _ n hc
    (proveLaterT_replayOk lo G tags nttLog T data batch coins offD cL c x log hH h).1
    (by rw [hrl]; simp only [List.append_assoc]) (by rw [h2]; simp only [List.length_append]; omega) hpre

end Later

/-! ## 3. The BASE line's check, re-asked -/

section Base

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The BASE list re-asks the BASE check honestly** at the log after the line, whose fresh log ends with the
check's fresh tail at the info's tail start. -/
theorem proveBaseLineT_baseOk (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch)
    (coins : BaseCoins) (offD cL c : ℕ) (x : (BaseP × Tr) × LInfo) (log : List (QB L))
    (hH : Honest G (proveBaseLineT lo tags s data batch coins offD cL c) log)
    (h : (proveBaseLineT lo tags s data batch coins offD cL c).run G = some x) :
    ReaskOk G x.2.2.1 (verifyBaseOC lo tags s data.oracle.root batch x.1.1)
      (log ++ rlog G (proveBaseLineT lo tags s data batch coins offD cL c)) ∧
      ∃ pre, rlog G (proveBaseLineT lo tags s data batch coins offD cL c) =
        pre ++ (OC.queries G (verifyBaseOC lo tags s data.oracle.root batch x.1.1)).drop x.2.2.1.length ∧
        x.2.2.2 = c + pre.length ∧
      (verifyBaseOC lo tags s data.oracle.root batch x.1.1).run G = some x.1.2 := by
  unfold proveBaseLineT at hH h ⊢
  split_ifs at hH h ⊢ with g1 g2
  · rw [run_obindC, run_ofOC] at h
    obtain ⟨mask, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hH, e1⟩ := honest_obindC_some G _ c _ log mask (by rw [run_ofOC]; exact hm) hH
    rw [e1]
    obtain ⟨hH, e2⟩ := honest_bindC_path G _ _ _ _ hH
    rw [e2]
    rw [run_ofOC] at hH ⊢
    rw [run_bindC, run_ofOC, run_obindC, run_ofOC] at h
    obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hH, e3⟩ := honest_obindC_some G _ _ _ _ r1 (by rw [run_ofOC]; exact hr1) hH
    rw [e3]
    obtain ⟨hH, e4⟩ := honest_bindC_path G _ _ _ _ hH
    rw [e4]
    rw [run_ofOC] at hH ⊢
    rw [run_bindC, run_ofOC, run_obindC, run_ofOC] at h
    obtain ⟨r2, hr2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hH, e5⟩ := honest_obindC_some G _ _ _ _ r2 (by rw [run_ofOC]; exact hr2) hH
    rw [e5]
    rw [run_obindC, b1_run_ret] at h
    obtain ⟨cols, hcols, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hH, e6⟩ := honest_obindC_some G _ _ _ _ cols (by rw [b1_run_ret]; exact hcols) hH
    rw [e6]
    rw [run_obindC, run_reaskL] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    have hR := reaskOk_of_honest G _ _ _ ((honest_obindC G _ _ _ _).mp hH).1
    obtain ⟨-, e7⟩ := honest_obindC_some G _ _ _ _ b (by rw [run_reaskL]; exact hb) hH
    rw [e7, rlog_reaskL]
    rw [b1_run_ret] at h
    have hx := Option.some.inj h
    subst hx
    refine ⟨reaskOk_mono G _ _ _ _ hR (b1_pre6 _ _ _ _ _ _ _ _), _, b1_split6 _ _ _ _ _ _ _ _ rfl, ?_, hb⟩
    simp only [List.length_append, b1_rlog_ret, List.length_nil]
    omega
  · exact absurd h (by simp [TOC.run])
  · exact absurd h (by simp [TOC.run])

/-- **The BASE line's chain list**: at every log extending the log after the line, its list followed by the positions
`t, …, t + n - 1` re-asks the BASE check honestly. -/
theorem proveBaseLineT_chainOk (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch)
    (coins : BaseCoins) (offD cL c : ℕ) (x : (BaseP × Tr) × LInfo) (log : List (QB L)) (hc : log.length = c)
    (hH : Honest G (proveBaseLineT lo tags s data batch coins offD cL c) log)
    (h : (proveBaseLineT lo tags s data batch coins offD cL c).run G = some x) (n : ℕ) (logF : List (QB L))
    (hpre : log ++ rlog G (proveBaseLineT lo tags s data batch coins offD cL c) <+: logF) :
    ReaskOk G (x.2.2.1 ++ (List.range n).map (x.2.2.2 + ·)) (verifyBaseOC lo tags s data.oracle.root batch x.1.1)
      logF := by
  obtain ⟨hR, pre, hrl, ht, -⟩ := proveBaseLineT_baseOk lo G tags s data batch coins offD cL c x log hH h
  exact chainOk_of G _ _ log _ pre logF c _ n hc hR hrl ht hpre

end Base

/-! ## 4. The tower verifier's chain lists from the suffix -/

section Chain

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **A chain list**: a stage's re-run list followed by `n` positions from its fresh tail's start. -/
def chainL (i : LInfo) (n : ℕ) : List ℕ := i.2.1 ++ (List.range n).map (i.2.2 + ·)

theorem chainL_length_ge (i : LInfo) (n : ℕ) : n ≤ (chainL i n).length := by
  simp [chainL]

theorem b1_pfx1 {Q : Type} (log a b d E : List Q) : log ++ a <+: log ++ (a ++ (b ++ (d ++ E))) :=
  ⟨b ++ (d ++ E), by simp only [List.append_assoc]⟩

theorem b1_pfx2 {Q : Type} (log a b d E : List Q) : log ++ a ++ b <+: log ++ (a ++ (b ++ (d ++ E))) :=
  ⟨d ++ E, by simp only [List.append_assoc]⟩

theorem b1_pfx3 {Q : Type} (log a b d E : List Q) : log ++ a ++ b ++ d <+: log ++ (a ++ (b ++ (d ++ E))) :=
  ⟨E, by simp only [List.append_assoc]⟩

/-- **The tower verifier's chain re-asks the prover's suffix**: at every log extending the log after the suffix
(`proveSuffixT`), the chain's twin with the lists built from the three infos (`chainL` at the part budgets) is honest
and adds no fresh point on any oracle. -/
theorem honest_laterChainT_suffix (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (offD cL c : ℕ) (sx : (LaterTail × Tr) × SInfo)
    (log : List (QB L)) (hc : log.length = c)
    (hH : Honest G (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c) log)
    (h : (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c).run G = some sx) (logF : List (QB L))
    (hpre : log ++ rlog G (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c) <+: logF) :
    Honest G (laterChainT lo tags nttLog Gm w2.oracle.root b2 sx.1.1
        (chainL sx.2.1 (replayB lo.bd ⟨Gm.w2, Gm.w3⟩)) (fun _ => chainL sx.2.2.1 (replayB lo.bd ⟨Gm.w3, Gm.w4⟩))
        (fun _ => chainL sx.2.2.2 (baseB lo.bd Gm.w4))) logF ∧
      rlog G (laterChainT lo tags nttLog Gm w2.oracle.root b2 sx.1.1
        (chainL sx.2.1 (replayB lo.bd ⟨Gm.w2, Gm.w3⟩)) (fun _ => chainL sx.2.2.1 (replayB lo.bd ⟨Gm.w3, Gm.w4⟩))
        (fun _ => chainL sx.2.2.2 (baseB lo.bd Gm.w4))) = [] := by
  refine ⟨?_, rlog_laterChainT_nil lo G tags nttLog Gm _ b2 _ _ _ _ (chainL_length_ge _ _)
    (fun _ => chainL_length_ge _ _) (fun _ => chainL_length_ge _ _)⟩
  unfold proveSuffixT at hH h hpre
  rw [run_obindC] at h
  obtain ⟨x2, hx2, h⟩ := Option.bind_eq_some_iff.mp h
  have hH2 := ((honest_obindC G _ _ _ _).mp hH).1
  obtain ⟨hH, e1⟩ := honest_obindC_some G _ c _ log x2 hx2 hH
  rw [e1] at hpre
  rw [run_obindC] at h
  obtain ⟨x3, hx3, h⟩ := Option.bind_eq_some_iff.mp h
  have hH3 := ((honest_obindC G _ _ _ _).mp hH).1
  obtain ⟨hH, e2⟩ := honest_obindC_some G _ _ _ _ x3 hx3 hH
  rw [e2] at hpre
  rw [run_obindC] at h
  obtain ⟨x4, hx4, h⟩ := Option.bind_eq_some_iff.mp h
  have hH4 := ((honest_obindC G _ _ _ _).mp hH).1
  obtain ⟨-, e3⟩ := honest_obindC_some G _ _ _ _ x4 hx4 hH
  rw [e3] at hpre
  rw [b1_run_ret] at h
  have hx := Option.some.inj h
  subst hx
  obtain ⟨_, _, _, _, -, -, -, -, -, hb3⟩ :=
    proveLaterT_some lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c x2 hx2
  have hr2 := (proveLaterT_replayOk lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c x2 log hH2
    hx2).2
  obtain ⟨_, _, _, _, -, -, -, -, -, hb4⟩ := proveLaterT_some lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ x2.1.2.1 x2.1.2.2
    coins.thirdSwitch x2.2.1 cL _ x3 hx3
  have hr3 := (proveLaterT_replayOk lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ x2.1.2.1 x2.1.2.2 coins.thirdSwitch x2.2.1 cL _
    x3 _ hH3 hx3).2
  refine honest_laterChainT lo G tags nttLog Gm w2.oracle.root b2 _ _ _ _ logF ?_ ?_ ?_
  · exact proveLaterT_chainOk lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c x2 log hc hH2 hx2 _
      logF ((b1_pfx1 _ _ _ _ _).trans hpre)
  · intro b3 hb
    obtain rfl : x2.1.2.2 = b3 := Option.some.inj (hb3.symm.trans hb)
    have := proveLaterT_chainOk lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ x2.1.2.1 x2.1.2.2 coins.thirdSwitch x2.2.1 cL _ x3 _
      (by rw [List.length_append, hc]) hH3 hx3 (replayB lo.bd ⟨Gm.w3, Gm.w4⟩) logF ((b1_pfx2 _ _ _ _ _).trans hpre)
    rw [← hr2] at this
    exact this
  · intro b3 b4 hb hb'
    obtain rfl : x2.1.2.2 = b3 := Option.some.inj (hb3.symm.trans hb)
    have hb'' : (replayOC lo tags nttLog ⟨Gm.w3, Gm.w4⟩ x2.1.2.1.oracle.root x2.1.2.2 x3.1.1).run G = some b4 := by
      rw [← hr2]
      exact hb'
    obtain rfl : x3.1.2.2 = b4 := Option.some.inj (hb4.symm.trans hb'')
    have := proveBaseLineT_chainOk lo G tags Gm.w4 x3.1.2.1 x3.1.2.2 coins.base x3.2.1 cL _ x4 _
      (by simp only [List.length_append, hc]) hH4 hx4 (baseB lo.bd Gm.w4) logF ((b1_pfx3 _ _ _ _ _).trans hpre)
    rw [← hr3] at this
    exact this

end Chain

/-! ## 5. Fixture and failure fixture -/

section NonVac

/-- A one-query computation. -/
def b1scA : OC TQ Bool Bool := .ask (0, true, true) fun d => .ret d

theorem b1sc_honest : Honest (fun _ => true) (reaskL [0] b1scA) [(0, true, true)] := by
  simp [reaskL, b1scA, Honest]

/-- **Fixture**: the honest re-asking twin names its point. -/
theorem b1sc_ok : ReaskOk (fun _ => true) [0] b1scA [(0, true, true)] :=
  reaskOk_of_honest _ _ _ _ b1sc_honest

/-- **Failure control**: at a log holding another query the list does not name the computation's query. -/
theorem b1sc_fail : ¬ ReaskOk (fun _ => true) [0] b1scA [(1, true, true)] := by
  intro h
  have := (h 0 (by simp) (by simp [b1scA, OC.queries_ask])).2
  revert this
  simp [b1scA, OC.queries_ask]

/-- The chain list of a stage with list `[0]` and tail start `1`, two tail positions. -/
theorem b1sc_chainL : chainL (0, [0], 1) 2 = [0, 1, 2] := rfl

/-- **Non-vacuity**: an honest re-asking twin names its point (the chain's base case) and the chain list appends the
tail positions; the failure control: at a log holding another query the list names nothing right. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List TQ
  premises log := log = [(0, true, true)]
  honestAccepts log := (ReaskOk (fun _ => true) [0] b1scA log ∧ chainL (0, [0], 1) 2 = [0, 1, 2]) ∧
    ¬ ReaskOk (fun _ => true) [0] b1scA [(1, true, true)]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[(0, true, true)], rfl, ⟨b1sc_ok, b1sc_chainL⟩, b1sc_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1SuffixChain
