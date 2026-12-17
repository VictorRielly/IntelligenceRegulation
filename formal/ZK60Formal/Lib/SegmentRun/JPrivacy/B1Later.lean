/-
Route (b1), D110, item 2c: the tagged twin of a later tower rung's prover (`QLTowerP.proveLaterOC`).

The prover folds the rows (`QLFold.proveMaskedFoldOC`: the prefix `laterT0` and `ε`, the rounds, then its own re-read of
the rounds), commits the next rung (`afterSwitchOC`), absorbs the next root, draws the positions, reads the columns
from the stored tree and re-runs the later rung's verifier (`QLAuth.replayOC`) on its own proof. In the twin every
query the prover asks first is a fresh point; the fold's re-read and the replay are re-asks:

* **`maskedFoldT`** (the fold's twin; the re-read re-asks the rounds' block, read off the counts): `toOC_maskedFoldT`
  (it forgets to `proveMaskedFoldOC`), **`honest_maskedFoldT`** (honest at every oracle), **`maskedFoldT_some`** (on
  success: the prefix and the rounds returned, the fold's result, and its fresh log = the prefix's log ++ the rounds'
  log);
* `laterStartOC_some`, `laterStartOC_queries` (the prefix = `laterT0`'s absorbs then `ε`), `jcLaterT0OC_maskSum`
  (`laterT0` reads the proof only through its mask sum);
* **`proveLaterT`** (the rung's twin; it returns, next to the result, `LInfo`: the next tree's log offset, the list the
  replay re-asks, the count where the replay's fresh tail starts), **`fgt_proveLaterT`** (it forgets to
  `proveLaterOC`, no premise), **`honest_proveLaterT`** (honest at every oracle, given the data tree's position and
  leaf count: the transcript part re-asks the prover's fold block and its absorb-and-positions block, the columns
  re-ask the data tree), **`proveLaterT_info`** (on success: the info's offset, list and tail start, the fresh log, and
  the next commitment's tree at the offset: what the next rung's honesty needs).

Fixture (`nonVacuity`): the list of a rung with a one-entry fold block, a one-entry absorb block and no column re-asks
fits a four-entry log with the commitment between the two blocks; failure control: the one block `0, 1` does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCProd
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCFold
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCJoint
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTowerP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Later

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run obind_queries queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFold (makeRoundsOC replayFoldOC foldInit proveMaskedFoldOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerP (laterStartOC afterSwitchOC proveLaterOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcLaterT0OC jcLaterT0Ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcAbOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk colsPs opening_colOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (ListOk listOk_append listOk_range)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCReplay (rpPQ rpFold rpAb)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCJoint (replayOC_reaskOkL)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCFold (foldRounds_eq_makeRounds replayFoldOC_reaskOk replayFoldOC_queries_eq)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

/-! ## 1. Lists -/

section Lists

variable {Q : Type}

theorem b1_getElem?_off (pre post : List Q) (o i : ℕ) (ho : pre.length = o) : (pre ++ post)[o + i]? = post[i]? := by
  subst ho
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem b1_getElem?_pre (pre post : List Q) (i : ℕ) (hi : i < pre.length) : (pre ++ post)[i]? = pre[i]? :=
  List.getElem?_append_left hi

end Lists

theorem b1_rlog_ret {Q D α : Type} (H : Q → D) (a : α) : rlog H (ret a : TOC Q D α) = [] := rfl

theorem b1_run_ret {Q D α : Type} (H : Q → D) (a : α) : (ret a : TOC Q D α).run H = a := rfl

/-! ## 2. The fold's twin -/

section Fold

variable {L : ℕ}

/-- **The fold's twin**: the prefix and the rounds fresh, the re-read re-asking the rounds' block `m0, …, m1 - 1`. -/
def maskedFoldT (s : Shp) (coeff data pads u : List Fp2) (startOC : Fp2 → OC (QB L) Dig (Option (Fp2 × Fp2 × Tr)))
    (c : ℕ) : TOC (QB L) Dig (Option (FoldP × RoundState)) :=
  if (s.rows > 1 ∧ s.width > 0 ∧ s.pads > 0 ∧ coeff.length = s.rows * s.width ∧
      data.length = s.rows * s.width ∧ pads.length = s.rows * s.pads ∧ u.length = s.maskWords) then
    if (coeff ++ data ++ pads ++ u).all canon = true then
      obindC (ofOC (startOC (maskCubeSum s.rowVars u))) c fun r0 m0 =>
        obindC (ofOC (makeRoundsOC s.rowVars u r0.1 s.rowVars (foldInit s coeff data pads r0.2.1 r0.2.2))) m0
          fun r1 m1 =>
          obindC (reaskL ((List.range (m1 - m0)).map (m0 + ·))
              (replayFoldOC (foldInit s coeff data pads r0.2.1 r0.2.2) r1.2 r1.1)) m1 fun next _ =>
            ret (if next.data.length = s.width ∧ next.pads.length = s.pads then
              some (⟨maskCubeSum s.rowVars u, r1.1⟩, next) else none)
    else ret none
  else ret none

theorem toOC_maskedFoldT (s : Shp) (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB L) Dig (Option (Fp2 × Fp2 × Tr))) (c : ℕ) :
    toOC (maskedFoldT s coeff data pads u startOC c) = proveMaskedFoldOC s coeff data pads u startOC := by
  unfold maskedFoldT proveMaskedFoldOC
  split_ifs
  · refine toOC_obindC_eq _ c _ (toOC_ofOC _) fun r0 m0 => ?_
    refine toOC_obindC_eq _ m0 _ (toOC_ofOC _) fun r1 m1 => ?_
    exact toOC_obindC_eq _ m1 _ (toOC_reaskL _ _) fun next _ => rfl
  · rfl
  · rfl

/-- **The fold's twin is honest** at every oracle. -/
theorem honest_maskedFoldT (G : QB L → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB L) Dig (Option (Fp2 × Fp2 × Tr))) (c : ℕ) (log : List (QB L)) (hc : log.length = c) :
    Honest G (maskedFoldT s coeff data pads u startOC c) log := by
  unfold maskedFoldT
  split_ifs
  · rw [honest_obindC]
    refine ⟨honest_ofOC G _ log, fun r0 _ => ?_⟩
    rw [honest_obindC]
    refine ⟨honest_ofOC G _ _, fun r1 hr1 => ?_⟩
    rw [honest_obindC]
    refine ⟨honest_reaskL G _ _ _ ?_, fun _ _ => trivial⟩
    rw [run_ofOC] at hr1
    obtain ⟨words, s'⟩ := r1
    rw [rlog_ofOC, rlog_ofOC, Nat.add_sub_cancel_left]
    refine replayFoldOC_reaskOk G _ _ _ _ _ words s' _ hr1 _ _ fun i hi => ?_
    exact b1_getElem?_off _ _ _ i (by rw [List.length_append, hc])
  · trivial
  · trivial

/-- **The fold on success**: the prefix and the rounds returned, the result, and the fresh log. -/
theorem maskedFoldT_some (G : QB L → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (startOC : Fp2 → OC (QB L) Dig (Option (Fp2 × Fp2 × Tr))) (c : ℕ) (fp : FoldP) (nx : RoundState)
    (h : (maskedFoldT s coeff data pads u startOC c).run G = some (fp, nx)) :
    ∃ r0 words s', (startOC (maskCubeSum s.rowVars u)).run G = some r0 ∧
      (makeRoundsOC (L := L) s.rowVars u r0.1 s.rowVars (foldInit s coeff data pads r0.2.1 r0.2.2)).run G =
        some (words, s') ∧
      fp = ⟨maskCubeSum s.rowVars u, words⟩ ∧ nx.tr = s'.tr ∧
      rlog G (maskedFoldT s coeff data pads u startOC c) = OC.queries G (startOC (maskCubeSum s.rowVars u)) ++
        OC.queries G (makeRoundsOC (L := L) s.rowVars u r0.1 s.rowVars (foldInit s coeff data pads r0.2.1 r0.2.2)) := by
  unfold maskedFoldT at h ⊢
  split_ifs at h ⊢
  · rw [run_obindC, run_ofOC] at h
    rw [rlog_obindC, run_ofOC, rlog_ofOC]
    cases h0 : (startOC (maskCubeSum s.rowVars u)).run G with
    | none =>
      rw [h0] at h
      exact absurd h (by simp)
    | some r0 =>
      rw [h0, Option.bind_some, run_obindC, run_ofOC] at h
      rw [Option.map_some, Option.getD_some, rlog_obindC, run_ofOC, rlog_ofOC]
      cases h1 : (makeRoundsOC (L := L) s.rowVars u r0.1 s.rowVars
          (foldInit s coeff data pads r0.2.1 r0.2.2)).run G with
      | none =>
        rw [h1] at h
        exact absurd h (by simp)
      | some r1 =>
        obtain ⟨words, s'⟩ := r1
        have hq := replayFoldOC_queries_eq G _ _ _ _ _ words s' s' h1
        have hfr := (foldRounds_eq_makeRounds G _ _ _ _ _ words s' h1).2
        have hrr : (replayFoldOC (L := L) (foldInit s coeff data pads r0.2.1 r0.2.2) s' words).run G =
            some { s' with point := s'.point, sum := s'.sum, tr := s'.tr, coeff := s'.coeff } := by
          rw [replayFoldOC, obind_run, hfr]
          rfl
        rw [h1, Option.bind_some, run_obindC, run_reaskL, hrr, Option.bind_some] at h
        rw [Option.map_some, Option.getD_some, rlog_obindC, run_reaskL, hrr, Option.map_some, Option.getD_some,
          rlog_reaskL, hq, List.length_map, List.length_range, Nat.add_sub_cancel_left, List.drop_length]
        rw [b1_rlog_ret]
        rw [b1_run_ret] at h
        split_ifs at h with h3
        · have h' := Prod.mk.inj (Option.some.inj h)
          exact ⟨r0, words, s', rfl, h1, h'.1.symm, by rw [← h'.2], by simp only [List.append_nil]⟩
  · exact absurd h (by simp [TOC.run])
  · exact absurd h (by simp [TOC.run])

end Fold

/-! ## 3. The prefix -/

section Start

variable {L : ℕ}

/-- `laterT0` reads the proof only through its mask sum. -/
theorem jcLaterT0OC_maskSum (T : Trans) (root : Dig) (b : Batch) (p p' : LaterP) (h : p.fold.maskSum = p'.fold.maskSum) :
    jcLaterT0OC (L := L) T root b p = jcLaterT0OC T root b p' := by
  unfold jcLaterT0OC jcLaterT0Ops
  rw [h]

/-- The prefix's log: `laterT0`'s absorbs, then `ε`. -/
theorem laterStartOC_queries (G : QB L → Dig) (T : Trans) (root : Dig) (batch : Batch) (sum : Fp2) :
    OC.queries G (laterStartOC (L := L) T root batch sum) =
      OC.queries G (jcLaterT0OC (L := L) T root batch ⟨root, ⟨sum, []⟩, []⟩) ++
        OC.queries G (jcDrawFieldOC (L := L) ((jcLaterT0OC (L := L) T root batch ⟨root, ⟨sum, []⟩, []⟩).run G)
          batch.allowZero) := by
  rw [laterStartOC, OC.queries_bind, obind_queries]
  cases (jcDrawFieldOC (L := L) ((jcLaterT0OC (L := L) T root batch ⟨root, ⟨sum, []⟩, []⟩).run G)
      batch.allowZero).run G with
  | none => simp
  | some r => simp [queries_ret]

/-- The prefix on success: `ε` drawn after `laterT0`, the target `sum + ε·target`. -/
theorem laterStartOC_some (G : QB L → Dig) (T : Trans) (root : Dig) (batch : Batch) (sum : Fp2)
    (r0 : Fp2 × Fp2 × Tr) (h : (laterStartOC (L := L) T root batch sum).run G = some r0) :
    ∃ eps tr, (jcDrawFieldOC (L := L) ((jcLaterT0OC (L := L) T root batch ⟨root, ⟨sum, []⟩, []⟩).run G)
        batch.allowZero).run G = some (eps, tr) ∧ r0 = (eps, sum.add (eps.mul batch.target), tr) := by
  rw [laterStartOC, OC.run_bind, obind_run] at h
  cases hd : (jcDrawFieldOC (L := L) ((jcLaterT0OC (L := L) T root batch ⟨root, ⟨sum, []⟩, []⟩).run G)
      batch.allowZero).run G with
  | none =>
    rw [hd] at h
    exact absurd h (by simp)
  | some r =>
    rw [hd, Option.bind_some] at h
    exact ⟨r.1, r.2, rfl, (Option.some.inj h).symm⟩

end Start

/-! ## 4. Commitments and openings -/

section Commit

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The next commitment on success**: its log is the tree's log over the committed rows and salts, and its stored
levels are the tree's run. -/
theorem afterSwitchOC_some (G : QB L → Dig) (tags : Role → MTag) (before : Committed) (target : Shp)
    (st : RoundState) (coins : ProverCommit.SwitchCoins) (next : Committed)
    (h : (afterSwitchOC lo tags before target st coins).run G = some next) :
    OC.queries G (afterSwitchOC lo tags before target st coins) =
        OC.queries G (treeOC lo (tags target.role) target next.oracle.rows next.oracle.salts) ∧
      next.oracle.tree = (treeOC lo (tags target.role) target next.oracle.rows next.oracle.salts).run G := by
  unfold afterSwitchOC at h ⊢
  cases hs : ProverCommit.switchPack before.oracle.shape target st before.source.u coins with
  | none =>
    simp only [hs] at h
    exact absurd h (by simp [OC.run])
  | some nx =>
    simp only [hs] at h ⊢
    unfold QLCommit.commitSourceOC at h ⊢
    rw [OC.run_bind] at h
    rw [OC.queries_bind]
    cases ho : (QLCommit.commitRowsOC lo tags target nx coins.salts).run G with
    | none =>
      rw [ho] at h
      exact absurd h (by simp [OC.run])
    | some od =>
      rw [ho] at h
      simp only [OC.run, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hq, ht, -, -⟩ := B1TOCCommit.commitRowsWithOC_of_some lo G tags target target.maskWords nx coins.salts od ho
      refine ⟨?_, ht⟩
      rw [queries_ret, List.append_nil]
      exact hq

/-- **The prover's stored openings are honest openings.** -/
theorem openAt_openOk (data : Committed) : ∀ (pos : List ℕ) (cols : List Opened), openAt data pos = some cols →
    ∀ x ∈ List.zip pos cols, OpenOk data.oracle.rows data.oracle.salts data.oracle.shape data.oracle.tree x.1 x.2.col
  | [], cols, _ => by simp
  | p :: ps, cols, h => by
    unfold openAt at h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as, has, rfl⟩ := h
    obtain ⟨col, hcol, rfl⟩ := Option.map_eq_some_iff.mp ha
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact opening_colOk data.oracle p col hcol
    · exact openAt_openOk data ps as (by unfold openAt; exact has) x hx

end Commit

/-! ## 5. The later rung's twin -/

section Later

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- A later rung's position information: the next tree's log offset, the list the replay re-asks, the count where the
replay's fresh tail starts. -/
abbrev LInfo := ℕ × List ℕ × ℕ

/-- **The replay's list**: the fold block `c, …, m1 - 1` (`laterT0`, `ε`, the rounds), the absorb-and-positions block
`m2, …, m4 - 1`, then the column re-asks against the data tree at `offD`. -/
def laterList (cL : ℕ) (T : Trans) (offD : ℕ) (lv : List (Array Dig)) (c m1 m2 m4 : ℕ) (pos : List ℕ)
    (columns : List Opened) : List ℕ :=
  ((List.range (m1 - c)).map (c + ·) ++ (List.range (m4 - m2)).map (m2 + ·)) ++
    colsPs cL T.src offD lv (List.zip pos columns)

/-- **The later rung's twin**: the fold, the next commitment, the absorb and the positions fresh; the replay re-asks
the fold block, the absorb-and-positions block and the data tree's columns. It returns `LInfo`. -/
def proveLaterT (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed) (batch : Batch)
    (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) :
    TOC (QB L) Dig (Option ((LaterP × Committed × Batch) × LInfo)) :=
  if (data.oracle.shape = T.src ∧ batch.rows = T.src.rows ∧ batch.width = T.src.width) then
    obindC (maskedFoldT T.src batch.weights data.source.data data.source.pads (data.source.u.take T.src.maskWords)
      (laterStartOC T data.oracle.root batch) c) c fun r m1 =>
    obindC (ofOC (afterSwitchOC lo tags data T.nxt r.2 coins)) m1 fun next m2 =>
    bindC (ofOC (jcAbOC r.2.tr (ascii "b6b-later-bind-next-before-old-positions") next.oracle.root.toList)) m2
      fun bound m3 =>
    obindC (ofOC (jcChIdxOC bound T.src.checks T.src.domain)) m3 fun r2 m4 =>
    obindC (ret (openAt data r2.1)) m4 fun columns _ =>
      obindC (reaskL (laterList cL T offD data.oracle.tree c m1 m2 m4 r2.1 columns)
          (replayOC lo tags nttLog T data.oracle.root batch ⟨next.oracle.root, r.1, columns⟩)) m4 fun b _ =>
        ret (some ((⟨next.oracle.root, r.1, columns⟩, next, b),
          (m1, laterList cL T offD data.oracle.tree c m1 m2 m4 r2.1 columns, m4)))
  else ret none

/-- **The twin forgets to the rung's prover**, with no premise. -/
theorem fgt_proveLaterT (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed) (batch : Batch)
    (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) :
    fgt (Option.map Prod.fst) (proveLaterT lo tags nttLog T data batch coins offD cL c) =
      proveLaterOC lo tags nttLog T data batch coins := by
  unfold proveLaterT proveLaterOC
  split_ifs
  · refine fgt_obindC_eq rfl _ c _ (toOC_maskedFoldT _ _ _ _ _ _ c) fun r m1 => ?_
    refine fgt_obindC_eq rfl _ m1 _ (toOC_ofOC _) fun next m2 => ?_
    refine fgt_bindC_ofOC _ m2 _ fun bound m3 => ?_
    refine fgt_obindC_eq rfl _ m3 _ (toOC_ofOC _) fun r2 m4 => ?_
    refine fgt_obindC_eq rfl _ m4 _ rfl fun columns _ => ?_
    exact fgt_obindC_eq rfl _ m4 _ (toOC_reaskL _ _) fun b _ => rfl
  · rfl

/-- **The replay's list fits** when the fold block, the commitment and the absorb-and-positions block follow the log
in that order and every column is an honest opening of the data tree logged at `offD`. -/
theorem laterReplay_reaskOk (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (nextRoot : Dig) (fp : FoldP) (columns : List Opened) (pos : List ℕ) (tP : Tr)
    (offD cL c : ℕ) (log rf rc ra ri : List (QB L)) (hc : log.length = c)
    (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2)
    (hd : (jcDrawFieldOC ((jcLaterT0OC T data.oracle.root batch ⟨nextRoot, fp, columns⟩).run G)
      batch.allowZero).run G = some r1)
    (hf : (rpFold T batch ⟨nextRoot, fp, columns⟩ r1).run G = some r2)
    (hcI : (jcChIdxOC ((rpAb ⟨nextRoot, fp, columns⟩ r2).run G) T.src.checks T.src.domain).run G = some (pos, tP))
    (hrf : rf = OC.queries G (jcLaterT0OC T data.oracle.root batch ⟨nextRoot, fp, columns⟩) ++
      (OC.queries G (jcDrawFieldOC ((jcLaterT0OC T data.oracle.root batch ⟨nextRoot, fp, columns⟩).run G)
        batch.allowZero) ++ OC.queries G (rpFold T batch ⟨nextRoot, fp, columns⟩ r1)))
    (hra : ra ++ ri = OC.queries G (rpAb ⟨nextRoot, fp, columns⟩ r2) ++
      OC.queries G (jcChIdxOC ((rpAb ⟨nextRoot, fp, columns⟩ r2).run G) T.src.checks T.src.domain))
    (hdt : data.oracle.tree = (treeOC lo (tags T.src.role) T.src data.oracle.rows data.oracle.salts).run G)
    (hcL : ∀ i < T.src.domain,
      (OC.queries G (leafF lo (tags T.src.role) data.oracle.rows data.oracle.salts i)).length = cL)
    (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags T.src.role) T.src data.oracle.rows data.oracle.salts))[x]? = some q →
      log[offD + x]? = some q)
    (hcols : ∀ x ∈ List.zip pos columns,
      OpenOk data.oracle.rows data.oracle.salts T.src data.oracle.tree x.1 x.2.col) :
    ReaskOk G (laterList cL T offD data.oracle.tree c (c + rf.length) (c + rf.length + rc.length)
        (c + rf.length + rc.length + ra.length + ri.length) pos columns)
      (replayOC lo tags nttLog T data.oracle.root batch ⟨nextRoot, fp, columns⟩) (log ++ rf ++ rc ++ ra ++ ri) := by
  have hpq : rpPQ G T data.oracle.root batch ⟨nextRoot, fp, columns⟩ r1 r2 = rf ++ (ra ++ ri) := by
    unfold rpPQ
    rw [hra, hrf]
    simp only [List.append_assoc]
  have e1 : c + rf.length - c = rf.length := by omega
  have e2 : c + rf.length + rc.length + ra.length + ri.length - (c + rf.length + rc.length) = (ra ++ ri).length := by
    rw [List.length_append]
    omega
  unfold laterList
  rw [e1, e2]
  rw [hdt] at hcols ⊢
  refine replayOC_reaskOkL lo G tags nttLog T data.oracle.root batch ⟨nextRoot, fp, columns⟩ r1 r2 (pos, tP) hd hf hcI
    _ _ ?_ ?_ data.oracle.rows data.oracle.salts cL hcL h64 offD ?_ hcols
  · rw [hpq]
    simp only [List.length_append, List.length_map, List.length_range]
  · rw [hpq]
    refine listOk_append _ _ _ _ _ (by simp) (listOk_range c rf _ fun i hi => ?_)
      (listOk_range _ (ra ++ ri) _ fun i hi => ?_)
    · rw [show log ++ rf ++ rc ++ ra ++ ri = log ++ (rf ++ (rc ++ ra ++ ri)) by simp only [List.append_assoc],
        b1_getElem?_off _ _ _ _ hc, b1_getElem?_pre _ _ _ hi]
    · rw [show log ++ rf ++ rc ++ ra ++ ri = (log ++ rf ++ rc) ++ (ra ++ ri) by simp only [List.append_assoc],
        b1_getElem?_off _ _ _ _ (by simp only [List.length_append, hc])]
  · intro x q hx
    have h1 := hlog x q hx
    rw [show log ++ rf ++ rc ++ ra ++ ri = log ++ (rf ++ rc ++ ra ++ ri) by simp only [List.append_assoc],
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
    exact h1

/-- **The later rung's twin is honest** at every oracle, given the data tree's log position `offD` and leaf count `cL`
(the data was committed earlier at `G`). -/
theorem honest_proveLaterT (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) (log : List (QB L)) (hc : log.length = c)
    (hdt : data.oracle.tree = (treeOC lo (tags T.src.role) T.src data.oracle.rows data.oracle.salts).run G)
    (hcL : ∀ i < T.src.domain,
      (OC.queries G (leafF lo (tags T.src.role) data.oracle.rows data.oracle.salts i)).length = cL)
    (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags T.src.role) T.src data.oracle.rows data.oracle.salts))[x]? = some q →
      log[offD + x]? = some q) :
    Honest G (proveLaterT lo tags nttLog T data batch coins offD cL c) log := by
  unfold proveLaterT
  split_ifs with g
  swap
  · trivial
  rw [honest_obindC]
  refine ⟨honest_maskedFoldT G _ _ _ _ _ _ c log hc, fun r hr => ?_⟩
  obtain ⟨fp, nx⟩ := r
  obtain ⟨r0, words, s', h0, h1, hfp, hnx, hrl⟩ := maskedFoldT_some G _ _ _ _ _ _ c fp nx hr
  obtain ⟨eps, tr, hd, hr0⟩ := laterStartOC_some G T data.oracle.root batch _ r0 h0
  subst hr0 hfp
  have hfe := foldRounds_eq_makeRounds G _ _ _ _ _ words s' h1
  rw [honest_obindC]
  refine ⟨honest_ofOC G _ _, fun next _ => ?_⟩
  rw [honest_bindC]
  refine ⟨honest_ofOC G _ _, ?_⟩
  rw [honest_obindC]
  refine ⟨honest_ofOC G _ _, fun r2 hr2 => ?_⟩
  rw [honest_obindC]
  refine ⟨trivial, fun columns hcol => ?_⟩
  rw [honest_obindC]
  refine ⟨honest_reaskL G _ _ _ ?_, fun _ _ => trivial⟩
  simp only [run_ofOC] at hr2
  rw [b1_run_ret] at hcol
  simp only [rlog_ofOC, b1_rlog_ret, List.append_nil, run_ofOC]
  obtain ⟨pos, tP⟩ := r2
  have hT0 : jcLaterT0OC (L := L) T data.oracle.root batch
      ⟨next.oracle.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), words⟩, columns⟩ =
      jcLaterT0OC T data.oracle.root batch
        ⟨data.oracle.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), []⟩, []⟩ :=
    jcLaterT0OC_maskSum T _ batch _ _ rfl
  refine laterReplay_reaskOk lo G tags nttLog T data batch next.oracle.root _ columns pos tP offD cL c log _ _ _ _ hc
    (eps, tr) (s'.point, s'.sum, s'.tr, s'.coeff) ?_ ?_ ?_ ?_ ?_ hdt hcL h64 hlog ?_
  · rw [hT0]
    exact hd
  · unfold rpFold
    exact hfe.2
  · unfold rpAb
    rw [← hnx]
    exact hr2
  · rw [hrl, laterStartOC_queries, hT0, List.append_assoc]
    unfold rpFold
    rw [← hfe.1]
    rfl
  · unfold rpAb
    rw [← hnx]
  · rw [← g.1]
    exact openAt_openOk data pos columns hcol

/-- **The fresh-point count**: a stage twin that forgets to a computation within budget `n` has at most `n` fresh
points on every oracle. -/
theorem rlog_length_le_fgt {Q D α β : Type} (H : Q → D) (f : α → β) (t : TOC Q D α) (S : OC Q D β) {n : ℕ}
    (hS : fgt f t = S) (hb : S.Bounded n) : (rlog H t).length ≤ n := by
  refine (rlog_sublist H t).length_le.trans ?_
  rw [← toOC_queries]
  subst hS
  have h := OC.length_queries_le H _ n hb
  unfold fgt at h
  rw [OC.queries_bind, queries_ret, List.append_nil] at h
  exact h

/-- **The later rung on success**: its fresh log is the fold's, the next commitment's tree, the absorb's, the
positions', then the replay's fresh tail; the info names the commitment's offset and the tail's start; the next
commitment's stored levels are its tree's run; the replay returned the next batch. -/
theorem proveLaterT_some (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) (x : (LaterP × Committed × Batch) × LInfo)
    (h : (proveLaterT lo tags nttLog T data batch coins offD cL c).run G = some x) :
    ∃ rf rc ra ri : List (QB L),
      rlog G (proveLaterT lo tags nttLog T data batch coins offD cL c) = rf ++ (rc ++ (ra ++ (ri ++
        (OC.queries G (replayOC lo tags nttLog T data.oracle.root batch x.1.1)).drop x.2.2.1.length))) ∧
      x.2.1 = c + rf.length ∧ x.2.2.2 = c + rf.length + rc.length + ra.length + ri.length ∧
      rc = OC.queries G (treeOC lo (tags T.nxt.role) T.nxt x.1.2.1.oracle.rows x.1.2.1.oracle.salts) ∧
      x.1.2.1.oracle.tree = (treeOC lo (tags T.nxt.role) T.nxt x.1.2.1.oracle.rows x.1.2.1.oracle.salts).run G ∧
      (replayOC lo tags nttLog T data.oracle.root batch x.1.1).run G = some x.1.2.2 := by
  unfold proveLaterT at h ⊢
  split_ifs at h ⊢ with g
  swap
  · exact absurd h (by simp [TOC.run])
  rw [run_obindC] at h
  rw [rlog_obindC]
  cases hF : (maskedFoldT T.src batch.weights data.source.data data.source.pads (data.source.u.take T.src.maskWords)
      (laterStartOC (L := L) T data.oracle.root batch) c).run G with
  | none =>
    rw [hF] at h
    exact absurd h (by simp)
  | some r =>
  rw [hF, Option.bind_some, run_obindC, run_ofOC] at h
  rw [Option.map_some, Option.getD_some, rlog_obindC, run_ofOC, rlog_ofOC]
  cases hA : (afterSwitchOC lo tags data T.nxt r.2 coins).run G with
  | none =>
    rw [hA] at h
    exact absurd h (by simp)
  | some next =>
  obtain ⟨hAq, hAt⟩ := afterSwitchOC_some lo G tags data T.nxt r.2 coins next hA
  rw [hA, Option.bind_some, run_bindC, run_ofOC, run_obindC, run_ofOC] at h
  rw [Option.map_some, Option.getD_some, rlog_bindC, run_ofOC, rlog_ofOC, rlog_obindC, run_ofOC, rlog_ofOC]
  cases hI : (jcChIdxOC ((jcAbOC (L := L) r.2.tr (ascii "b6b-later-bind-next-before-old-positions")
      next.oracle.root.toList).run G) T.src.checks T.src.domain).run G with
  | none =>
    rw [hI] at h
    exact absurd h (by simp)
  | some r2 =>
  rw [hI, Option.bind_some, run_obindC, b1_run_ret] at h
  rw [Option.map_some, Option.getD_some, rlog_obindC, b1_run_ret, b1_rlog_ret]
  cases hO : openAt data r2.1 with
  | none =>
    rw [hO] at h
    exact absurd h (by simp)
  | some columns =>
  rw [hO, Option.bind_some, run_obindC, run_reaskL] at h
  rw [Option.map_some, Option.getD_some, rlog_obindC, run_reaskL, rlog_reaskL]
  cases hR : (replayOC lo tags nttLog T data.oracle.root batch ⟨next.oracle.root, r.1, columns⟩).run G with
  | none =>
    rw [hR] at h
    exact absurd h (by simp)
  | some b =>
  rw [hR, Option.bind_some, b1_run_ret] at h
  rw [Option.map_some, Option.getD_some, b1_rlog_ret]
  have hx := Option.some.inj h
  subst hx
  refine ⟨_, _, _, _, ?_, rfl, rfl, (rlog_ofOC G _).trans hAq, hAt, hR⟩
  simp only [List.nil_append, List.append_nil, rlog_ofOC]

/-- **The next commitment's tree sits at the info's offset** of the log after the rung. -/
theorem proveLaterT_nextLog (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) (x : (LaterP × Committed × Batch) × LInfo)
    (h : (proveLaterT lo tags nttLog T data batch coins offD cL c).run G = some x) (log : List (QB L))
    (hc : log.length = c) :
    ∀ j q, (OC.queries G (treeOC lo (tags T.nxt.role) T.nxt x.1.2.1.oracle.rows x.1.2.1.oracle.salts))[j]? = some q →
      (log ++ rlog G (proveLaterT lo tags nttLog T data batch coins offD cL c))[x.2.1 + j]? = some q := by
  obtain ⟨rf, rc, ra, ri, hrl, h1, -, hrc, -, -⟩ := proveLaterT_some lo G tags nttLog T data batch coins offD cL c x h
  intro j q hj
  rw [← hrc] at hj
  rw [hrl, h1, show log ++ (rf ++ (rc ++ (ra ++ (ri ++
      (OC.queries G (replayOC lo tags nttLog T data.oracle.root batch x.1.1)).drop x.2.2.1.length)))) =
      (log ++ rf) ++ (rc ++ (ra ++ (ri ++
      (OC.queries G (replayOC lo tags nttLog T data.oracle.root batch x.1.1)).drop x.2.2.1.length))) by
      simp only [List.append_assoc],
    b1_getElem?_off _ _ _ _ (by rw [List.length_append, hc]),
    b1_getElem?_pre _ _ _ (List.getElem?_eq_some_iff.mp hj).1]
  exact hj

/-- **The rung's fresh-point count** is within its prover budget on every oracle. -/
theorem rlog_proveLaterT_le (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) :
    (rlog G (proveLaterT lo tags nttLog T data batch coins offD cL c)).length ≤ QLTowerP.laterPB lo.bd T :=
  rlog_length_le_fgt G _ _ _ (fgt_proveLaterT lo tags nttLog T data batch coins offD cL c)
    (QLTowerP.proveLaterOC_bounded lo tags nttLog T data batch coins)

end Later

/-! ## 6. Fixture and failure fixture -/

section NonVac

/-- The fixture's transition (any shapes: no column is re-asked). -/
def nlT : Trans := ⟨QLTowerP.ncShpA, QLTowerP.ncShpA⟩

theorem nl_list : laterList 0 nlT 0 [] 0 1 2 4 [] [] = [0] ++ [2, 3] := rfl

/-- The list of a rung whose fold block is position `0`, whose commitment is position `1` and whose
absorb-and-positions block is `2, 3` fits the re-asked part `[7, 9, 10]` of the log `[7, 8, 9, 10]`. -/
theorem nl_fits : ListOk (laterList 0 nlT 0 [] 0 1 2 4 [] []) [7, 9, 10] [7, 8, 9, 10] := by
  rw [nl_list, show ([7, 9, 10] : List ℕ) = [7] ++ [9, 10] from rfl]
  exact listOk_append [0] [2, 3] [7] [9, 10] [7, 8, 9, 10] rfl (listOk_range 0 [7] _ (by decide))
    (listOk_range 2 [9, 10] _ (by decide))

/-- **Failure control**: the one block `0, 1, 2` (the commitment inside the re-asked part) does not fit. -/
theorem nl_block_fails : ¬ ListOk [0, 1, 2] [7, 9, 10] [7, 8, 9, 10] := by
  intro h
  have := (h 1 (by decide) (by decide)).2
  revert this
  decide

/-- **Non-vacuity**: the later rung's replay list, with the next commitment between its two transcript blocks, fits
the log; the failure control: one contiguous block does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = laterList 0 nlT 0 [] 0 1 2 4 [] []
  honestAccepts ps := ListOk ps [7, 9, 10] [7, 8, 9, 10] ∧ ¬ ListOk [0, 1, 2] [7, 9, 10] [7, 8, 9, 10]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨laterList 0 nlT 0 [] 0 1 2 4 [] [], rfl, nl_fits, nl_block_fails⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Later

