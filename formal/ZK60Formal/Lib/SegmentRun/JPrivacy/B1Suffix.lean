/-
Route (b1), D110, item 2c: the tagged twins of the BASE line's prover (`QLTowerP.proveBaseLineOC`) and of the tower
suffix's prover (`QLTowerP.proveSuffixOC`: W2 → W3, W3 → W4, BASE).

* `LeafCnt lo G cL N` (every leaf over at most `N` committed rows asks `cL` queries) and **`leafCnt_v2`**: at the
  deployed leaf rule of profile J v2 (D109, one salted query `H(salt ‖ column)`) the count is `1` whenever
  `32 + 8·N ≤ L` (the input fits one query);
* `commitRowsWithOC_rows`, **`commitSourceOC_some`** (a commitment on success: its log is its tree's log, its stored
  levels are the tree's run, its shape is the target, it has `lanes` rows), `baseCols_openOk` (the BASE columns read
  from the two stored trees are honest openings), `proveLaterT_next` (the later rung's next commitment comes from
  `afterSwitchOC`: shape and row count);
* **`proveBaseLineT`** (the BASE line's twin: the mask commitment and the transcript fresh, the re-run BASE check
  re-asking the transcript block and the data and mask columns; it returns `LInfo`: the mask tree's offset, the list,
  the start of the re-run's fresh tail), **`fgt_proveBaseLineT`** (it forgets to `proveBaseLineOC`, no premise),
  **`honest_proveBaseLineT`** (honest at every oracle given the data tree's facts and the leaf count),
  `rlog_proveBaseLineT_le` (fresh points ≤ `basePB`);
* **`proveSuffixT`** (the suffix's twin, returning the three infos), **`fgt_proveSuffixT`** (it forgets to
  `proveSuffixOC`, no premise), **`honest_proveSuffixT`** (honest at every oracle given the W2 tree's facts, the leaf
  count and the three later shapes' row counts at most `N`), `rlog_proveSuffixT_le` (fresh points ≤ `suffixPB`).

Fixture (`nonVacuity`): at `L = 64` every leaf over at most four rows asks one query; failure control: five rows do
not fit (a leaf over five rows asks none).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Later
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCBase

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Suffix

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData SourceRows)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run queries_ret hq hq_queries)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC colLeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC commitSourceOC commitRowsWithOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (replayOC verifyBaseOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLTowerP (afterSwitchOC proveLaterOC proveBaseLineOC proveSuffixOC baseResp baseCols)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk baseColsPs opening_colOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (vbPQ verifyBaseOC_reaskOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (LInfo proveLaterT fgt_proveLaterT honest_proveLaterT proveLaterT_some
  proveLaterT_nextLog rlog_length_le_fgt b1_getElem?_off b1_rlog_ret b1_run_ret)
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. The leaf count -/

section Leaf

variable {lr : LeafRule} {L : ℕ}

/-- **Every leaf over at most `N` committed rows asks `cL` queries.** -/
def LeafCnt (lo : LeafOC lr L) (G : QB L → Dig) (cL N : ℕ) : Prop :=
  ∀ (tag : MTag) (enc : List (Array Fp)) (salts : ℕ → Dig) (i : ℕ), enc.length ≤ N →
    (OC.queries G (leafF lo tag enc salts i)).length = cL

/-- **J v2 (D109): one query per leaf when the input fits.** -/
theorem leafCnt_v2 (G : QB L → Dig) (N : ℕ) (h : 32 + 8 * N ≤ L) : LeafCnt (lrV2OC (L := L)) G 1 N := by
  intro tag enc salts i hN
  unfold leafF colLeafOC
  dsimp only [lrV2OC]
  have hf : ((salts i).toList ++ colBytes (enc.map fun row => vget row i)).length ≤ L := by
    simp only [List.length_append, List.Vector.toList_length, colBytes_length, List.length_map]
    omega
  rw [hq_queries]
  simp only [hf, ↓reduceDIte, List.length_singleton]

/-- The leaf count of a tree whose rows are at most `N`. -/
theorem leafCnt_tree (lo : LeafOC lr L) (G : QB L → Dig) (cL N : ℕ) (hLC : LeafCnt lo G cL N) (tag : MTag)
    (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) (h : enc.length ≤ N) :
    ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = cL :=
  fun i _ => hLC tag enc salts i h

end Leaf

/-! ## 2. Commitments -/

section Commit

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- A commitment on success has `lanes` rows. -/
theorem commitRowsWithOC_rows (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (source : SourceRows) (salts : ℕ → Dig) (od : OracleData)
    (h : (commitRowsWithOC lo tags s uWords source salts).run G = some od) : od.rows.length = s.lanes := by
  unfold commitRowsWithOC at h
  split_ifs at h with h1 h2
  · rw [OC.run_bind] at h
    simp only [OC.run] at h
    obtain ⟨root, -, hod⟩ := Option.bind_eq_some_iff.mp h
    cases (Option.some.inj hod)
    simpa using h2.1
  · exact absurd h (by simp [OC.run])
  · exact absurd h (by simp [OC.run])

/-- **A source commitment on success**: its log is its tree's log, its stored levels are the tree's run, its shape is
the target and it has `lanes` rows. -/
theorem commitSourceOC_some (G : QB L → Dig) (tags : Role → MTag) (g : Shp) (rows : SourceRows) (salts : ℕ → Dig)
    (cm : Committed) (h : (commitSourceOC lo tags g rows salts).run G = some cm) :
    OC.queries G (commitSourceOC lo tags g rows salts) =
        OC.queries G (treeOC lo (tags g.role) g cm.oracle.rows cm.oracle.salts) ∧
      cm.oracle.tree = (treeOC lo (tags g.role) g cm.oracle.rows cm.oracle.salts).run G ∧
      cm.oracle.shape = g ∧ cm.oracle.rows.length = g.lanes := by
  unfold commitSourceOC at h ⊢
  rw [OC.run_bind] at h
  rw [OC.queries_bind]
  cases ho : (QLCommit.commitRowsOC lo tags g rows salts).run G with
  | none =>
    rw [ho] at h
    exact absurd h (by simp [OC.run])
  | some od =>
    rw [ho] at h
    simp only [OC.run, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hq, ht, hs, -⟩ := B1TOCCommit.commitRowsWithOC_of_some lo G tags g g.maskWords rows salts od ho
    refine ⟨?_, ht, hs, commitRowsWithOC_rows lo G tags g g.maskWords rows salts od ho⟩
    rw [queries_ret, List.append_nil]
    exact hq

/-- The switch's commitment on success: shape and row count. -/
theorem afterSwitchOC_rows (G : QB L → Dig) (tags : Role → MTag) (before : Committed) (target : Shp)
    (st : ProverFold.RoundState) (coins : ProverCommit.SwitchCoins) (next : Committed)
    (h : (afterSwitchOC lo tags before target st coins).run G = some next) :
    next.oracle.shape = target ∧ next.oracle.rows.length = target.lanes := by
  unfold afterSwitchOC at h
  cases hs : ProverCommit.switchPack before.oracle.shape target st before.source.u coins with
  | none =>
    simp only [hs] at h
    exact absurd h (by simp [OC.run])
  | some nx =>
    simp only [hs] at h
    obtain ⟨-, -, h3, h4⟩ := commitSourceOC_some lo G tags target nx coins.salts next h
    exact ⟨h3, h4⟩

/-- **The later rung's next commitment**: its shape is the next shape and it has `lanes` rows. -/
theorem proveLaterT_next (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (batch : Batch) (coins : ProverCommit.SwitchCoins) (offD cL c : ℕ) (x : (LaterP × Committed × Batch) × LInfo)
    (h : (proveLaterT lo tags nttLog T data batch coins offD cL c).run G = some x) :
    x.1.2.1.oracle.shape = T.nxt ∧ x.1.2.1.oracle.rows.length = T.nxt.lanes := by
  unfold proveLaterT at h
  split_ifs at h with g
  · rw [run_obindC] at h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    rw [run_obindC, run_ofOC] at h
    obtain ⟨next, hA, h⟩ := Option.bind_eq_some_iff.mp h
    rw [run_bindC, run_ofOC, run_obindC, run_ofOC] at h
    obtain ⟨r2, -, h⟩ := Option.bind_eq_some_iff.mp h
    rw [run_obindC, b1_run_ret] at h
    obtain ⟨cols, -, h⟩ := Option.bind_eq_some_iff.mp h
    rw [run_obindC, run_reaskL] at h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
    rw [b1_run_ret] at h
    have hx := Option.some.inj h
    subst hx
    exact afterSwitchOC_rows lo G tags data T.nxt r.2 coins next hA
  · exact absurd h (by simp [TOC.run])

/-- **The BASE columns read from the two stored trees are honest openings.** -/
theorem baseCols_openOk (data mask : Committed) : ∀ (pos : List ℕ) (cols : List BaseCol),
    baseCols data mask pos = some cols → ∀ x ∈ List.zip pos cols,
      OpenOk data.oracle.rows data.oracle.salts data.oracle.shape data.oracle.tree x.1 x.2.data ∧
        OpenOk mask.oracle.rows mask.oracle.salts mask.oracle.shape mask.oracle.tree x.1 x.2.mask
  | [], cols, _ => by simp
  | p :: ps, cols, h => by
    unfold baseCols at h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ⟨d, hd, m, hm, rfl⟩, as, has, rfl⟩ := h
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨opening_colOk data.oracle p d hd, opening_colOk mask.oracle p m hm⟩
    · exact baseCols_openOk data mask ps as (by unfold baseCols; exact has) x hx

end Commit

/-! ## 3. The BASE line's twin -/

section Lists

variable {Q : Type}

theorem b1_range_congr [Inhabited Q] {D α : Type} (H : Q → D) {A : OC Q D α} {lg : List Q} {o n m : ℕ}
    {cs : List ℕ} (h : ReaskOk H ((List.range m).map (o + ·) ++ cs) A lg) (e : m = n) :
    ReaskOk H ((List.range n).map (o + ·) ++ cs) A lg := e ▸ h

theorem b1_seg (pre m a b d e : List Q) (o : ℕ) (ho : (pre ++ m).length = o) (PQ : List Q)
    (hPQ : PQ = a ++ (b ++ (d ++ e))) : ∀ i < PQ.length, (pre ++ m ++ a ++ b ++ d ++ e)[o + i]? = PQ[i]? := by
  intro i _
  rw [hPQ, show pre ++ m ++ a ++ b ++ d ++ e = (pre ++ m) ++ (a ++ (b ++ (d ++ e))) by simp only [List.append_assoc]]
  exact b1_getElem?_off _ _ _ i ho

theorem b1_pre (pre m a b d e : List Q) (o x : ℕ) (q : Q) (h : pre[o + x]? = some q) :
    (pre ++ m ++ a ++ b ++ d ++ e)[o + x]? = some q := by
  rw [show pre ++ m ++ a ++ b ++ d ++ e = pre ++ (m ++ a ++ b ++ d ++ e) by simp only [List.append_assoc],
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem b1_mid (pre m a b d e : List Q) (c : ℕ) (hc : pre.length = c) (x : ℕ) (q : Q) (h : m[x]? = some q) :
    (pre ++ m ++ a ++ b ++ d ++ e)[c + x]? = some q := by
  rw [show pre ++ m ++ a ++ b ++ d ++ e = pre ++ (m ++ (a ++ b ++ d ++ e)) by simp only [List.append_assoc],
    b1_getElem?_off _ _ _ x hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

end Lists

section Base

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The BASE proof the prover sends (mask root, mask target, responses, columns). -/
def baseP (mask : Committed) (data : Committed) (batch : Batch) (coins : BaseCoins) (lam : Fp2)
    (cols : List BaseCol) : BaseP :=
  ⟨mask.oracle.root, dot batch.weights coins.message, baseResp lam data.source.data coins.message,
    baseResp lam data.source.pads coins.pads, cols⟩

/-- **The re-run BASE check's list**: the transcript block `m1, …, m5 - 1`, then the data and mask columns against
the data tree at `offD` and the mask tree at `offM`. -/
def baseList (cL : ℕ) (s : Shp) (offD offM : ℕ) (lvD lvM : List (Array Dig)) (m1 m5 : ℕ) (pos : List ℕ)
    (cols : List BaseCol) : List ℕ :=
  (List.range (m5 - m1)).map (m1 + ·) ++ baseColsPs cL s offD offM lvD lvM (List.zip pos cols)

/-- **The BASE line's twin**: the mask commitment and the transcript fresh; the re-run BASE check re-asks the
transcript block and the columns. It returns `LInfo` (the mask tree's offset, the list, the re-run's tail start). -/
def proveBaseLineT (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch) (coins : BaseCoins)
    (offD cL c : ℕ) : TOC (QB L) Dig (Option ((BaseP × Tr) × LInfo)) :=
  if (data.oracle.shape = s ∧ s.role = .w4 ∧ s.rows = 1 ∧ batch.rows = 1 ∧ batch.width = s.width ∧
      batch.weights.length = s.width ∧ data.source.data.length = s.width ∧ data.source.pads.length = s.pads) then
    if dot batch.weights data.source.data = batch.target then
      obindC (ofOC (commitSourceOC lo tags (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩ coins.salts)) c
        fun mask m1 =>
      bindC (ofOC (jOpsOC batch.tr [.absorb (ascii "b6b-base-geometry") s.bytes,
        .absorb (ascii "b6b-base-data-root") data.oracle.root.toList,
        .absorb (ascii "b6b-base-independent-mask-root") mask.oracle.root.toList,
        .absorb (ascii "b6b-base-targets")
          ([batch.target, dot batch.weights coins.message].flatMap Fp2.toBytes)])) m1 fun t1 m2 =>
      obindC (ofOC (jcDrawFieldOC t1 batch.allowZero)) m2 fun r1 m3 =>
      bindC (ofOC (jOpsOC r1.2 [.absorb (ascii "b6b-base-masked-message")
          ((baseResp r1.1 data.source.data coins.message).flatMap Fp2.toBytes),
        .absorb (ascii "b6b-base-masked-pads")
          ((baseResp r1.1 data.source.pads coins.pads).flatMap Fp2.toBytes)])) m3 fun t2 m4 =>
      obindC (ofOC (jcChIdxOC t2 s.checks s.domain)) m4 fun r2 m5 =>
      obindC (ret (baseCols data mask r2.1)) m5 fun cols _ =>
        obindC (reaskL (baseList cL s offD c data.oracle.tree mask.oracle.tree m1 m5 r2.1 cols)
            (verifyBaseOC lo tags s data.oracle.root batch (baseP mask data batch coins r1.1 cols))) m5 fun endTr _ =>
          ret (some ((baseP mask data batch coins r1.1 cols, endTr),
            (c, baseList cL s offD c data.oracle.tree mask.oracle.tree m1 m5 r2.1 cols, m5)))
    else ret none
  else ret none

/-- **The BASE twin forgets to the BASE prover**, with no premise. -/
theorem fgt_proveBaseLineT (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch) (coins : BaseCoins)
    (offD cL c : ℕ) :
    fgt (Option.map Prod.fst) (proveBaseLineT lo tags s data batch coins offD cL c) =
      proveBaseLineOC lo tags s data batch coins := by
  unfold proveBaseLineT proveBaseLineOC
  split_ifs
  · refine fgt_obindC_eq rfl _ c _ (toOC_ofOC _) fun mask m1 => ?_
    refine fgt_bindC_ofOC _ m1 _ fun t1 m2 => ?_
    refine fgt_obindC_eq rfl _ m2 _ (toOC_ofOC _) fun r1 m3 => ?_
    refine fgt_bindC_ofOC _ m3 _ fun t2 m4 => ?_
    refine fgt_obindC_eq rfl _ m4 _ (toOC_ofOC _) fun r2 m5 => ?_
    refine fgt_obindC_eq rfl _ m5 _ rfl fun cols _ => ?_
    exact fgt_obindC_eq rfl _ m5 _ (toOC_reaskL _ _) fun e _ => rfl
  · rfl
  · rfl

/-- **The BASE twin is honest** at every oracle, given the data tree's facts at `offD`, the data tree's leaf count
and the leaf count over the mask's rows. -/
theorem honest_proveBaseLineT (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch)
    (coins : BaseCoins) (offD cL N c : ℕ) (log : List (QB L)) (hc : log.length = c)
    (hdt : data.oracle.tree = (treeOC lo (tags s.role) s data.oracle.rows data.oracle.salts).run G)
    (hcL : ∀ i < s.domain,
      (OC.queries G (leafF lo (tags s.role) data.oracle.rows data.oracle.salts i)).length = cL)
    (hLC : LeafCnt lo G cL N) (hM : (s.withRole .baseMask).lanes ≤ N) (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags s.role) s data.oracle.rows data.oracle.salts))[x]? = some q →
      log[offD + x]? = some q) :
    Honest G (proveBaseLineT lo tags s data batch coins offD cL c) log := by
  unfold proveBaseLineT
  split_ifs with g1 g2
  · rw [honest_obindC]
    refine ⟨honest_ofOC G _ log, fun mask hmask => ?_⟩
    rw [run_ofOC] at hmask
    obtain ⟨hmq, hmt, hms, hmr⟩ := commitSourceOC_some lo G tags _ _ _ mask hmask
    rw [honest_bindC]
    refine ⟨honest_ofOC G _ _, ?_⟩
    rw [honest_obindC]
    refine ⟨honest_ofOC G _ _, fun r1 hr1 => ?_⟩
    rw [honest_bindC]
    refine ⟨honest_ofOC G _ _, ?_⟩
    rw [honest_obindC]
    refine ⟨honest_ofOC G _ _, fun r2 hr2 => ?_⟩
    rw [honest_obindC]
    refine ⟨trivial, fun cols hcols => ?_⟩
    rw [honest_obindC]
    refine ⟨honest_reaskL G _ _ _ ?_, fun _ _ => trivial⟩
    simp only [run_ofOC] at hr1 hr2
    rw [b1_run_ret] at hcols
    simp only [rlog_ofOC, run_ofOC, b1_rlog_ret, List.append_nil]
    rw [hmq]
    have hok := baseCols_openOk data mask r2.1 cols hcols
    rw [g1.1, hdt, hms, hmt] at hok
    unfold baseList
    rw [hdt, hmt]
    refine b1_range_congr G (verifyBaseOC_reaskOk lo G tags s data.oracle.root batch
      (baseP mask data batch coins r1.1 cols) r1 r2 hr1 hr2 _ _ ?_ data.oracle.rows mask.oracle.rows data.oracle.salts
      mask.oracle.salts cL hcL (leafCnt_tree lo G cL N hLC _ _ _ _ (hmr ▸ hM)) h64 offD c ?_ ?_ hok) ?_
    · exact b1_seg _ _ _ _ _ _ _ (by rw [List.length_append, hc]) _ rfl
    · exact fun x q hx => b1_pre _ _ _ _ _ _ _ x q (hlog x q hx)
    · exact fun x q hx => b1_mid _ _ _ _ _ _ c hc x q hx
    · simp only [vbPQ, B1TOCBase.vbT1, B1TOCBase.vbT2, baseP, List.length_append]
      omega
  · trivial
  · trivial

/-- **The BASE twin's fresh-point count** is within the BASE prover budget on every oracle. -/
theorem rlog_proveBaseLineT_le (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (data : Committed) (batch : Batch)
    (coins : BaseCoins) (offD cL c : ℕ) :
    (rlog G (proveBaseLineT lo tags s data batch coins offD cL c)).length ≤ QLTowerP.basePB lo.bd s :=
  rlog_length_le_fgt G _ _ _ (fgt_proveBaseLineT lo tags s data batch coins offD cL c)
    (QLTowerP.proveBaseLineOC_bounded lo tags s data batch coins)

end Base

/-! ## 4. The suffix's twin -/

section Suffix

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The suffix's position information: the two later rungs' and the BASE line's. -/
abbrev SInfo := LInfo × LInfo × LInfo

/-- **The suffix's twin**: W2 → W3 with the W2 tree at `offD`, W3 → W4 with the W3 tree at the first rung's offset,
then BASE with the W4 tree at the second rung's offset. -/
def proveSuffixT (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (offD cL c : ℕ) : TOC (QB L) Dig (Option ((LaterTail × Tr) × SInfo)) :=
  obindC (proveLaterT lo tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c) c fun r2 m2 =>
    obindC (proveLaterT lo tags nttLog ⟨Gm.w3, Gm.w4⟩ r2.1.2.1 r2.1.2.2 coins.thirdSwitch r2.2.1 cL m2) m2
      fun r3 m3 =>
      obindC (proveBaseLineT lo tags Gm.w4 r3.1.2.1 r3.1.2.2 coins.base r3.2.1 cL m3) m3 fun r4 _ =>
        ret (some ((⟨r2.1.1, r3.1.1, r4.1.1⟩, r4.1.2), (r2.2, r3.2, r4.2)))

/-- **The suffix's twin forgets to the suffix's prover**, with no premise. -/
theorem fgt_proveSuffixT (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2 : Committed) (b2 : Batch)
    (coins : TowerCoins) (offD cL c : ℕ) :
    fgt (Option.map Prod.fst) (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c) =
      proveSuffixOC lo tags nttLog Gm w2 b2 coins := by
  unfold proveSuffixT proveSuffixOC
  refine fgt_obindC_fst rfl _ c _ (fgt_proveLaterT lo _ _ _ _ _ _ offD cL c) fun r2 m2 => ?_
  refine fgt_obindC_fst rfl _ m2 _ (fgt_proveLaterT lo _ _ _ _ _ _ r2.2.1 cL m2) fun r3 m3 => ?_
  exact fgt_obindC_fst rfl _ m3 _ (fgt_proveBaseLineT lo _ _ _ _ _ r3.2.1 cL m3) fun r4 _ => rfl

/-- **The suffix's twin is honest** at every oracle, given the W2 tree's facts at `offD`, its leaf count, and the leaf
count over at most `N` rows with the W3, W4 and BASE mask shapes' row counts at most `N`. -/
theorem honest_proveSuffixT (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2 : Committed)
    (b2 : Batch) (coins : TowerCoins) (offD cL N c : ℕ) (log : List (QB L)) (hc : log.length = c)
    (hdt : w2.oracle.tree = (treeOC lo (tags Gm.w2.role) Gm.w2 w2.oracle.rows w2.oracle.salts).run G)
    (hcL : ∀ i < Gm.w2.domain,
      (OC.queries G (leafF lo (tags Gm.w2.role) w2.oracle.rows w2.oracle.salts i)).length = cL)
    (hLC : LeafCnt lo G cL N) (h3 : Gm.w3.lanes ≤ N) (h4 : Gm.w4.lanes ≤ N)
    (hM : (Gm.w4.withRole .baseMask).lanes ≤ N) (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags Gm.w2.role) Gm.w2 w2.oracle.rows w2.oracle.salts))[x]? = some q →
      log[offD + x]? = some q) :
    Honest G (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c) log := by
  unfold proveSuffixT
  rw [honest_obindC]
  refine ⟨honest_proveLaterT lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c log hc hdt hcL h64
    hlog, fun r2 hr2 => ?_⟩
  obtain ⟨_, _, _, _, -, -, -, -, ht2, -⟩ :=
    proveLaterT_some lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c r2 hr2
  have hn2 := proveLaterT_next lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c r2 hr2
  rw [honest_obindC]
  refine ⟨honest_proveLaterT lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ r2.1.2.1 r2.1.2.2 coins.thirdSwitch r2.2.1 cL _ _
    (by rw [List.length_append, hc]) ht2 (leafCnt_tree lo G cL N hLC _ _ _ _ (hn2.2.trans_le h3)) h64
    (proveLaterT_nextLog lo G tags nttLog ⟨Gm.w2, Gm.w3⟩ w2 b2 coins.secondSwitch offD cL c r2 hr2 log hc),
    fun r3 hr3 => ?_⟩
  obtain ⟨_, _, _, _, -, -, -, -, ht3, -⟩ :=
    proveLaterT_some lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ r2.1.2.1 r2.1.2.2 coins.thirdSwitch r2.2.1 cL _ r3 hr3
  have hn3 := proveLaterT_next lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ r2.1.2.1 r2.1.2.2 coins.thirdSwitch r2.2.1 cL _ r3 hr3
  rw [honest_obindC]
  refine ⟨honest_proveBaseLineT lo G tags Gm.w4 r3.1.2.1 r3.1.2.2 coins.base r3.2.1 cL N _ _
    (by simp only [List.length_append, hc]) ht3 (leafCnt_tree lo G cL N hLC _ _ _ _ (hn3.2.trans_le h4)) hLC hM h64
    (proveLaterT_nextLog lo G tags nttLog ⟨Gm.w3, Gm.w4⟩ r2.1.2.1 r2.1.2.2 coins.thirdSwitch r2.2.1 cL _ r3 hr3 _
      (by rw [List.length_append, hc])), fun _ _ => trivial⟩

/-- **The suffix's fresh-point count** is within the suffix prover budget on every oracle. -/
theorem rlog_proveSuffixT_le (G : QB L → Dig) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2 : Committed)
    (b2 : Batch) (coins : TowerCoins) (offD cL c : ℕ) :
    (rlog G (proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c)).length ≤ QLTowerP.suffixPB lo.bd Gm :=
  rlog_length_le_fgt G _ _ _ (fgt_proveSuffixT lo tags nttLog Gm w2 b2 coins offD cL c)
    (QLTowerP.proveSuffixOC_bounded lo tags nttLog Gm w2 b2 coins)

end Suffix

/-! ## 5. Fixture and failure fixture -/

section NonVac

/-- **Fixture**: at `L = 64` every leaf over at most four rows asks one query. -/
theorem nv_leaf (G : QB 64 → Dig) : LeafCnt (lrV2OC (L := 64)) G 1 4 := leafCnt_v2 G 4 (by norm_num)

/-- **Failure control**: at `L = 64` a leaf over five rows does not fit one query (it asks none). -/
theorem nv_leaf_fails (G : QB 64 → Dig) : ¬ LeafCnt (lrV2OC (L := 64)) G 1 5 := by
  intro h
  have h1 := h MTag.legacy (List.replicate 5 #[]) (fun _ => zeroDig) 0 (by simp)
  unfold leafF colLeafOC at h1
  dsimp only [lrV2OC] at h1
  have hf : ¬ (((fun _ => zeroDig : ℕ → Dig) 0).toList ++
      colBytes ((List.replicate 5 (#[] : Array Fp)).map fun row => vget row 0)).length ≤ 64 := by
    simp only [List.length_append, List.Vector.toList_length, colBytes_length, List.length_map,
      List.length_replicate]
    omega
  rw [hq_queries] at h1
  simp only [hf, ↓reduceDIte, List.length_nil] at h1
  exact absurd h1 (by decide)

/-- **Non-vacuity**: at the deployed leaf rule of J v2 (D109) every leaf over at most four rows asks one query at
`L = 64`; the failure control: five rows do not fit one query. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := 32 + 8 * n ≤ 64
  honestAccepts n := (∀ G : QB 64 → Dig, LeafCnt (lrV2OC (L := 64)) G 1 n) ∧
    ∀ G : QB 64 → Dig, ¬ LeafCnt (lrV2OC (L := 64)) G 1 (n + 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(4 : ℕ), show 32 + 8 * 4 ≤ 64 by norm_num, nv_leaf, nv_leaf_fails⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Suffix
