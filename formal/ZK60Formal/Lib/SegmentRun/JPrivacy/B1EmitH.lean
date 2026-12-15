/-
Route (b1), D110: honesty proofs for the retained-frontier packers/expanders on `tableTreeOC`, the frame writers
(`packMaskT`, `encodeBlockJT`, `groupPackT`, `writeGroupsT`, `encodeInJT`, `nativeRootT`, `packOutT`, `encodeJOutT`),
and the three stage emitters (`emitJInT`, `emitBlockT`, `emitJOutT`).

* `tabReadLevelsOC_len`, `tableTreeOC_expandOCR_len`, `tableTreeOC_packOCR_len`: query-length bounds matching
  `B1FrontTab`'s `ReaskOk` proofs so `B1Emit.honest_reaskOnly` applies with zero fresh queries;
* `honest_reaskOnly_expandOCR`, `honest_reaskOnly_packOCR`, `honest_reaskOnly_colLeaf`,
  `honest_reaskOnly_payloadLeaf`, `honest_reaskOnly_foldPath`, `honest_reaskOnly_posOC`;
* `honest_packMaskT`, `honest_encodeBlockJT`, `honest_groupPackT`, `honest_writeGroupsT`, `honest_encodeInJT`,
  `honest_nativeRootT`, `honest_packOutT`, `honest_encodeJOutT`;
* `honest_emitJInT`, `honest_emitBlockT`, `honest_emitJOutT`.

Fixture: `honest_reaskOnly_posOC` on `posOC tr0` at `L = 64` succeeds when the log holds its two queries at `0, 1`;
failure control: `reaskOnly [0, 1] (posOC tr0)` is not honest on an empty log.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Emit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1EmitH

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (JointGeo)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor)
open ZK60.Lib.SegmentRun.JHonest.InWire (groupAt groupBound)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (maskColumns retainedMaskExtent blockTowerCap)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner BoundIn Finished FinalOut)
open ZK60.J.Blk (JFrame jLimit)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open private Nodes sortedUnique missingSiblings rdPosition rdRecord packCandidate rdPosition_enc
  jOutColumnsLimit_depth from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private selectedAt from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open ZK60.HonestOpen (Table)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcFoldPathOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded tr0)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ocMap_run queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree (treeLevelsOC_run_head)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (payloadLeafOC readLevelOC readLevelsOC expandOCR packOCR)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmit (gpPre wgPre eiPre)
open ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut (poPre ejPre)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited leafPs pathPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (foldPath_queries_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask (gTreeOC tableTreeOC_eq gTree_run gTree_leaf_getElem gFoldPath_reaskOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (NOk nOk_empty frB sibB parPs lvlPs expPs flatMap_leafPs_length
  queries_bind_eq_of_nil)
open ZK60.Lib.SegmentRun.JPrivacy.B1FrontTab (tabPayB tabHcW tabReadInitOC_reaskOk tabReadLevelOC_reaskOk
  tabMissingStored tableTreeOC_expandOCR_reaskOk tableTreeOC_packCandidate_hcW tableTreeOC_packOCR_reaskOk
  payloadLeafOC_tabPayB)
open ZK60.Lib.SegmentRun.JPrivacy.B1EpReask (PcsColOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Slot (reaskOk_blk honest_bindC_ofOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (b1_get_pfx)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_getElem?_off b1_rlog_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1Joint (JInfo)
open ZK60.Lib.SegmentRun.JPrivacy.B1InCStage (InCI)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlkStage (BlkI)
open ZK60.Lib.SegmentRun.JPrivacy.B1OutCStage (OutCI)
open ZK60.Lib.SegmentRun.JPrivacy.B1Emit

private theorem b1eh_honest_bind {Q D α β : Type} [Inhabited Q] (H : Q → D) (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (log : List Q) (ht : Honest H t log)
    (hk : ∀ a m l, a = t.run H → m = c + (rlog H t).length → l = log ++ rlog H t → Honest H (k a m) l) :
    Honest H (bindC t c k) log :=
  (honest_bindC H t c k log).mpr ⟨ht, hk _ _ _ rfl rfl rfl⟩

/-! ## 1. Query-length bounds and `honest_reaskOnly` on `tableTreeOC` -/

section TabLen

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

theorem tabReadLevelsOC_len (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (positions : List ℕ) (hB : ∀ i ∈ positions, i < 2 ^ depth) :
    ∀ (n a : ℕ) (t : Nodes) (rest : List UInt8),
      a + n ≤ depth → NOk ((tableTreeOC lo tag depth T).run G) t →
      (OC.queries G (readLevelsOC (L := L) tag (List.range' a n)
          (selectedAt positions a, t, frB ((tableTreeOC lo tag depth T).run G) positions a n ++ rest))).length
        ≤ (lvlPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) positions a n).length ∧
      ∀ y, (readLevelsOC (L := L) tag (List.range' a n)
          (selectedAt positions a, t, frB ((tableTreeOC lo tag depth T).run G) positions a n ++ rest)).run G = .ok y →
        (OC.queries G (readLevelsOC (L := L) tag (List.range' a n)
          (selectedAt positions a, t, frB ((tableTreeOC lo tag depth T).run G) positions a n ++ rest))).length
        = (lvlPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) positions a n).length
  | 0, _, _, _, _, _ => ⟨Nat.zero_le _, fun _ _ => rfl⟩
  | n + 1, a, t, rest, han, ht => by
      set lv := (tableTreeOC lo tag depth T).run G with hlv
      have hfr : frB lv positions a (n + 1) ++ rest =
          sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest) := by
        unfold frB; rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
      have hps : lvlPs c (2 ^ depth) off lv positions a (n + 1) =
          parPs c (2 ^ depth) off lv a (selectedAt positions (a + 1)) ++ lvlPs c (2 ^ depth) off lv positions (a + 1) n := by
        unfold lvlPs; rw [List.range'_succ, List.flatMap_cons]
      rw [hfr, hps, List.range'_succ, List.length_append, parPs, List.length_map]
      obtain ⟨_, h2, h3⟩ := tabReadLevelOC_reaskOk lo G tag depth T c hc h64 off log hlog a (by omega)
        (selectedAt positions a) t (frB lv positions (a + 1) n ++ rest) ht
        (tabMissingStored lo G tag depth T positions hB a (by omega))
      rw [readLevelsOC, OC.queries_bind, List.length_append, OC.run_bind]
      cases hr : (readLevelOC (L := L) tag a
          (selectedAt positions a, t, sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest))).run G
        with
      | error e =>
          have h2' : (OC.queries G (readLevelOC (L := L) tag a (selectedAt positions a, t,
              sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest)))).length
              ≤ (selectedAt positions (a + 1)).length := h2
          refine ⟨?_, fun y hy => by simp [OC.run] at hy⟩
          dsimp only
          simp only [queries_ret, List.length_nil, Nat.add_zero]
          omega
      | ok x =>
          obtain ⟨next, rfl, h4, h5⟩ := h3 x hr
          obtain ⟨h6, h7⟩ := tabReadLevelsOC_len G tag depth T c hc h64 off log hlog positions hB n (a + 1) next rest
            (by omega) h4
          have h5' : (OC.queries G (readLevelOC (L := L) tag a (selectedAt positions a, t,
              sibB lv a (selectedAt positions a) ++ (frB lv positions (a + 1) n ++ rest)))).length
              = (selectedAt positions (a + 1)).length := h5
          have h6' : (OC.queries G (readLevelsOC (L := L) tag (List.range' (a + 1) n)
              (sortedUnique ((selectedAt positions a).map fun i => i / 2), next, frB lv positions (a + 1) n ++ rest))).length
              ≤ (lvlPs c (2 ^ depth) off lv positions (a + 1) n).length := h6
          dsimp only
          refine ⟨by omega, fun y hy => ?_⟩
          have h7' : (OC.queries G (readLevelsOC (L := L) tag (List.range' (a + 1) n)
              (sortedUnique ((selectedAt positions a).map fun i => i / 2), next, frB lv positions (a + 1) n ++ rest))).length
              = (lvlPs c (2 ^ depth) off lv positions (a + 1) n).length := h7 y hy
          omega

theorem tableTreeOC_expandOCR_len (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hD : D.depth = depth) (positions : List ℕ) (hlen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ depth) (hrows : ∀ i ∈ positions, (T.cols i).length = D.rows)
    (hcan : ∀ i ∈ positions, ∀ w ∈ T.cols i, w.Canon) (root : Dig) :
    (OC.queries G (expandOCR lo tag D root (tabHcW D positions T ((tableTreeOC lo tag depth T).run G)))).length
      ≤ (expPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) positions depth).length := by
  set lv := (tableTreeOC lo tag depth T).run G with hlv
  unfold expandOCR
  split
  · exact Nat.zero_le _
  · rename_i lim hlim
    have hd64 := jOutColumnsLimit_depth _ _ _ lim hlim
    have hBd : ∀ i ∈ positions, i < 2 ^ D.depth := fun i hi => by rw [hD]; exact hB i hi
    have hrd : rdMany (rdPosition D) D.count (tabHcW D positions T lv) =
        .ok (positions, (sortedUnique positions).flatMap (tabPayB T) ++ frB lv positions 0 D.depth) := by
      have h := rdMany_enc (r := rdPosition D) (enc := le64 ∘ UInt64.ofNat) (P := fun j => j < 2 ^ D.depth)
        (fun j r hj => rdPosition_enc D j hj hd64 r) positions
        ((sortedUnique positions).flatMap (tabPayB T) ++ frB lv positions 0 D.depth) hBd
      rw [hlen] at h; exact h
    rw [hrd]; dsimp only
    have hsel : ∀ i ∈ sortedUnique positions, i ∈ positions := fun i hi => ((sortedUnique_exact positions).2 i).mp hi
    obtain ⟨_, h2, r', t', h3, h4⟩ := tabReadInitOC_reaskOk lo G tag depth T c hc off log hlog D
      (sortedUnique positions) ∅ ∅ (frB lv positions 0 D.depth)
      (fun i hi => hB i (hsel i hi)) (fun i hi => hrows i (hsel i hi)) (fun i hi => hcan i (hsel i hi)) (nOk_empty lv)
    obtain ⟨hL1, _⟩ := tabReadLevelsOC_len lo G tag depth T c hc h64 off log hlog positions hB D.depth 0 t' []
      (by omega) h4
    rw [List.append_nil, ← List.range_eq_range'] at hL1
    have hsel0 : selectedAt positions 0 = sortedUnique positions := by simp [selectedAt]
    rw [hsel0, ← hlv, hD] at hL1
    rw [OC.queries_bind, h3]; dsimp only
    rw [queries_bind_eq_of_nil _ _ _ (fun x => by cases x <;> rfl)]
    rw [List.length_append, h2, expPs, List.length_append, flatMap_leafPs_length, hD]
    omega

theorem tableTreeOC_packOCR_len (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hD : D.depth = depth) (cs : List Block.Column) (hlen : cs.length = D.count)
    (hrows : ∀ x ∈ cs, (T.cols x.j).length = D.rows)
    (hcan : ∀ x ∈ cs, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ cs, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) (x.j, x.col, x.salt, x.path))
    (root : Dig) :
    (OC.queries G (packOCR lo tag D root (cs.flatMap encColumn))).length
      ≤ (expPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) (cs.map (·.j)) depth).length := by
  unfold packOCR
  cases hlim : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | error e =>
      have hpc : packCandidate D (cs.flatMap encColumn) = .error e := by
        unfold packCandidate; rw [hlim]; rfl
      rw [hpc]; exact Nat.zero_le _
  | ok lim =>
      rw [tableTreeOC_packCandidate_hcW D depth T ((tableTreeOC lo tag depth T).run G) lim hlim hD cs hlen hrows hok]
      rw [queries_bind_eq_of_nil _ _ _ (fun x => by cases x <;> rfl)]
      exact tableTreeOC_expandOCR_len lo G tag depth T c hc h64 off log hlog D hD (cs.map (·.j))
        (by simp [hlen])
        (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact (hok x hx).1)
        (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact hrows x hx)
        (fun i hi => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi; exact hcan x hx)
        root

/-- **`reaskOnly (expPs ...) (expandOCR ...)` is honest** on the honest compact wire of a stored `tableTreeOC`. -/
theorem honest_reaskOnly_expandOCR (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hD : D.depth = depth) (positions : List ℕ) (hlen : positions.length = D.count)
    (hB : ∀ i ∈ positions, i < 2 ^ depth) (hrows : ∀ i ∈ positions, (T.cols i).length = D.rows)
    (hcan : ∀ i ∈ positions, ∀ w ∈ T.cols i, w.Canon) (root : Dig) :
    Honest G (reaskOnly (expPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) positions depth)
      (expandOCR lo tag D root (tabHcW D positions T ((tableTreeOC lo tag depth T).run G)))) log :=
  honest_reaskOnly G _ _ log
    (tableTreeOC_expandOCR_reaskOk lo G tag depth T c hc h64 off log hlog D hD positions hlen hB hrows hcan root)
    (tableTreeOC_expandOCR_len lo G tag depth T c hc h64 off log hlog D hD positions hlen hB hrows hcan root)

/-- **`reaskOnly (expPs ...) (packOCR ...)` is honest** on honest encoded `Block.Column`s. -/
theorem honest_reaskOnly_packOCR (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (hD : D.depth = depth) (cs : List Block.Column) (hlen : cs.length = D.count)
    (hrows : ∀ x ∈ cs, (T.cols x.j).length = D.rows)
    (hcan : ∀ x ∈ cs, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ cs, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) (x.j, x.col, x.salt, x.path))
    (root : Dig) :
    Honest G (reaskOnly (expPs c (2 ^ depth) off ((tableTreeOC lo tag depth T).run G) (cs.map (·.j)) depth)
      (packOCR lo tag D root (cs.flatMap encColumn))) log :=
  honest_reaskOnly G _ _ log
    (tableTreeOC_packOCR_reaskOk lo G tag depth T c hc h64 off log hlog D hD cs hlen hrows hcan hok root)
    (tableTreeOC_packOCR_len lo G tag depth T c hc h64 off log hlog D hD cs hlen hrows hcan hok root)

end TabLen

/-! ## 2. Leaf, path-fold, and position-tag `reaskOnly` honesty -/

section Primitives

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

theorem honest_reaskOnly_colLeaf (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (j : ℕ) (hj : j < 2 ^ depth) (col : List Fp) (salt : Dig) (hcol : col = T.cols j) (hsalt : salt = T.salts j) :
    Honest G (reaskOnly (leafPs c off j) (colLeafOC lo tag col salt)) log := by
  subst hcol; subst hsalt
  refine honest_reaskOnly G _ _ log ?_ (by rw [hc j hj]; simp [leafPs])
  intro i hi _
  have hic : i < c := by simpa [leafPs] using hi
  obtain ⟨qv, hq⟩ : ∃ qv, (OC.queries G (colLeafOC lo tag (T.cols j) (T.salts j)))[i]? = some qv :=
    ⟨_, List.getElem?_eq_getElem (by rw [hc j hj]; exact hic)⟩
  have htr := gTree_leaf_getElem G tag (fun k => colLeafOC lo tag (T.cols k) (T.salts k)) (2 ^ depth) depth
    zeroDig c hc j i hj hic
  rw [← tableTreeOC_eq, hq] at htr
  have hl := hlog _ _ htr
  simp only [leafPs, List.getElem_map, List.getElem_range]
  refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hl, hq]

theorem honest_reaskOnly_payloadLeaf (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (D : Columns) (j : ℕ) (hj : j < 2 ^ depth) (hrows : (T.cols j).length = D.rows)
    (hcan : ∀ w ∈ T.cols j, w.Canon) :
    Honest G (reaskOnly (leafPs c off j) (payloadLeafOC lo tag D (tabPayB T j))) log := by
  rw [payloadLeafOC_tabPayB lo tag D T j hrows hcan]
  refine honest_reaskOnly G _ _ log ?_ ?_
  · intro i hi hiA
    have hqeq : OC.queries G ((colLeafOC lo tag (T.cols j) (T.salts j)).bind fun d => .ret (Except.ok d : Except String Dig)) =
        OC.queries G (colLeafOC lo tag (T.cols j) (T.salts j)) := by
      rw [OC.queries_bind, queries_ret, List.append_nil]
    rw [hqeq] at hiA ⊢
    have hic : i < c := by simpa [leafPs] using hi
    obtain ⟨qv, hq⟩ : ∃ qv, (OC.queries G (colLeafOC lo tag (T.cols j) (T.salts j)))[i]? = some qv :=
      ⟨_, List.getElem?_eq_getElem hiA⟩
    have htr := gTree_leaf_getElem G tag (fun k => colLeafOC lo tag (T.cols k) (T.salts k)) (2 ^ depth) depth
      zeroDig c hc j i hj hic
    rw [← tableTreeOC_eq, hq] at htr
    have hl := hlog _ _ htr
    simp only [leafPs, List.getElem_map, List.getElem_range]
    refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hl, hq]
  · rw [OC.queries_bind, queries_ret, List.append_nil, hc j hj]; simp [leafPs]

theorem honest_reaskOnly_foldPath (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table)
    (c : ℕ) (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (j : ℕ) (col : List Fp) (salt : Dig) (path : List Dig)
    (hok : PcsColOk depth T ((tableTreeOC lo tag depth T).run G) (j, col, salt, path)) :
    Honest G (reaskOnly (pathPs c (2 ^ depth) off j ((tableTreeOC lo tag depth T).run G) 0 depth)
      (jcFoldPathOC tag ((colLeafOC lo tag (T.cols j) (T.salts j)).run G) j path)) log := by
  obtain ⟨hj, _, _, hpl, hpath⟩ := hok
  dsimp only at hj hpl hpath
  rw [tableTreeOC_eq] at hlog ⊢
  have hcur : (((gTreeOC tag (fun k => colLeafOC lo tag (T.cols k) (T.salts k))
      (2 ^ depth) depth zeroDig).run G).getD 0 #[])[j / 2 ^ 0]? =
      some ((colLeafOC lo tag (T.cols j) (T.salts j)).run G) := by
    rw [gTree_run, treeLevelsOC_run_head, ocMap_run, pow_zero, Nat.div_one, List.getElem?_toArray,
      List.getElem?_map, List.getElem?_range hj]; rfl
  have hfp := gFoldPath_reaskOk G tag (fun k => colLeafOC lo tag (T.cols k) (T.salts k)) (2 ^ depth) depth zeroDig
    c hc h64 j off log hlog depth 0 _ path (by omega) hpl
    (fun u hu => by rw [Nat.zero_add]; exact hpath u hu) hcur
  rw [pow_zero, Nat.div_one] at hfp
  refine honest_reaskOnly G _ _ log hfp ?_
  rw [foldPath_queries_length G tag h64, hpl]
  simp [pathPs]

/-- The two `posOC t` queries are stored in `log` starting at `prevPos`. -/
def PosStored (G : QB L → Dig) (t : Tr) (prevPos : ℕ) (log : List (QB L)) : Prop :=
  ∀ i < (OC.queries G (posOC (L := L) t)).length, log[prevPos + i]? = (OC.queries G (posOC (L := L) t))[i]?

theorem honest_reaskOnly_posOC (G : QB L → Dig) (t : Tr) (prevPos : ℕ) (log : List (QB L))
    (hpos : PosStored G t prevPos log) :
    Honest G (reaskOnly [prevPos, prevPos + 1] (posOC (L := L) t)) log := by
  have hlist : [prevPos, prevPos + 1] = (List.range 2).map (prevPos + ·) := by simp [List.range_succ]
  rw [hlist]
  refine honest_reaskOnly G _ _ log
    (reaskOk_blk G (posOC t) (OC.queries G (posOC t)) log prevPos 2 (List.prefix_refl _) hpos) ?_
  rw [List.length_map, List.length_range]
  exact OC.length_queries_le G _ _ (posOC_bounded t)

end Primitives

/-! ## 3. Frame writers and emitters honesty -/

section Writers

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

theorem honest_packMaskT (G : QB L → Dig) (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening)
    (T : Table) (cL offM c : ℕ) (log : List (QB L))
    (hc : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 T))[x]? = some q → log[offM + x]? = some q)
    (hD : (maskColumns g).depth = 12) (hlen : opening.columns.length = (maskColumns g).count)
    (hrows : ∀ x ∈ opening.columns, (T.cols x.j).length = (maskColumns g).rows)
    (hcan : ∀ x ∈ opening.columns, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ opening.columns, PcsColOk 12 T ((tableTreeOC lo tag 12 T).run G) (x.j, x.col, x.salt, x.path)) :
    Honest G (packMaskT lo tag g root opening cL offM ((tableTreeOC lo tag 12 T).run G) c) log := by
  unfold packMaskT
  cases retainedMaskExtent g with
  | error e => trivial
  | ok extent =>
      dsimp only
      split_ifs
      · trivial
      · unfold B1SlotLoop.ebindC
        refine b1eh_honest_bind G _ c _ log ?_ fun r _ _ _ _ _ => by cases r <;> trivial
        exact honest_reaskOnly_packOCR lo G tag 12 T cL hc h64 offM log hlog (maskColumns g) hD opening.columns
          hlen hrows hcan hok root

theorem honest_encodeBlockJT (G : QB L → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame)
    (binding start endTag : Dig) (T : Table) (cL offM c : ℕ) (log : List (QB L))
    (hc : ∀ i < 2 ^ 12, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag 12 T))[x]? = some q → log[offM + x]? = some q)
    (hD : (maskColumns g).depth = 12) (hlen : f.maskOpen.columns.length = (maskColumns g).count)
    (hrows : ∀ x ∈ f.maskOpen.columns, (T.cols x.j).length = (maskColumns g).rows)
    (hcan : ∀ x ∈ f.maskOpen.columns, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ f.maskOpen.columns, PcsColOk 12 T ((tableTreeOC lo tag 12 T).run G) (x.j, x.col, x.salt, x.path)) :
    Honest G (encodeBlockJT lo tag g rev2 k f binding start endTag cL offM ((tableTreeOC lo tag 12 T).run G) c) log := by
  unfold encodeBlockJT
  cases ZK60.J.Blk.jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => trivial
  | ok limit =>
      dsimp only
      split_ifs
      · trivial
      · unfold B1SlotLoop.ebindC
        refine b1eh_honest_bind G _ c _ log
          (honest_packMaskT lo G tag g f.maskRoot f.maskOpen T cL offM c log hc h64 hlog hD hlen hrows hcan hok)
          fun r _ _ _ _ _ => by cases r <;> trivial

theorem honest_groupPackT (G : QB L → Dig) (tag : MTag) (d : InWire.Group) (ordinary : List UInt8)
    (depth : ℕ) (T : Table) (cL off c : ℕ) (cs : List Block.Column) (log : List (QB L))
    (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (hD : d.columns.depth = depth) (hlen : cs.length = d.columns.count)
    (hrows : ∀ x ∈ cs, (T.cols x.j).length = d.columns.rows)
    (hcan : ∀ x ∈ cs, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ cs, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) (x.j, x.col, x.salt, x.path))
    (hgp : ∀ p first, gpPre d ordinary = .ok (p, first) → p.2 = cs.flatMap encColumn ∧ first ∈ cs) :
    Honest G (groupPackT lo tag d ordinary cL (depth, off, (tableTreeOC lo tag depth T).run G, cs.map (·.j)) c) log := by
  unfold groupPackT
  cases hpre : gpPre d ordinary with
  | error e => trivial
  | ok pf =>
      obtain ⟨p, first⟩ := pf
      obtain ⟨hp2, hmem⟩ := hgp p first hpre
      obtain ⟨hj, hcol, hsalt, hpl, hpath⟩ := hok first hmem
      dsimp only at hj hcol hsalt hpl hpath ⊢
      refine b1eh_honest_bind G _ c _ log
        (honest_reaskOnly_colLeaf lo G tag depth T cL hc off log hlog first.j hj first.col first.salt hcol hsalt)
        fun leaf c1 log1 hleaf hc1 hlog1 => ?_
      have hrl1 : rlog G (reaskOnly (leafPs cL off first.j) (colLeafOC lo tag first.col first.salt)) = [] :=
        rlog_reaskOnly G _ _
      rw [hrl1, List.append_nil] at hlog1
      rw [hlog1]
      have hleaf_eq : leaf = (colLeafOC lo tag (T.cols first.j) (T.salts first.j)).run G := by
        rw [hleaf, run_reaskOnly, hcol, hsalt]
      refine b1eh_honest_bind G _ c1 _ log
        (by
          rw [hleaf_eq]
          exact honest_reaskOnly_foldPath lo G tag depth T cL hc h64 off log hlog first.j first.col first.salt
            first.path (hok first hmem))
        fun root c2 log2 hroot hc2 hlog2 => ?_
      have hrl2 : rlog G (reaskOnly (pathPs cL (2 ^ depth) off first.j ((tableTreeOC lo tag depth T).run G) 0 depth)
          (jcFoldPathOC tag leaf first.j first.path)) = [] := rlog_reaskOnly G _ _
      rw [hrl2, List.append_nil] at hlog2
      rw [hlog2, hp2]
      unfold B1SlotLoop.ebindC
      refine b1eh_honest_bind G _ c2 _ log ?_ fun r _ _ _ _ _ => by cases r <;> trivial
      exact honest_reaskOnly_packOCR lo G tag depth T cL hc h64 off log hlog d.columns hD cs hlen hrows hcan hok root

theorem honest_writeGroupsT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (cL : ℕ) (gInfo : ℕ → GrpInfo) :
    ∀ (is : List ℕ) (raw : List UInt8) (c : ℕ) (log : List (QB L)),
      (∀ i ∈ is, ∀ r d plain after, wgPre g i r = .ok (d, plain, after) →
        Honest G (groupPackT lo tag d plain cL (gInfo i) c) log) →
      Honest G (writeGroupsT lo tag g cL gInfo is raw c) log
  | [], _, _, _, _ => trivial
  | i :: rest, raw, c, log, hstep => by
      rw [writeGroupsT]
      cases hwg : wgPre g i raw with
      | error e => trivial
      | ok x =>
          obtain ⟨d, plain, after⟩ := x
          dsimp only
          unfold B1SlotLoop.ebindC
          refine b1eh_honest_bind G _ c _ log (hstep i (by simp) raw d plain after hwg) fun r1 c1 log1 _ hc1 hlog1 => ?_
          rw [rlog_groupPackT] at hc1 hlog1
          simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc1 hlog1
          cases r1 with
          | error e => trivial
          | ok compact =>
              dsimp only
              rw [hc1, hlog1]
              refine b1eh_honest_bind G _ c _ log
                (honest_writeGroupsT G tag g cL gInfo rest after c log fun j hj => hstep j (by simp [hj]))
                fun r2 _ _ _ _ _ => by cases r2 <;> trivial

theorem honest_encodeInJT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg)
    (root binding start endTag : Dig) (cL : ℕ) (gInfo : ℕ → GrpInfo) (c : ℕ) (log : List (QB L))
    (hstep : ∀ header body afterBody, eiPre g s binding start endTag = .ok (header, body, afterBody) →
      ∀ i ∈ ([0, 1, 2, 3] : List ℕ), ∀ r d plain after, wgPre g i r = .ok (d, plain, after) →
        Honest G (groupPackT lo tag d plain cL (gInfo i) c) log) :
    Honest G (encodeInJT lo tag g s root binding start endTag cL gInfo c) log := by
  unfold encodeInJT
  cases hei : eiPre g s binding start endTag with
  | error e => trivial
  | ok x =>
      obtain ⟨header, body, afterBody⟩ := x
      dsimp only
      unfold B1SlotLoop.ebindC
      refine b1eh_honest_bind G _ c _ log
        (honest_writeGroupsT lo G tag g cL gInfo [0, 1, 2, 3] afterBody c log (hstep header body afterBody hei))
        fun r _ _ _ _ _ => by cases r <;> trivial

theorem honest_nativeRootT (G : QB L → Dig) (tag : MTag) (D : Columns) (native : List UInt8)
    (depth : ℕ) (T : Table) (cL off c : ℕ) (cs : List Block.Column) (log : List (QB L))
    (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (hrows : ∀ x ∈ cs, (T.cols x.j).length = D.rows)
    (hcan : ∀ x ∈ cs, ∀ w ∈ T.cols x.j, w.Canon)
    (hok : ∀ x ∈ cs, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) (x.j, x.col, x.salt, x.path))
    (hrd : ∀ i raw path rest, rdRecord D native = .ok ((i, raw, path), rest) →
      ∃ x ∈ cs, i = x.j ∧ raw = tabPayB T x.j ∧ path = x.path) :
    Honest G (nativeRootT lo tag D native cL (depth, off, (tableTreeOC lo tag depth T).run G, cs.map (·.j)) c) log := by
  unfold nativeRootT
  cases hr : rdRecord D native with
  | error e => trivial
  | ok p =>
      obtain ⟨⟨i, raw, path⟩, rest⟩ := p
      obtain ⟨x, hx, rfl, rfl, rfl⟩ := hrd i raw path rest hr
      obtain ⟨hj, _, _, _, _⟩ := hok x hx
      dsimp only at hj ⊢
      unfold B1SlotLoop.ebindC
      refine b1eh_honest_bind G _ c _ log
        (honest_reaskOnly_payloadLeaf lo G tag depth T cL hc off log hlog D x.j hj (hrows x hx) (hcan x hx))
        fun r1 c1 log1 hr1 hc1 hlog1 => ?_
      rw [rlog_reaskOnly, List.append_nil] at hlog1
      rw [hlog1]
      cases r1 with
      | error e => trivial
      | ok leaf =>
          dsimp only
          have hleaf : leaf = (colLeafOC lo tag (T.cols x.j) (T.salts x.j)).run G := by
            have h1 := hr1.symm
            rw [run_reaskOnly, payloadLeafOC_tabPayB lo tag D T x.j (hrows x hx) (hcan x hx), OC.run_bind] at h1
            exact (Except.ok.inj h1).symm
          rw [hleaf]
          refine b1eh_honest_bind G _ c1 _ log
            (honest_reaskOnly_foldPath lo G tag depth T cL hc h64 off log hlog x.j x.col x.salt x.path (hok x hx))
            fun _ _ _ _ _ _ => trivial

theorem honest_packOutT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (ordinary : List UInt8)
    (depth : ℕ) (T : Table) (cL off c : ℕ) (cs : List Block.Column) (log : List (QB L))
    (hc : ∀ j < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols j) (T.salts j))).length = cL) (h64 : 64 ≤ L)
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (hpo : ∀ d head native, poPre g i ordinary = .ok (d, head, native) →
      d.depth = depth ∧ cs.length = d.count ∧ (∀ x ∈ cs, (T.cols x.j).length = d.rows) ∧
      (∀ x ∈ cs, ∀ w ∈ T.cols x.j, w.Canon) ∧
      (∀ x ∈ cs, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) (x.j, x.col, x.salt, x.path)) ∧
      native = cs.flatMap encColumn ∧
      (∀ j raw path rest, rdRecord d native = .ok ((j, raw, path), rest) →
        ∃ x ∈ cs, j = x.j ∧ raw = tabPayB T x.j ∧ path = x.path)) :
    Honest G (packOutT lo tag g i ordinary cL (depth, off, (tableTreeOC lo tag depth T).run G, cs.map (·.j)) c) log := by
  unfold packOutT
  cases hp : poPre g i ordinary with
  | error e => trivial
  | ok x =>
      obtain ⟨d, head, native⟩ := x
      obtain ⟨hD, hlen, hrows, hcan, hok, hnat, hrd⟩ := hpo d head native hp
      dsimp only
      unfold B1SlotLoop.ebindC
      refine b1eh_honest_bind G _ c _ log
        (honest_nativeRootT lo G tag d native depth T cL off c cs log hc h64 hlog hrows hcan hok hrd)
        fun r1 c1 log1 _ _ hlog1 => ?_
      rw [rlog_nativeRootT, List.append_nil] at hlog1
      rw [hlog1]
      cases r1 with
      | error e => trivial
      | ok root =>
          dsimp only
          rw [hnat]
          refine b1eh_honest_bind G _ c1 _ log
            (honest_reaskOnly_packOCR lo G tag depth T cL hc h64 off log hlog d hD cs hlen hrows hcan hok root)
            fun r2 _ _ _ _ _ => by cases r2 <;> trivial

theorem honest_encodeJOutT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo) (s : StageSeg)
    (jointBytes : List UInt8) (binding start endTag : Dig) (cL : ℕ) (gInfo : ℕ → GrpInfo) (c : ℕ) (log : List (QB L))
    (h0 : ∀ leading m, ejPre g J s jointBytes binding start endTag = .ok (leading, m) →
      Honest G (packOutT lo tag g 0 m.1 cL (gInfo 0) c) log)
    (h1 : ∀ leading m a, ejPre g J s jointBytes binding start endTag = .ok (leading, m) →
      jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 = .ok a →
      Honest G (packOutT lo tag g 1 a.1 cL (gInfo 1) c) log)
    (h2 : ∀ leading m a h, ejPre g J s jointBytes binding start endTag = .ok (leading, m) →
      jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 = .ok a →
      jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2 = .ok h →
      Honest G (packOutT lo tag g 2 h.1 cL (gInfo 2) c) log) :
    Honest G (encodeJOutT lo tag g J s jointBytes binding start endTag cL gInfo c) log := by
  unfold encodeJOutT
  cases hej : ejPre g J s jointBytes binding start endTag with
  | error e => trivial
  | ok x =>
      obtain ⟨leading, m⟩ := x
      dsimp only
      unfold B1SlotLoop.ebindC
      refine b1eh_honest_bind G _ c _ log (h0 leading m hej) fun r0 c1 log1 _ hc1 hlog1 => ?_
      rw [rlog_packOutT] at hc1 hlog1
      simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc1 hlog1
      cases r0 with
      | error e => trivial
      | ok cm =>
          dsimp only
          cases ha : jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 with
          | error e => trivial
          | ok a =>
              dsimp only
              rw [hc1, hlog1]
              refine b1eh_honest_bind G _ c _ log (h1 leading m a hej ha) fun r1 c2 log2 _ hc2 hlog2 => ?_
              rw [rlog_packOutT] at hc2 hlog2
              simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc2 hlog2
              cases r1 with
              | error e => trivial
              | ok ca =>
                  dsimp only
                  cases hh : jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2 with
                  | error e => trivial
                  | ok h =>
                      dsimp only
                      rw [hc2, hlog2]
                      refine b1eh_honest_bind G _ c _ log (h2 leading m a h hej ha hh)
                        fun r2 _ _ _ _ _ => by cases r2 <;> trivial

end Writers

/-! ## 4. Generic emitter honesty (`emitJInT`, `emitBlockT`, `emitJOutT`) -/

section EmitH

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {Source Wide : Type}

theorem honest_emitJInT (G : QB L → Dig) (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom)
    (depthAH depthTok offTok : ℕ) (lvTok : List (Array Dig)) (cL : ℕ)
    (proveT : State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × InCI)))
    (before : State (Owner Source)) (c : ℕ) (log : List (QB L))
    (hp : ∀ w t c2 log2,
      w = (posOC before.transcript).run G →
      t = (jOpsOC before.transcript (jBindOps (stmtD before.binding) before.owner.sourceSeal.root)).run G →
      c2 = c + (OC.queries G (posOC before.transcript)).length +
        (OC.queries G (jOpsOC before.transcript (jBindOps (stmtD before.binding) before.owner.sourceSeal.root))).length →
      log2 = log ++ OC.queries G (posOC before.transcript) ++
        OC.queries G (jOpsOC before.transcript (jBindOps (stmtD before.binding) before.owner.sourceSeal.root)) →
      Honest G (proveT ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ c2) log2 ∧
      ∀ r endTag c4 log4,
        (proveT ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ c2).run G = .ok r →
        endTag = (posOC r.1.2.2.2).run G →
        c4 = c2 + (rlog G (proveT ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ c2)).length +
          (OC.queries G (posOC r.1.2.2.2)).length →
        log4 = log2 ++ rlog G (proveT ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ c2) ++
          OC.queries G (posOC r.1.2.2.2) →
        Honest G (encodeInJT lo tag g r.1.1 before.owner.sourceSeal.root before.binding w endTag cL
          (inGrpInfo depthAH depthTok offTok lvTok r.2 r.1.1) c4) log4) :
    Honest G (emitJInT lo stmtD tag g depthAH depthTok offTok lvTok cL proveT before c) log := by
  unfold emitJInT
  split_ifs
  · refine honest_bindC_ofOC G _ c _ log fun w c1 log1 hw hc1 hlog1 => ?_
    refine honest_bindC_ofOC G _ c1 _ log1 fun t c2 log2 ht hc2 hlog2 => ?_
    have hc2' : c2 = c + (OC.queries G (posOC before.transcript)).length +
        (OC.queries G (jOpsOC before.transcript (jBindOps (stmtD before.binding) before.owner.sourceSeal.root))).length := by
      omega
    have hlog2' : log2 = log ++ OC.queries G (posOC before.transcript) ++
        OC.queries G (jOpsOC before.transcript (jBindOps (stmtD before.binding) before.owner.sourceSeal.root)) := by
      rw [hlog2, hlog1]
    obtain ⟨hpr, henc⟩ := hp w t c2 log2 hw ht hc2' hlog2'
    unfold B1SlotLoop.ebindC
    refine b1eh_honest_bind G _ c2 _ log2 hpr fun r c3 log3 hr hc3 hlog3 => ?_
    cases r with
    | error e => trivial
    | ok rv =>
        dsimp only at hr hc3 hlog3 ⊢
        refine honest_bindC_ofOC G _ c3 _ log3 fun endTag c4 log4 hend hc4 hlog4 => ?_
        have hc4' : c4 = c2 + (rlog G (proveT ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root,
            before.joint, before.owner⟩ c2)).length + (OC.queries G (posOC rv.1.2.2.2)).length := by omega
        have hlog4' : log4 = log2 ++ rlog G (proveT ⟨before.cursor, t, before.binding, some before.owner.sourceSeal.root,
            before.joint, before.owner⟩ c2) ++ OC.queries G (posOC rv.1.2.2.2) := by rw [hlog4, hlog3]
        refine b1eh_honest_bind G _ c4 _ log4 (henc rv endTag c4 log4 hr.symm hend hc4' hlog4')
          fun r2 _ _ _ _ _ => by cases r2 <;> trivial
  · trivial

theorem honest_emitBlockT (G : QB L → Dig) (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom)
    (rev2 : Fin blocks → Bool) (cL : ℕ)
    (proveT : Fin blocks → WireRun.RunState Source → ℕ →
      TOC (QB L) Dig (Except String ((JFrame × LivePairs × Census × Tr) × BlkI)))
    (k : Fin blocks) (before : WireRun.RunState Source) (prevPos c : ℕ) (log : List (QB L))
    (hpos : PosStored G before.transcript prevPos log)
    (hp : ∀ t c2 log2,
      t = (jOpsOC before.transcript (jStageOps k.val (bdig k.val))).run G →
      c2 = c + (OC.queries G (jOpsOC before.transcript (jStageOps k.val (bdig k.val)))).length →
      log2 = log ++ OC.queries G (jOpsOC before.transcript (jStageOps k.val (bdig k.val))) →
      Honest G (proveT k { before with transcript := t } c2) log2 ∧
      ∀ r endTag c4 log4,
        (proveT k { before with transcript := t } c2).run G = .ok r →
        endTag = (posOC r.1.2.2.2).run G →
        c4 = c2 + (rlog G (proveT k { before with transcript := t } c2)).length +
          (OC.queries G (posOC r.1.2.2.2)).length →
        log4 = log2 ++ rlog G (proveT k { before with transcript := t } c2) ++ OC.queries G (posOC r.1.2.2.2) →
        Honest G (encodeBlockJT lo tag (geom k) (rev2 k) k r.1.1 before.binding ((posOC before.transcript).run G) endTag
          cL r.2.offM r.2.lvM c4) log4) :
    Honest G (emitBlockT lo tag bdig geom rev2 cL proveT k before prevPos c) log := by
  unfold emitBlockT
  split_ifs
  · trivial
  · refine b1eh_honest_bind G _ c _ log (honest_reaskOnly_posOC G before.transcript prevPos log hpos)
      fun start c1 log1 hst hc1 hlog1 => ?_
    rw [rlog_reaskOnly] at hc1 hlog1
    simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc1 hlog1
    rw [hc1, hlog1]
    have hst' : start = (posOC before.transcript).run G := by rw [hst, run_reaskOnly]
    refine honest_bindC_ofOC G _ c _ log fun t c2 log2 ht hc2 hlog2 => ?_
    obtain ⟨hpr, henc⟩ := hp t c2 log2 ht hc2 hlog2
    unfold B1SlotLoop.ebindC
    refine b1eh_honest_bind G _ c2 _ log2 hpr fun r c3 log3 hr hc3 hlog3 => ?_
    cases r with
    | error e => trivial
    | ok rv =>
        dsimp only
        refine honest_bindC_ofOC G _ c3 _ log3 fun endTag c4 log4 hend hc4 hlog4 => ?_
        have hc4' : c4 = c2 + (rlog G (proveT k { before with transcript := t } c2)).length +
            (OC.queries G (posOC rv.1.2.2.2)).length := by omega
        have hlog4' : log4 = log2 ++ rlog G (proveT k { before with transcript := t } c2) ++
            OC.queries G (posOC rv.1.2.2.2) := by rw [hlog4, hlog3]
        rw [hst']
        refine b1eh_honest_bind G _ c4 _ log4 (henc rv endTag c4 log4 hr.symm hend hc4' hlog4')
          fun r2 _ _ _ _ _ => by cases r2 <;> trivial

theorem honest_emitJOutT (G : QB L → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo) (depthAH cL : ℕ)
    (evalClaims : Census → Option Wide)
    (attachT : Source → Wide → Tr → ℕ → TOC (QB L) Dig (Option ((List UInt8 × Tr) × JInfo)))
    (proveT : State (Owner Source) → ℕ → TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × OutCI)))
    (before : State (Owner Source)) (prevPos c : ℕ) (log : List (QB L))
    (hpos : PosStored G before.transcript prevPos log)
    (hpr : Honest G (proveT before c) log)
    (hcont : ∀ r c1 log1,
      (proveT before c).run G = .ok r →
      c1 = c + (rlog G (proveT before c)).length →
      log1 = log ++ rlog G (proveT before c) →
      (∀ cn w, finishCensusProjection ⟨r.1.2.1.next, r.1.2.2.1⟩ = some cn → evalClaims cn = some w →
        Honest G (attachT before.owner.sourceSeal.source w r.1.2.2.2 c1) log1) ∧
      ∀ finished jInfo c2 log2,
        (finishJointT evalClaims attachT before.owner.sourceSeal.source r.1.2.1 r.1.2.2.1 r.1.2.2.2 c1).run G =
          some (finished, jInfo) →
        c2 = c1 + (rlog G (finishJointT evalClaims attachT before.owner.sourceSeal.source r.1.2.1 r.1.2.2.1
          r.1.2.2.2 c1)).length →
        log2 = log1 ++ rlog G (finishJointT evalClaims attachT before.owner.sourceSeal.source r.1.2.1 r.1.2.2.1
          r.1.2.2.2 c1) →
        ∀ et c4 log4, et = (posOC finished.afterTower).run G →
          c4 = c2 + (OC.queries G (posOC finished.afterTower)).length →
          log4 = log2 ++ OC.queries G (posOC finished.afterTower) →
          Honest G (encodeJOutT lo tag g J r.1.1 finished.proof before.binding ((posOC before.transcript).run G) et cL
            (outGrpInfo depthAH r.2 r.1.1) c4) log4) :
    Honest G (emitJOutT lo tag g J depthAH cL evalClaims attachT proveT before prevPos c) log := by
  unfold emitJOutT B1SlotLoop.ebindC
  refine b1eh_honest_bind G _ c _ log hpr fun r c1 log1 hr hc1 hlog1 => ?_
  cases r with
  | error e => trivial
  | ok rv =>
      dsimp only
      split_ifs
      · trivial
      · cases InWire.validateStageWireShape g rv.1.1 with
        | error e => trivial
        | ok _ =>
            dsimp only
            obtain ⟨hatt, henc⟩ := hcont rv c1 log1 hr.symm hc1 hlog1
            have hfj : Honest G (finishJointT evalClaims attachT before.owner.sourceSeal.source rv.1.2.1 rv.1.2.2.1
                rv.1.2.2.2 c1) log1 := by
              unfold finishJointT
              cases hcn : finishCensusProjection ⟨rv.1.2.1.next, rv.1.2.2.1⟩ with
              | none => trivial
              | some cn =>
                  dsimp only
                  cases hw : evalClaims cn with
                  | none => trivial
                  | some w =>
                      dsimp only
                      exact b1eh_honest_bind G _ c1 _ log1 (hatt cn w hcn hw) fun _ _ _ _ _ _ => trivial
            refine b1eh_honest_bind G _ c1 _ log1 hfj fun fo c2 log2 hfo hc2 hlog2 => ?_
            cases fo with
            | none => trivial
            | some fj =>
                obtain ⟨finished, jInfo⟩ := fj
                dsimp only
                have hpfx : log <+: log2 := (hlog1 ▸ List.prefix_append _ _).trans (hlog2 ▸ List.prefix_append _ _)
                have hpos2 : ∀ i < (OC.queries G (posOC (L := L) before.transcript)).length,
                    log2[prevPos + i]? = (OC.queries G (posOC (L := L) before.transcript))[i]? := fun i hi => by
                  have h1 := hpos i hi
                  rw [List.getElem?_eq_getElem hi] at h1 ⊢
                  exact b1_get_pfx hpfx h1
                refine b1eh_honest_bind G _ c2 _ log2 (honest_reaskOnly_posOC G before.transcript prevPos log2 hpos2)
                  fun st c3 log3 hst hc3 hlog3 => ?_
                rw [rlog_reaskOnly] at hc3 hlog3
                simp only [List.length_nil, Nat.add_zero, List.append_nil] at hc3 hlog3
                rw [hc3, hlog3]
                have hst' : st = (posOC before.transcript).run G := by rw [hst, run_reaskOnly]
                refine honest_bindC_ofOC G _ c2 _ log2 fun et c4 log4 het hc4 hlog4 => ?_
                rw [hst']
                refine b1eh_honest_bind G _ c4 _ log4
                  (henc finished jInfo c2 log2 hfo.symm hc2 hlog2 et c4 log4 het hc4 hlog4)
                  fun r2 _ _ _ _ _ => by cases r2 <;> trivial

end EmitH

/-! ## 5. Non-vacuity: `honest_reaskOnly_posOC` positive fixture and empty-log failure control -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = tr0
  honestAccepts t :=
    ∀ G : QB 64 → Dig,
      PosStored G t 0 (OC.queries G (posOC (L := 64) t)) ∧
      Honest G (reaskOnly [0, 1] (posOC (L := 64) t)) (OC.queries G (posOC (L := 64) t)) ∧
      ¬ Honest G (reaskOnly [0, 1] (posOC (L := 64) t)) []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨tr0, rfl, fun G => ⟨fun i _ => by simp, honest_reaskOnly_posOC G tr0 0 (OC.queries G (posOC tr0))
    (fun i _ => by simp), ?_⟩⟩
  intro h
  have h47 : (squeezeMsg tr0.state tr0.counter).length ≤ 64 := by
    simp [squeezeMsg, squeezeTag, le64_length]
  unfold posOC ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC.liftHashOC at h
  simp only [h47, ↓reduceDIte, OC.bind, reaskOnly, Honest] at h
  exact Nat.not_lt_zero 0 h.1

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1EmitH
