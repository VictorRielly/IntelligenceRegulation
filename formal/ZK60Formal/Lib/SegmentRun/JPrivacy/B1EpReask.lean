/-
Route (b1), D110: endpoint mask and PCS re-ask lemmas shared by the block, IN-C, OUT-C, and receipt-verifier twins.

* `readPath_sib` / `readPath_length`: paths read from `ProverCommit.treeLevels` hold the exact stored siblings and have
  length equal to the tree depth.
* `maskProveOC_queries` / `maskProveOC_cols_ok`: the mask opener's query log equals `B1TOCMask.mvPQ`, and every opened
  column satisfies `B1TOCMask.MaskColOk` against the committed mask tree.
* `PcsColOk`, `pcsColsPs`, `colsCheckOC_reaskOk`, `pvPQ`, `pcsVerifyOC_reaskOk`, `pcsProveOC_queries`,
  `pcsProveOC_cols_ok`: generic-depth PCS twin of `B1TOCMask` for `QLEpV.pcsVerifyOC` / `pcsAtOC` re-asking
  `QLOpen.pcsProveOC` and `QLOpen.tableTreeOC`.
* `openingChallengesOC_ok_queries_eq_rhosOC`: an accepted `checkOpeningOC` (`openingChallengesOC`) asks the exact same
  query sequence as `QLOpen.rhosOC`, so `pcsStoredOC` re-asks `checkOpeningOC`'s draws with zero duplicate fresh points.

Fixture: `readPath_sib` on a depth-1 two-leaf tree reads sibling `1` for index `0`, and `pcsColsPs` of an empty column
list is honest for `colsCheckOC`; failure control: a mismatched column index refuses with no query.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCMask
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEpV
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpenAH

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1EpReask

open ZK60 ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab mCol pGroups ofMO ofOZ)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcFoldPathOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (queries_ret ocMap_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC readPath qlTreeLevels_zero qlTreeLevels_succ
  qlTreeLevels_cons lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC tableTreeOC_run rhosOC absorbVecsOC pcsProveOC pIdx_lt)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC mIdx_lt)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (groupDrawsOC gdFoldOC openingChallengesOC colsCheckOC pcsVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCBase (listOk_append listOk_range reaskOk_of_prefix)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited sibI leafPs pathPs)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (foldPath_queries_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCTree (treeLevelsOC_run_head)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask (gTreeOC tableTreeOC_eq gTree_run gTree_leaf_getElem gFoldPath_reaskOk
  MaskColOk mvPQ)
open private treeLevels from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. Siblings and lengths of paths read from `treeLevels` -/

section Sib

/-- **The stored path reads, level by level, the stored sibling** of a position below `2^h`. -/
theorem readPath_sib (node : Dig → Dig → Dig) (fb : Dig) : ∀ (h : ℕ) (cur : Array Dig) (j : ℕ), cur.size = 2 ^ h →
    j < 2 ^ h → ∀ u < (readPath fb (treeLevels node fb h cur) j).length,
      ((treeLevels node fb h cur).getD u #[])[sibI (j / 2 ^ u)]? = (readPath fb (treeLevels node fb h cur) j)[u]?
  | 0, cur, j, _, _ => by
      intro u hu
      rw [qlTreeLevels_zero] at hu
      simp [readPath] at hu
  | h + 1, cur, j, hs, hj => by
      have hus : (((List.range (cur.size / 2)).map fun i =>
          node (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb)).toArray).size = 2 ^ h := by
        simp only [List.size_toArray, List.length_map, List.length_range, hs, pow_succ]
        omega
      obtain ⟨r, hr⟩ := qlTreeLevels_cons node fb h (((List.range (cur.size / 2)).map fun i =>
          node (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb)).toArray)
      have ih := readPath_sib node fb h _ (j / 2) hus (by rw [pow_succ] at hj; omega)
      rw [hr] at ih
      intro u hu
      rw [qlTreeLevels_succ, hr] at hu ⊢
      rw [readPath] at hu ⊢
      cases u with
      | zero =>
          have hsb : sibI j < cur.size := by
            unfold sibI
            rw [hs]
            split_ifs with hp
            · have : 2 ^ (h + 1) % 2 = 0 := by rw [pow_succ]; omega
              omega
            · omega
          simp only [List.getD_cons_zero, pow_zero, Nat.div_one, List.getElem?_cons_zero]
          rw [Array.getElem?_eq_getElem hsb]
          unfold sibI at hsb ⊢
          rw [Array.getElem?_eq_getElem hsb, Option.getD_some]
      | succ u =>
          simp only [List.getD_cons_succ, List.getElem?_cons_succ]
          rw [pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
          exact ih u (by simpa using hu)

/-- The length of a path read from `treeLevels node fb h cur` is `h`. -/
theorem readPath_length (node : Dig → Dig → Dig) (fb : Dig) :
    ∀ (h : ℕ) (cur : Array Dig) (j : ℕ), (readPath fb (treeLevels node fb h cur) j).length = h
  | 0, cur, j => by
      rw [qlTreeLevels_zero]
      rfl
  | h + 1, cur, j => by
      set next := ((List.range (cur.size / 2)).map fun i =>
          node (cur[2 * i]?.getD fb) (cur[2 * i + 1]?.getD fb)).toArray
      obtain ⟨r, hr⟩ := qlTreeLevels_cons node fb h next
      have ih := readPath_length node fb h next (j / 2)
      rw [hr] at ih
      rw [qlTreeLevels_succ, hr, readPath]
      simpa using congrArg Nat.succ ih

end Sib

/-! ## 2. Mask opener queries and honest opened columns -/

section MaskOp

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The mask opener's query log equals `mvPQ`** of the opening it returns. -/
theorem maskProveOC_queries (G : QB L → Dig) (lv : List (Array Dig)) (M : MTable) (S : ℕ)
    (fs : List MaskFunctional) (t : Tr) :
    OC.queries G (maskProveOC U hbij (rootFp 9) (rootFp 12) lv M S fs t) =
      mvPQ G S ((maskProveOC U hbij (rootFp 9) (rootFp 12) lv M S fs t).run G).1 t := by
  unfold maskProveOC mvPQ
  simp only [OC.queries_bind, OC.run_bind, queries_ret, OC.run, List.append_nil]

/-- **Every column returned by `maskProveOC` on the stored mask tree satisfies `MaskColOk`.** -/
theorem maskProveOC_cols_ok (G : QB L → Dig) (tag : MTag) (M : MTable) (S : ℕ)
    (fs : List MaskFunctional) (t : Tr) :
    ∀ x ∈ ((maskProveOC U hbij (rootFp 9) (rootFp 12)
        ((tableTreeOC lo tag 12 (mTab S (cosetPt (rootFp 12)) M)).run G) M S fs t).run G).1.columns,
      MaskColOk (mTab S (cosetPt (rootFp 12)) M)
        ((tableTreeOC lo tag 12 (mTab S (cosetPt (rootFp 12)) M)).run G) x := by
  intro x hx
  unfold maskProveOC at hx
  simp only [OC.run_bind, OC.run, List.mem_map] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hjlt : j < 2 ^ 12 := by
    have hm := mIdx_lt U hbij (rootFp 9) (liftH G) M S fs t j
    refine hm ?_
    unfold ZK60.HonestOpen.mIdx ZK60.HonestOpen.mT2 ZK60.HonestOpen.mPw ZK60.HonestOpen.mRs
      ZK60.HonestOpen.mT1 ZK60.HonestOpen.mQw ZK60.HonestOpen.mTheta
    simpa only [ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep.jcSqOC_run,
      ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep.jcAbOC_run,
      ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep.jcChVecOC_run,
      ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim.jcChIdxOC_run,
      Tr.challengeFp2, Tr.absorbFp2] using hj
  refine ⟨hjlt, rfl, rfl, fun u hu => ?_⟩
  rw [tableTreeOC_run] at hu ⊢
  exact readPath_sib _ zeroDig 12 _ j (by simp) hjlt u hu

end MaskOp

/-! ## 3. Generic-depth PCS column loop and PCS verifier re-ask -/

section PcsReask

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- An opened PCS column is the honest opening of `T` at depth `depth`. -/
def PcsColOk (depth : ℕ) (T : Table) (lv : List (Array Dig)) (x : OCol) : Prop :=
  x.1 < 2 ^ depth ∧ x.2.1 = T.cols x.1 ∧ x.2.2.1 = T.salts x.1 ∧ x.2.2.2.length = depth ∧
    ∀ u < depth, (lv.getD u #[])[sibI (x.1 / 2 ^ u)]? = x.2.2.2[u]?

/-- The positions an honest PCS column loop re-asks: per column the leaf, then the `depth` path nodes. -/
def pcsColsPs (c depth off : ℕ) (lv : List (Array Dig)) (cs : List OCol) : List ℕ :=
  (cs.map fun x => leafPs c off x.1 ++ pathPs c (2 ^ depth) off x.1 lv 0 depth).flatten

/-- **The PCS column loop re-asks the stored table tree.** -/
theorem colsCheckOC_reaskOk (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) (root : Dig)
    (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) (c : ℕ)
    (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q) :
    ∀ (cs : List OCol) (ws : List ℕ), (∀ x ∈ cs, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) x) →
      ReaskOk G (pcsColsPs c depth off ((tableTreeOC lo tag depth T).run G) cs)
        (colsCheckOC lo tag root rows rhos evAt cs ws) log
  | [], ws, _ => by
      refine reaskOk_of_queries_nil G _ _ log ?_
      rw [colsCheckOC]; rfl
  | (j, col, salt, path) :: cs, [], _ => by
      refine reaskOk_of_queries_nil G _ _ log ?_
      rw [colsCheckOC]; rfl
  | (j, col, salt, path) :: cs, wj :: ws, hok => by
      obtain ⟨hj, hcol, hsalt, hpl, hpath⟩ := hok (j, col, salt, path) (by simp)
      dsimp only at hj hcol hsalt hpl hpath
      rw [colsCheckOC]
      split_ifs
      · exact reaskOk_of_queries_nil G _ _ log rfl
      · exact reaskOk_of_queries_nil G _ _ log rfl
      rw [tableTreeOC_eq] at hlog ⊢
      set lv := (gTreeOC tag (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) (2 ^ depth) depth zeroDig).run G with hlv
      have hleafQ : colLeafOC lo tag col salt = colLeafOC lo tag (T.cols j) (T.salts j) := by rw [hcol, hsalt]
      rw [pcsColsPs, List.map_cons, List.flatten_cons, List.append_assoc, hleafQ]
      refine reaskOk_bind G _ _ _ _ log (by rw [hc j hj]; simp [leafPs]) ?_ ?_
      · intro i hi _
        have hic : i < c := by simpa [leafPs] using hi
        obtain ⟨qv, hq⟩ : ∃ qv, (OC.queries G (colLeafOC lo tag (T.cols j) (T.salts j)))[i]? = some qv :=
          ⟨_, List.getElem?_eq_getElem (by rw [hc j hj]; exact hic)⟩
        have ht := gTree_leaf_getElem G tag (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) (2 ^ depth) depth zeroDig
          c hc j i hj hic
        rw [hq] at ht
        have hl := hlog _ _ ht
        simp only [leafPs, List.getElem_map, List.getElem_range]
        refine ⟨(List.getElem?_eq_some_iff.mp hl).1, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hl, hq]
      · have hcur : (lv.getD 0 #[])[j / 2 ^ 0]? = some ((colLeafOC lo tag (T.cols j) (T.salts j)).run G) := by
          rw [hlv, gTree_run, treeLevelsOC_run_head, ocMap_run, pow_zero, Nat.div_one, List.getElem?_toArray,
            List.getElem?_map, List.getElem?_range hj]
          rfl
        have hfp := gFoldPath_reaskOk G tag (fun j => colLeafOC lo tag (T.cols j) (T.salts j)) (2 ^ depth) depth zeroDig
          c hc h64 j off log hlog depth 0 _ path (by omega) hpl
          (fun u hu => by rw [Nat.zero_add]; exact hpath u hu) hcur
        rw [pow_zero, Nat.div_one] at hfp
        refine reaskOk_bind G _ _ _ _ log ?_ hfp ?_
        · simp [pathPs, foldPath_queries_length G tag h64, hpl]
        · split_ifs
          · exact reaskOk_of_queries_nil G _ _ log rfl
          · split
            · exact reaskOk_of_queries_nil G _ _ log rfl
            · rw [← tableTreeOC_eq] at hlog
              have := colsCheckOC_reaskOk G tag depth T root rows rhos evAt c hc h64 off log hlog cs ws
                (fun x hx => hok x (by simp [hx]))
              rwa [tableTreeOC_eq] at this

/-- The transcript part of `pcsVerifyOC` (before `colsCheckOC`). -/
def pvPQ (G : QB L → Dig) (prm : PcsPrm) (rows : ℕ) (claims : List ZClaim) (op : OpeningZk) (t : Tr) : List (QB L) :=
  let gs := groupZclaims claims rows prm.logCols
  let r := (rhosOC rows gs t).run G
  let t1 := (absorbVecsOC op.groupVecs r.2.2).run G
  let t2 := (jcAbOC t1 pcsProxLabel (op.proxVec.flatMap Fp2.toBytes)).run G
  OC.queries G (rhosOC rows gs t) ++
    (OC.queries G (absorbVecsOC op.groupVecs r.2.2) ++
    (OC.queries G (jcAbOC t1 pcsProxLabel (op.proxVec.flatMap Fp2.toBytes)) ++
    OC.queries G (jcChIdxOC t2 prm.nQ prm.nn)))

/-- The full query log of `pcsVerifyOC` when every guard passes. -/
def pvQ (G : QB L → Dig) (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (root : Dig) (rows : ℕ) (claims : List ZClaim) (op : OpeningZk) (t : Tr) : List (QB L) :=
  let gs := groupZclaims claims rows prm.logCols
  let r := (rhosOC rows gs t).run G
  let t1 := (absorbVecsOC op.groupVecs r.2.2).run G
  let t2 := (jcAbOC t1 pcsProxLabel (op.proxVec.flatMap Fp2.toBytes)).run G
  pvPQ G prm rows claims op t ++
    (match (jcChIdxOC t2 prm.nQ prm.nn).run G with
      | none => []
      | some (idx, _) =>
          OC.queries G (colsCheckOC lo tag root rows r.1 (fun j => ev (pt j) (op.groupVecs ++ [op.proxVec]))
            op.columns idx))

/-- **On every oracle, `pcsVerifyOC`'s query log is a prefix of `pvQ`.** -/
theorem pcsVerifyOC_queries_prefix (G : QB L → Dig) (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp)
    (ev : Fp → List (List Fp2) → List Fp2) (root : Dig) (rows cmLogCols : ℕ) (claims : List ZClaim)
    (op : OpeningZk) (t : Tr) :
    OC.queries G (pcsVerifyOC lo tag prm pt ev root rows cmLogCols claims op t) <+:
      pvQ lo G tag prm pt ev root rows claims op t := by
  unfold pcsVerifyOC pvQ pvPQ
  dsimp only
  by_cases h1 : cmLogCols = prm.logCols
  swap
  · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte]; exact List.nil_prefix
  by_cases h2 : prm.qPad < prm.nQ
  · simp only [ne_eq, h1, not_true_eq_false, h2, ↓reduceIte]; exact List.nil_prefix
  simp only [ne_eq, h1, not_true_eq_false, h2, ↓reduceIte]
  cases badPath (Nat.log2 prm.nn) op.columns with
  | some _ => exact List.nil_prefix
  | none =>
    dsimp only
    by_cases h3 : op.groupVecs.length = (groupZclaims claims rows prm.logCols).length
    swap
    · simp only [h3, not_false_eq_true, ↓reduceIte]; exact List.nil_prefix
    simp only [h3, not_true_eq_false, ↓reduceIte, OC.queries_bind, List.append_assoc]
    refine (List.prefix_append_right_inj _).mpr ?_
    cases groupCheck prm.n prm.qPad 0 ((groupZclaims claims rows prm.logCols).map (·.1))
        ((rhosOC rows (groupZclaims claims rows prm.logCols) t).run G).2.1 op.groupVecs with
    | some _ => exact List.nil_prefix
    | none =>
      dsimp only
      rw [OC.queries_bind]
      refine (List.prefix_append_right_inj _).mpr ?_
      by_cases h4 : op.proxVec.length = prm.n + prm.qPad
      swap
      · simp only [h4, not_false_eq_true, ↓reduceIte]; exact List.nil_prefix
      simp only [h4, not_true_eq_false, ↓reduceIte]
      rw [OC.queries_bind]
      refine (List.prefix_append_right_inj _).mpr ?_
      rw [OC.queries_bind]
      refine (List.prefix_append_right_inj _).mpr ?_
      generalize (jcChIdxOC _ prm.nQ prm.nn).run G = ci
      rcases ci with _ | ⟨idx, t3⟩
      · exact List.nil_prefix
      · dsimp only
        by_cases h5 : op.columns.length = idx.length
        swap
        · simp only [h5, not_false_eq_true, ↓reduceIte]; exact List.nil_prefix
        simp only [h5, not_true_eq_false, ↓reduceIte, OC.queries_bind, queries_ret, List.append_nil,
          List.prefix_refl]

/-- **`pcsVerifyOC` re-asks the transcript block and the stored table tree.** -/
theorem pcsVerifyOC_reaskOk (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) (prm : PcsPrm) (pt : ℕ → Fp)
    (ev : Fp → List (List Fp2) → List Fp2) (root : Dig) (rows cmLogCols : ℕ) (claims : List ZClaim)
    (op : OpeningZk) (t : Tr) (o : ℕ) (log : List (QB L))
    (hseg : ∀ i < (pvPQ G prm rows claims op t).length, log[o + i]? = (pvPQ G prm rows claims op t)[i]?) (c : ℕ)
    (hc : ∀ i < 2 ^ depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (hlog : ∀ x q, (OC.queries G (tableTreeOC lo tag depth T))[x]? = some q → log[off + x]? = some q)
    (hcols : ∀ x ∈ op.columns, PcsColOk depth T ((tableTreeOC lo tag depth T).run G) x) :
    ReaskOk G ((List.range (pvPQ G prm rows claims op t).length).map (o + ·) ++
        pcsColsPs c depth off ((tableTreeOC lo tag depth T).run G) op.columns)
      (pcsVerifyOC lo tag prm pt ev root rows cmLogCols claims op t) log := by
  have hpre := pcsVerifyOC_queries_prefix lo G tag prm pt ev root rows cmLogCols claims op t
  unfold pvQ at hpre
  refine reaskOk_of_prefix G _ _ _ log hpre ?_
  refine listOk_append _ _ _ _ log (by simp) (listOk_range o _ log hseg) ?_
  split
  · intro i _ hi
    exact absurd hi (Nat.not_lt_zero _)
  · exact colsCheckOC_reaskOk lo G tag depth T root rows _ _ c hc h64 off log hlog op.columns _ hcols

/-- **The PCS opener's query log equals `pvPQ`** when `T.rows.length = rows`. -/
theorem pcsProveOC_queries (G : QB L → Dig) (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (rows : ℕ)
    (hrows : T.rows.length = rows) (claims : List ZClaim) (t : Tr) :
    OC.queries G (pcsProveOC lv prm T claims t) =
      pvPQ G prm rows claims ((pcsProveOC lv prm T claims t).run G).1 t := by
  subst hrows
  unfold pcsProveOC pvPQ pGroups
  simp only [OC.queries_bind, OC.run_bind, queries_ret, OC.run, List.append_nil]

/-- **Every column returned by `pcsProveOC` on the stored table tree satisfies `PcsColOk`.** -/
theorem pcsProveOC_cols_ok (G : QB L → Dig) (tag : MTag) (depth : ℕ) (T : Table) (prm : PcsPrm)
    (hnn : prm.nn = 2 ^ depth) (claims : List ZClaim) (t : Tr) :
    ∀ x ∈ ((pcsProveOC ((tableTreeOC lo tag depth T).run G) prm T claims t).run G).1.columns,
      PcsColOk depth T ((tableTreeOC lo tag depth T).run G) x := by
  intro x hx
  unfold pcsProveOC at hx
  simp only [OC.run_bind, OC.run, List.mem_map] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hjlt : j < 2 ^ depth := by
    have hp := pIdx_lt (liftH G) prm T claims t depth hnn j
    refine hp ?_
    unfold ZK60.HonestOpen.pIdx ZK60.HonestOpen.pT2 ZK60.HonestOpen.pProx ZK60.HonestOpen.pVecs
      ZK60.HonestOpen.pAll ZK60.HonestOpen.pRhos
    simpa only [QLOpen.rhosOC_run, QLOpen.absorbVecsOC_run,
      ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep.jcAbOC_run,
      ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim.jcChIdxOC_run,
      Tr.absorbFp2] using hj
  refine ⟨hjlt, rfl, rfl, ?_, fun u hu => ?_⟩
  · rw [tableTreeOC_run]
    exact readPath_length _ zeroDig depth _ j
  · rw [tableTreeOC_run]
    have hlen : (readPath zeroDig (treeLevels (fun a b => liftH G ((merkleEnc tag).nodeQ a b)) zeroDig depth
        ((List.range (2 ^ depth)).map (LeafRuleProver.leafAtR lr (liftH G) tag T)).toArray) j).length = depth :=
      readPath_length _ zeroDig depth _ j
    exact readPath_sib _ zeroDig depth _ j (by simp) hjlt u (by omega)

end PcsReask

/-! ## 4. Accepted `openingChallengesOC` matches `rhosOC` (by total squeeze count) -/

section OpeningDraws

variable {L : ℕ}

theorem jcChVecOC_add (G : QB L → Dig) :
    ∀ (m n : ℕ) (t : Tr),
      OC.queries G (jcChVecOC (L := L) t (m + n)) =
        OC.queries G (jcChVecOC (L := L) t m) ++
          OC.queries G (jcChVecOC (L := L) ((jcChVecOC (L := L) t m).run G).2 n) ∧
      ((jcChVecOC (L := L) t (m + n)).run G).2 =
        ((jcChVecOC (L := L) ((jcChVecOC (L := L) t m).run G).2 n).run G).2
  | 0, n, t => by
      simp [jcChVecOC, OC.run, queries_ret]
  | m + 1, n, t => by
      have hsucc : m + 1 + n = (m + n) + 1 := by omega
      rw [hsucc]
      simp only [jcChVecOC, OC.queries_bind, OC.run_bind, queries_ret, OC.run, List.append_nil, List.append_assoc]
      have ih := jcChVecOC_add G m n ((jcSqOC (L := L) t).run G).2
      exact ⟨congrArg (OC.queries G (jcSqOC (L := L) t) ++ ·) ih.1, ih.2⟩

theorem groupDrawsOC_ok_queries (G : QB L → Dig) :
    ∀ (n : ℕ) (t t' : Tr), (groupDrawsOC (L := L) n t).run G = .ok t' →
      OC.queries G (groupDrawsOC (L := L) n t) = OC.queries G (jcChVecOC (L := L) t n) ∧
        t' = ((jcChVecOC (L := L) t n).run G).2
  | 0, t, t', h => by
      simp [groupDrawsOC, jcChVecOC, OC.run, queries_ret] at h ⊢
      exact h.symm
  | n + 1, t, t', h => by
      unfold groupDrawsOC at h ⊢
      rw [OC.run_bind] at h
      cases hz : (challengeFp2Of ((jcSqOC (L := L) t).run G).1).isZero with
      | true => simp [hz, OC.run] at h
      | false =>
        simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hq, ht⟩ := groupDrawsOC_ok_queries G n ((jcSqOC (L := L) t).run G).2 t' h
        refine ⟨?_, ?_⟩
        · simp only [OC.queries_bind, hz, Bool.false_eq_true, ↓reduceIte, jcChVecOC, queries_ret, List.append_nil, hq]
        · simp only [jcChVecOC, OC.run_bind, OC.run, ht]

theorem gdFoldOC_ok_queries (G : QB L → Dig) :
    ∀ (counts : List ℕ) (t t1 : Tr),
      (gdFoldOC (L := L) counts t).run G = .ok t1 →
      OC.queries G (gdFoldOC (L := L) counts t) = OC.queries G (jcChVecOC (L := L) t counts.sum) ∧
        t1 = ((jcChVecOC (L := L) t counts.sum).run G).2
  | [], t, t1, h => by
      simp only [gdFoldOC, OC.run, Except.ok.injEq] at h
      subst h
      simp [gdFoldOC, jcChVecOC, OC.run, queries_ret]
  | c :: cs, t, t1, h => by
      simp only [gdFoldOC, QLBase.ebind_run] at h
      cases hg : (groupDrawsOC (L := L) c t).run G with
      | error e => rw [hg] at h; cases h
      | ok t' =>
          rw [hg] at h
          obtain ⟨hq1, ht'⟩ := groupDrawsOC_ok_queries G c t t' hg
          obtain ⟨hq2, ht2⟩ := gdFoldOC_ok_queries G cs t' t1 h
          subst ht'
          have hadd := jcChVecOC_add G c cs.sum t
          simp only [List.sum_cons, gdFoldOC, QLBase.ebind_queries, hg, hq1, hq2]
          exact ⟨hadd.1.symm, ht2.trans hadd.2.symm⟩

theorem rhosOC_queries_eq_jcChVecOC (G : QB L → Dig) (rows : ℕ) :
    ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t : Tr),
      OC.queries G (rhosOC (L := L) rows gs t) =
        OC.queries G (jcChVecOC (L := L) t ((gs.map fun g => g.2.length).sum + rows))
  | [], t => by
      simp [rhosOC, OC.queries_bind, queries_ret]
  | g :: gs, t => by
      simp only [rhosOC, OC.queries_bind, queries_ret, List.append_nil, List.map_cons, List.sum_cons]
      rw [rhosOC_queries_eq_jcChVecOC G rows gs ((jcChVecOC (L := L) t g.2.length).run G).2]
      have hadd := jcChVecOC_add G g.2.length ((gs.map fun g => g.2.length).sum + rows) t
      rw [Nat.add_assoc]
      exact hadd.1.symm

/-- **An accepted `openingChallengesOC` asks the exact same queries as `rhosOC`** whenever the total draw count matches. -/
theorem openingChallengesOC_ok_queries (G : QB L → Dig) (counts : List ℕ) (rows prox : ℕ)
    (gs : List (List Fp2 × List (List Fp2 × Fp2))) (t : Tr)
    (hsum : counts.sum = (gs.map fun g => g.2.length).sum)
    (hok : (openingChallengesOC (L := L) counts rows prox t).run G = .ok ()) :
    OC.queries G (openingChallengesOC (L := L) counts rows prox t) =
      OC.queries G (rhosOC (L := L) rows gs t) := by
  unfold openingChallengesOC at hok ⊢
  rw [QLBase.ebind_run] at hok
  cases hg : (gdFoldOC (L := L) counts t).run G with
  | error e => rw [hg] at hok; cases hok
  | ok t1 =>
      obtain ⟨hq1, ht1⟩ := gdFoldOC_ok_queries G counts t t1 hg
      rw [QLBase.ebind_queries, hg]
      dsimp only
      rw [OC.queries_bind, queries_ret, List.append_nil, hq1, ht1, rhosOC_queries_eq_jcChVecOC, ← hsum]
      exact (jcChVecOC_add G counts.sum rows t).1.symm

/-- `pushAt` increases the sum of member lengths by `1` at any valid index. -/
theorem pushAt_sum_len :
    ∀ (l : List (List Fp2 × List (List Fp2 × Fp2))) (i : ℕ) (m : List Fp2 × Fp2),
      i < l.length →
      ((pushAt l i m).map fun g => g.2.length).sum = (l.map fun g => g.2.length).sum + 1
  | [], _, _, hi => by cases hi
  | x :: xs, 0, m, _ => by
      simp [pushAt]; omega
  | x :: xs, i + 1, m, hi => by
      have ih := pushAt_sum_len xs i m (by simpa using hi)
      simp only [pushAt, List.map_cons, List.sum_cons, ih]
      omega

theorem keyIdx_lt : ∀ (ks : List ZKey) (k : ZKey) (gi : ℕ), keyIdx ks k = some gi → gi < ks.length := by
  intro ks k gi h
  unfold keyIdx at h
  exact (List.findIdx?_eq_some_iff_getElem.mp h).1

theorem groupZclaims_foldl_sum (rows logCols : ℕ) :
    ∀ (cs : List ZClaim) (st : List ZKey × List (List Fp2 × List (List Fp2 × Fp2))),
      st.1.length = st.2.length →
      ((cs.foldl (groupStep rows logCols) st).2.map fun g => g.2.length).sum =
        (st.2.map fun g => g.2.length).sum + cs.length
  | [], st, _ => by simp
  | c :: cs, st, hlen => by
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (groupStep rows logCols st c).1.length = (groupStep rows logCols st c).2.length ∧
          ((groupStep rows logCols st c).2.map fun g => g.2.length).sum = (st.2.map fun g => g.2.length).sum + 1 := by
        unfold groupStep
        dsimp only
        cases hk : keyIdx st.1 (claimWeights c rows logCols).2 with
        | none =>
            simp [List.length_append, List.map_append, List.sum_append, hlen]
        | some gi =>
            have hlt : gi < st.2.length := hlen ▸ keyIdx_lt st.1 _ gi hk
            have hpl : (pushAt st.2 gi ((claimWeights c rows logCols).1, c.value)).length = st.2.length := by
              clear hk hlen
              generalize st.2 = l at hlt ⊢
              induction l generalizing gi with
              | nil => cases hlt
              | cons x xs ih =>
                  cases gi with
                  | zero => rfl
                  | succ j => simp [pushAt, ih j (by simpa using hlt)]
            exact ⟨by simp [hlen, hpl], pushAt_sum_len st.2 gi _ hlt⟩
      rw [groupZclaims_foldl_sum rows logCols cs _ hstep.1, hstep.2]
      omega

/-- The sum of group member counts in `groupZclaims` equals the number of claims. -/
theorem groupZclaims_sum_eq_length (cs : List ZClaim) (rows logCols : ℕ) :
    ((groupZclaims cs rows logCols).map fun g => g.2.length).sum = cs.length := by
  unfold groupZclaims
  simpa using groupZclaims_foldl_sum rows logCols cs ([], []) rfl

theorem bumpKey_sum (key : List Fp2 × ℕ × ℕ) :
    ∀ (gs : List ((List Fp2 × ℕ × ℕ) × ℕ)), ((bumpKey key gs).map Prod.snd).sum = (gs.map Prod.snd).sum + 1
  | [] => rfl
  | (k, c) :: rest => by
      unfold bumpKey
      split_ifs
      · simp; omega
      · simp [bumpKey_sum key rest]; omega

theorem openingGroupsAt_foldl_sum (logN : ℕ) :
    ∀ (cs : List Block.ZClaim) (gs og : List ((List Fp2 × ℕ × ℕ) × ℕ)),
      cs.foldlM (m := Except String) (fun gs c =>
        let key := partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) logN
        if c.parts.any (fun p => partKeyAt p logN ≠ key) then
          throw "private block: claim parts with different column weights"
        else pure (bumpKey key gs)) gs = Except.ok og →
      (og.map Prod.snd).sum = (gs.map Prod.snd).sum + cs.length
  | [], gs, og, h => by
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; simp
  | c :: cs, gs, og, h => by
      simp only [List.foldlM_cons] at h
      split_ifs at h with hbad
      · cases h
      · simp only [Bind.bind, Except.bind, pure, Except.pure] at h
        have ih := openingGroupsAt_foldl_sum logN cs _ og h
        rw [ih, bumpKey_sum]
        simp; omega

/-- For any accepted `openingGroupsAt cl logN = .ok og`, the sum of group sizes equals `cl.length`. -/
theorem openingGroupsAt_sum_eq_length (cl : List Block.ZClaim) (logN : ℕ)
    (og : List ((List Fp2 × ℕ × ℕ) × ℕ)) (h : openingGroupsAt cl logN = .ok og) :
    (og.map Prod.snd).sum = cl.length := by
  simpa using openingGroupsAt_foldl_sum logN cl [] og h

end OpeningDraws

/-! ## 5. Non-vacuity: sibling read + empty column loop + mismatched-index failure control -/

section NonVac

def fxNode (a _b : Dig) : Dig := a

def fxArr : Array Dig := #[zeroDig, List.Vector.replicate 32 1]

theorem fx_readPath_sib :
    ((treeLevels fxNode zeroDig 1 fxArr).getD 0 #[])[sibI (0 / 2 ^ 0)]? =
      (readPath zeroDig (treeLevels fxNode zeroDig 1 fxArr) 0)[0]? :=
  readPath_sib fxNode zeroDig 1 fxArr 0 rfl (by decide) 0 (by rw [readPath_length]; decide)

theorem fx_readPath_len : (readPath zeroDig (treeLevels fxNode zeroDig 1 fxArr) 0).length = 1 :=
  readPath_length fxNode zeroDig 1 fxArr 0

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises j := j = 0
  honestAccepts j :=
    ((treeLevels fxNode zeroDig 1 fxArr).getD 0 #[])[sibI (j / 2 ^ 0)]? =
      (readPath zeroDig (treeLevels fxNode zeroDig 1 fxArr) j)[0]? ∧
    (readPath zeroDig (treeLevels fxNode zeroDig 1 fxArr) j).length = 1 ∧
    ∀ (G : QB 64 → Dig) (tag : MTag) (root : Dig) (rows : ℕ) (rhos : List (List Fp2))
      (evAt : ℕ → List Fp2) (col : List Fp) (salt : Dig) (path : List Dig),
      (colsCheckOC (lrV2OC (L := 64)) tag root rows rhos evAt [(j, col, salt, path)] [j + 1]).run G =
        some (.colIndex j (j + 1))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, fx_readPath_sib, fx_readPath_len, fun G tag root rows rhos evAt col salt path => ?_⟩
  simp [colsCheckOC, OC.run]

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1EpReask
