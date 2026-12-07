/-
Route (b1), D110: the verifier re-run's column loops, tagged as re-queries of the commitments.

The later rung's column loop (`QLAuth.laterColsOC`, one `authOC` per opened column) and the BASE loop
(`QLAuth.baseColsOC`, the data and the mask column of each position) authenticate columns the prover opened from trees
it committed earlier. Their twins re-ask every authentication query at the commitment's position (`B1TOCAuth`):

* `authGA`, `authGB`, `authG` (the authentication's two guards, decided on the opened column alone), **`authPsG`**
  (the positions when the guards pass, none otherwise: the list's length is always the authentication's query count,
  `authOC_queries_length`), `foldPath_queries_length`;
* **`authOC_reaskOkG`** (honest at the guarded list), `OpenOk` (the column is the honest opening of the committed tree:
  `opening_colOk` from `B1TOCAuth.opening_spec`);
* `colsPs`, **`laterColsOC_reaskOk`**: the column loop's twin `reaskL (colsPs …) (laterColsOC …)` is honest;
* `baseColsPs`, **`baseColsOC_reaskOk`**: the BASE loop's twin, data tree and mask tree at their own offsets.

So the loops add no fresh point at the honest run. Fixture: a passing column (positions `2`, `5`, `6`); failure
control: a column whose path is one level short fails the guard and gets no position.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCAuth

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols

open ZK60 ZK60.Exec
open ZK60.B6b.TowerExec (Role Shp Col Opened Trans BaseCol)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLCommit (treeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC laterColsOC baseColsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcFoldPathOC jcHOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (ReaskOk reaskOk_bind reaskOk_nil reaskOk_of_queries_nil)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCommit (leafF nodeQ_fit)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (sibI authPs leafPs pathPs jcHOC_queries authOC_reaskOk
  reaskOk_bind_ret opening_spec)
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

variable {L : ℕ}

/-! ## 1. The guarded authentication -/

section Guard

/-- The authentication's first guard. -/
def authGA (s : Shp) (pos : ℕ) (c : Col) : Bool :=
  decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
    && c.words.all (fun w => decide (w.v.toNat < P64.toNat))

/-- The authentication's second guard. -/
def authGB (s : Shp) (c : Col) : Bool := decide (c.path.length = s.codeLog) && decide (c.words.length = s.lanes)

/-- Both guards. -/
def authG (s : Shp) (pos : ℕ) (c : Col) : Bool := authGA s pos c && authGB s c

/-- **The guarded positions**: the authentication's positions when its guards pass, none otherwise. -/
def authPsG (c : ℕ) (s : Shp) (off pos : ℕ) (col : Col) (lv : List (Array Dig)) : List ℕ :=
  if authG s pos col = true then authPs c s.domain s.codeLog off pos lv else []

variable {lr : LeafRule} (lo : LeafOC lr L)

theorem authOC_eq (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    authOC lo tags s root pos c = if authGA s pos c = true then if authGB s c = true then
      (colLeafOC lo (tags s.role) c.words c.salt).bind fun lf =>
        (jcFoldPathOC (tags s.role) lf pos c.path).bind fun r => .ret (decide (r = root))
      else .ret false else .ret false := rfl

/-- The path fold asks one node query per path entry. -/
theorem foldPath_queries_length (G : QB L → Dig) (tag : MTag) (h64 : 64 ≤ L) :
    ∀ (cur : Dig) (idx : ℕ) (path : List Dig), (OC.queries G (jcFoldPathOC tag cur idx path)).length = path.length
  | _, _, [] => rfl
  | cur, idx, sib :: rest => by
    have hfit : (if idx &&& 1 = 0 then (⟨tag.node, cur.toList ++ sib.toList⟩ : HIn)
        else ⟨tag.node, sib.toList ++ cur.toList⟩).msg.length ≤ L := by
      split <;> exact nodeQ_fit tag h64 _ _
    show (OC.queries G ((jcHOC _).bind fun d => jcFoldPathOC tag d (idx >>> 1) rest)).length = _
    rw [OC.queries_bind, jcHOC_queries G _ hfit, List.length_append, foldPath_queries_length G tag h64 _ _ rest]
    simp [Nat.add_comm]

theorem authPs_length (c dom codeLog off pos : ℕ) (lv : List (Array Dig)) :
    (authPs c dom codeLog off pos lv).length = c + codeLog := by
  simp [authPs, leafPs, pathPs]

/-- **The guarded list is exactly as long as the authentication's log.** -/
theorem authOC_queries_length (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (pos off : ℕ)
    (col : Col) (lv : List (Array Dig)) (c : ℕ)
    (hcl : (OC.queries G (colLeafOC lo (tags s.role) col.words col.salt)).length = c) (h64 : 64 ≤ L) :
    (authPsG c s off pos col lv).length = (OC.queries G (authOC lo tags s root pos col)).length := by
  rw [authOC_eq]
  unfold authPsG authG
  by_cases hA : authGA s pos col = true
  · by_cases hB : authGB s col = true
    · have hpl : col.path.length = s.codeLog := by
        unfold authGB at hB
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
        exact hB.1
      rw [if_pos (by rw [hA, hB]; rfl), if_pos hA, if_pos hB, authPs_length, OC.queries_bind, List.length_append,
        hcl, OC.queries_bind, queries_ret, List.append_nil, foldPath_queries_length G _ h64, hpl]
    · rw [if_neg (by rw [hA, Bool.true_and]; exact hB), if_pos hA, if_neg hB]
      rfl
  · rw [if_neg (by intro h; exact hA (Bool.and_eq_true_iff.mp h).1), if_neg hA]
    rfl

/-- The column is the honest opening at `pos` of the tree committed over `enc` with `salts` (stored levels `lv`). -/
def OpenOk (enc : List (Array Fp)) (salts : ℕ → Dig) (s : Shp) (lv : List (Array Dig)) (pos : ℕ) (col : Col) : Prop :=
  pos < s.domain ∧ col.words = enc.map (fun row => vget row pos) ∧ col.salt = salts pos ∧
    ∀ u < col.path.length, (lv.getD u #[])[sibI (pos / 2 ^ u)]? = col.path[u]?

/-- **The honest opening is `OpenOk`.** -/
theorem opening_colOk (od : OracleData) (pos : ℕ) (col : Col)
    (h : ZK60.Lib.SegmentRun.JHonest.ProverCommit.opening od pos = some col) :
    OpenOk od.rows od.salts od.shape od.tree pos col :=
  opening_spec od pos col h

/-- **The guarded twin of an authentication is honest** at an honest opening. -/
theorem authOC_reaskOkG (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (enc : List (Array Fp))
    (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < s.domain, (OC.queries G (leafF lo (tags s.role) enc salts i)).length = c) (h64 : 64 ≤ L)
    (pos off : ℕ) (col : Col) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags s.role) s enc salts))[x]? = some q → log[off + x]? = some q)
    (hcol : OpenOk enc salts s ((treeOC lo (tags s.role) s enc salts).run G) pos col) :
    ReaskOk G (authPsG c s off pos col ((treeOC lo (tags s.role) s enc salts).run G))
      (authOC lo tags s root pos col) log := by
  unfold authPsG
  split_ifs
  · exact authOC_reaskOk lo G tags s root enc salts c hc h64 pos off col log hlog hcol.1 hcol.2.1 hcol.2.2.1
      hcol.2.2.2
  · exact reaskOk_nil G _ log

/-- The leaf count at an honest column is the tree's leaf count. -/
theorem colLeaf_length (G : QB L → Dig) (tag : MTag) (s : Shp) (enc : List (Array Fp)) (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < s.domain, (OC.queries G (leafF lo tag enc salts i)).length = c) (lv : List (Array Dig)) (pos : ℕ)
    (col : Col) (hcol : OpenOk enc salts s lv pos col) :
    (OC.queries G (colLeafOC lo tag col.words col.salt)).length = c := by
  rw [hcol.2.1, hcol.2.2.1]
  exact hc pos hcol.1

end Guard

/-! ## 2. The later rung's column loop -/

section Later

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- The positions of the column loop: each column's guarded authentication, in order. -/
def colsPs (c : ℕ) (s : Shp) (off : ℕ) (lv : List (Array Dig)) (xs : List (ℕ × Opened)) : List ℕ :=
  xs.flatMap fun x => authPsG c s off x.1 x.2.col lv

/-- **The column loop's twin is honest** when every column is the honest opening of the committed tree. -/
theorem laterColsOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (enc : List (Array Fp)) (salts : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < T.src.domain, (OC.queries G (leafF lo (tags T.src.role) enc salts i)).length = c) (h64 : 64 ≤ L)
    (off : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags T.src.role) T.src enc salts))[x]? = some q →
      log[off + x]? = some q) :
    ∀ xs : List (ℕ × Opened),
      (∀ x ∈ xs, OpenOk enc salts T.src ((treeOC lo (tags T.src.role) T.src enc salts).run G) x.1 x.2.col) →
      ReaskOk G (colsPs c T.src off ((treeOC lo (tags T.src.role) T.src enc salts).run G) xs)
        (laterColsOC lo tags T root point xs) log
  | [], _ => reaskOk_of_queries_nil G _ _ log rfl
  | x :: xs, h => by
    have hx := h x (by simp)
    rw [laterColsOC, colsPs, List.flatMap_cons]
    refine reaskOk_bind G _ _ _ _ log
      (authOC_queries_length lo G tags T.src root x.1 off x.2.col _ c
        (colLeaf_length lo G _ T.src enc salts c hc _ x.1 x.2.col hx) h64)
      (authOC_reaskOkG lo G tags T.src root enc salts c hc h64 x.1 off x.2.col log hlog hx) ?_
    split
    · exact reaskOk_of_queries_nil G _ _ log rfl
    · exact reaskOk_bind_ret G _ _ _ log
        (laterColsOC_reaskOk G tags T root point enc salts c hc h64 off log hlog xs fun y hy => h y (by simp [hy]))

end Later

/-! ## 3. The BASE loop -/

section Base

variable {lr : LeafRule} (lo : LeafOC lr L)

/-- The positions of the BASE loop: per position, the data column's then the mask column's authentication. -/
def baseColsPs (c : ℕ) (s : Shp) (offD offM : ℕ) (lvD lvM : List (Array Dig)) (xs : List (ℕ × BaseCol)) : List ℕ :=
  xs.flatMap fun x => authPsG c s offD x.1 x.2.data lvD ++ authPsG c (s.withRole .baseMask) offM x.1 x.2.mask lvM

/-- **The BASE loop's twin is honest** when every data and mask column is the honest opening of its tree. -/
theorem baseColsOC_reaskOk (G : QB L → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) (enc encM : List (Array Fp)) (salts saltsM : ℕ → Dig) (c : ℕ)
    (hc : ∀ i < s.domain, (OC.queries G (leafF lo (tags s.role) enc salts i)).length = c)
    (hcM : ∀ i < (s.withRole .baseMask).domain,
      (OC.queries G (leafF lo (tags (s.withRole .baseMask).role) encM saltsM i)).length = c) (h64 : 64 ≤ L)
    (offD offM : ℕ) (log : List (QB L))
    (hlog : ∀ x q, (OC.queries G (treeOC lo (tags s.role) s enc salts))[x]? = some q → log[offD + x]? = some q)
    (hlogM : ∀ x q, (OC.queries G (treeOC lo (tags (s.withRole .baseMask).role) (s.withRole .baseMask) encM saltsM))[x]?
      = some q → log[offM + x]? = some q) :
    ∀ xs : List (ℕ × BaseCol),
      (∀ x ∈ xs, OpenOk enc salts s ((treeOC lo (tags s.role) s enc salts).run G) x.1 x.2.data ∧
        OpenOk encM saltsM (s.withRole .baseMask)
          ((treeOC lo (tags (s.withRole .baseMask).role) (s.withRole .baseMask) encM saltsM).run G) x.1 x.2.mask) →
      ReaskOk G (baseColsPs c s offD offM ((treeOC lo (tags s.role) s enc salts).run G)
          ((treeOC lo (tags (s.withRole .baseMask).role) (s.withRole .baseMask) encM saltsM).run G) xs)
        (baseColsOC lo tags s root lam maskRoot msg pads xs) log
  | [], _ => reaskOk_of_queries_nil G _ _ log rfl
  | x :: xs, h => by
    obtain ⟨hxD, hxM⟩ := h x (by simp)
    rw [baseColsOC, baseColsPs, List.flatMap_cons, List.append_assoc]
    refine reaskOk_bind G _ _ _ _ log
      (authOC_queries_length lo G tags s root x.1 offD x.2.data _ c
        (colLeaf_length lo G _ s enc salts c hc _ x.1 x.2.data hxD) h64)
      (authOC_reaskOkG lo G tags s root enc salts c hc h64 x.1 offD x.2.data log hlog hxD) ?_
    refine reaskOk_bind G _ _ _ _ log
      (authOC_queries_length lo G tags (s.withRole .baseMask) maskRoot x.1 offM x.2.mask _ c
        (colLeaf_length lo G _ (s.withRole .baseMask) encM saltsM c hcM _ x.1 x.2.mask hxM) h64)
      (authOC_reaskOkG lo G tags (s.withRole .baseMask) maskRoot encM saltsM c hcM h64 x.1 offM x.2.mask log hlogM
        hxM) ?_
    split
    · exact reaskOk_of_queries_nil G _ _ log rfl
    · exact reaskOk_bind_ret G _ _ _ log
        (baseColsOC_reaskOk G tags s root lam maskRoot msg pads enc encM salts saltsM c hc hcM h64 offD offM log hlog
          hlogM xs fun y hy => h y (by simp [hy]))

end Base

/-! ## 4. Fixture and failure fixture -/

section NonVac

/-- The fixture's shape: role `a`, no rows (no lane), four leaves. -/
def ncColShp : Shp := ⟨.a, 0, 0, 0, 0, 2⟩

/-- A column with no word and a path of `k` entries. -/
def ncCol (k : ℕ) : Col := ⟨[], zeroDig, List.replicate k zeroDig⟩

/-- **Fixture**: a passing column at position `2` gets the positions `2`, `5`, `6`. -/
theorem ncPass (lv : List (Array Dig)) (hlv : lv = [Array.replicate 4 zeroDig, Array.replicate 2 zeroDig]) :
    authPsG 1 ncColShp 0 2 (ncCol 2) lv = [2, 5, 6] := by
  subst hlv
  decide

/-- **Failure control**: a column whose path is one level short fails the guard and gets no position. -/
theorem ncShort (lv : List (Array Dig)) : authPsG 1 ncColShp 0 2 (ncCol 1) lv = [] := by
  unfold authPsG
  rw [if_neg (by decide)]

/-- **Non-vacuity**: the guarded positions of a passing column are its leaf, parent and root positions; the failure
control: a column with a short path gets none. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (Array Dig)
  premises lv := lv = [Array.replicate 4 zeroDig, Array.replicate 2 zeroDig]
  honestAccepts lv := authPsG 1 ncColShp 0 2 (ncCol 2) lv = [2, 5, 6] ∧ authPsG 1 ncColShp 0 2 (ncCol 1) lv = []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, ncPass _ rfl, ncShort _⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols
