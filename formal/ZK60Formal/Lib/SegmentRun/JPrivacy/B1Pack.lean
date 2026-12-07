/-
Route (b1), D110: the block first rung's frontier pack on honest openings writes the honest compact wire `hcW`.

The encoder (`QLFirstW.firstEncodeOC`) packs the opened A and H columns by the retained frontier (`QLFront.packOCR`: the
pure candidate `packCandidate`, then the expansion). When the pack succeeds, its output is the candidate. The candidate
of the honest openings of a committed tree (`B1TOCCols.OpenOk`: the column's words, salt and stored siblings) is
`B1Front.hcW` over the tree's stored levels. This is the leaf-free form of the honest pack totality: no leaf or parent
equation of the tree is used, only the opened columns' contents.

* generic, over a payload map `pay` and a node map `tv`: `b1PayTbl`, `b1PathZip`, `b1SibTbl` (the candidate's two
  tables), `b1FrontFold` (its frontier loop), `b1RdRecord` (a native record reads back), **`b1PackCand`**;
* at the stored levels: `b1Tv`, `b1Path_of_openOk`, **`packCandidate_hcW`**;
* the encoder's success: `packCandidate_of_packR`, `limit_of_packCandidate`, **`firstEncodeR_some`** (the guards
  hold, both candidates succeed, and the bytes are the first-rung framing of the two compact outputs).

Fixture: a one-position candidate over a depth-0 tree is the position header then the payload; failure control: a
record whose position is outside the domain makes the candidate refuse.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1FrontDec
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TOCCols

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1Pack

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.B6b.TowerExec (Shp Col Role FirstGeo FoldP FirstRungP OldCol canon)
open ZK60.Lib.SegmentRun.JHonest.BlockFirstWire (magic)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packR expandR firstEncodeR)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (sibI)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (OpenOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Front (payB hcW frB sibB)
open private vget from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private Records Nodes sortedUnique sibling missingSiblings nativeTake nativeDig rdPosition node rdRecord
  packCandidate nativeTake_enc nativeDig_enc rdPosition_enc jOutColumnsLimit_depth flatMap_toBytes_len
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private selectedAt mem_selectedAt_iff sibling_involutive mem_missingSiblings_iff rec_get?_insertIfNew
  node_get?_insertIfNew rec_get?_empty node_get?_empty list_mapM_ok jOutColumnsLimit_val
  from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open private geometry plainRecord foldBytes wellSized from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

/-! ## 1. The candidate's tables, over a payload map and a node map -/

section Gen

/-- The payload table: every position read holds its payload. -/
theorem b1PayTbl (pay : ℕ → List UInt8) (pth : ℕ → List Dig) (ps : List ℕ) (init : Records)
    (hinit : ∀ i p, init.get? i = some p → p = pay i) :
    let tbl := (ps.map (fun i => (i, pay i, pth i))).foldl
      (fun table (i, data, _) => table.insertIfNew i data) init
    (∀ i p, tbl.get? i = some p → p = pay i) ∧
    (∀ i, (∃ v, init.get? i = some v) ∨ i ∈ ps → tbl.get? i = some (pay i)) := by
  induction ps generalizing init with
  | nil =>
    refine ⟨hinit, fun i hi => ?_⟩
    simp only [List.map_nil, List.foldl_nil]
    rcases hi with ⟨v, hv⟩ | hmem
    · rw [hv, hinit i v hv]
    · simp at hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hinit' : ∀ i p, (init.insertIfNew x (pay x)).get? i = some p → p = pay i := by
      intro i p hg
      rw [rec_get?_insertIfNew] at hg
      split at hg
      · rename_i hc
        rcases hc with ⟨rfl, _⟩
        exact (Option.some.inj hg).symm
      · exact hinit i p hg
    obtain ⟨h1, h2⟩ := ih (init.insertIfNew x (pay x)) hinit'
    refine ⟨h1, fun i hi => h2 i ?_⟩
    rcases hi with ⟨v, hv⟩ | hmem
    · left
      rw [rec_get?_insertIfNew]
      split
      · exact ⟨pay x, rfl⟩
      · exact ⟨v, hv⟩
    · rcases List.mem_cons.mp hmem with rfl | htail
      · left
        rw [rec_get?_insertIfNew]
        cases init.get? i with
        | none => exact ⟨pay i, by simp⟩
        | some p => exact ⟨p, by simp⟩
      · exact Or.inr htail

/-- One record's path enters the sibling table. -/
theorem b1PathZip (tv : ℕ → ℕ → Dig) (i : ℕ) :
    ∀ (ls : List (Dig × ℕ)) (init : Nodes),
      (∀ p ∈ ls, p.1 = tv p.2 (sibling (i / 2 ^ p.2))) →
      (∀ l q d, init.get? (l, q) = some d → d = tv l q) →
      let out := ls.foldl (fun t (d, level) => t.insertIfNew (level, sibling (i / 2 ^ level)) d) init
      (∀ l q d, out.get? (l, q) = some d → d = tv l q) ∧
      (∀ l q, (∃ v, init.get? (l, q) = some v) → out.get? (l, q) = some (tv l q)) ∧
      (∀ p ∈ ls, out.get? (p.2, sibling (i / 2 ^ p.2)) = some (tv p.2 (sibling (i / 2 ^ p.2)))) := by
  intro ls
  induction ls with
  | nil =>
    intro init _ hinit
    refine ⟨hinit, fun l q ⟨v, hv⟩ => by simp only [List.foldl_nil]; rw [hv, hinit l q v hv],
      fun _ hp => by simp at hp⟩
  | cons p ps ih =>
    intro init hls hinit
    have hp := hls p (by simp)
    have hps : ∀ q ∈ ps, q.1 = tv q.2 (sibling (i / 2 ^ q.2)) := fun q hq => hls q (by simp [hq])
    set k0 : ℕ × ℕ := (p.2, sibling (i / 2 ^ p.2))
    have hinit' : ∀ l q d, (init.insertIfNew k0 p.1).get? (l, q) = some d → d = tv l q := by
      intro l q d hg
      rw [node_get?_insertIfNew] at hg
      split at hg
      · rename_i hc
        rcases Prod.mk.inj hc.1 with ⟨rfl, rfl⟩
        rw [← Option.some.inj hg, hp]
      · exact hinit l q d hg
    have hmono : ∀ l q, (∃ v, init.get? (l, q) = some v) →
        ∃ v, (init.insertIfNew k0 p.1).get? (l, q) = some v := by
      intro l q ⟨v, hv⟩
      rw [node_get?_insertIfNew]
      split
      · exact ⟨p.1, rfl⟩
      · exact ⟨v, hv⟩
    have hself : ∃ v, (init.insertIfNew k0 p.1).get? k0 = some v := by
      rw [node_get?_insertIfNew]
      cases init.get? k0 with
      | none => exact ⟨p.1, by simp⟩
      | some d => exact ⟨d, by simp⟩
    obtain ⟨h1, h2, h3⟩ := ih (init.insertIfNew k0 p.1) hps hinit'
    simp only [List.foldl_cons]
    refine ⟨h1, fun l q hs => h2 l q (hmono l q hs), fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htail
    · exact h2 q.2 (sibling (i / 2 ^ q.2)) hself
    · exact h3 q htail

/-- The sibling table: every sibling on a read path holds its node. -/
theorem b1SibTbl (pay : ℕ → List UInt8) (pth : ℕ → List Dig) (tv : ℕ → ℕ → Dig) (depth : ℕ) (ps : List ℕ)
    (hpth : ∀ i ∈ ps, pth i = (List.range depth).map (fun l => tv l (sibling (i / 2 ^ l)))) (init : Nodes)
    (hinit : ∀ l q d, init.get? (l, q) = some d → d = tv l q) :
    let sibs := (ps.map (fun i => (i, pay i, pth i))).foldl
      (fun tree (i, _, path) =>
        path.zipIdx.foldl (fun t (d, level) => t.insertIfNew (level, sibling (i / 2 ^ level)) d) tree) init
    (∀ l q d, sibs.get? (l, q) = some d → d = tv l q) ∧
    (∀ l q, (∃ v, init.get? (l, q) = some v) → sibs.get? (l, q) = some (tv l q)) ∧
    (∀ i ∈ ps, ∀ l < depth, sibs.get? (l, sibling (i / 2 ^ l)) = some (tv l (sibling (i / 2 ^ l)))) := by
  induction ps generalizing init with
  | nil =>
    refine ⟨hinit, fun l q ⟨v, hv⟩ => by simp only [List.map_nil, List.foldl_nil]; rw [hv, hinit l q v hv],
      fun _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hx := hpth x (by simp)
    have hxs : ∀ i ∈ xs, pth i = (List.range depth).map (fun l => tv l (sibling (i / 2 ^ l))) :=
      fun i hi => hpth i (by simp [hi])
    have hzip : ∀ p ∈ (pth x).zipIdx, p.1 = tv p.2 (sibling (x / 2 ^ p.2)) := by
      intro p hp
      rw [hx, List.mem_iff_getElem] at hp
      obtain ⟨idx, hidx, rfl⟩ := hp
      simp only [List.length_zipIdx, List.length_map, List.length_range] at hidx
      simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, zero_add]
    obtain ⟨ha1, ha2, ha3⟩ := b1PathZip tv x (pth x).zipIdx init hzip hinit
    set init' := (pth x).zipIdx.foldl (fun t (d, level) => t.insertIfNew (level, sibling (x / 2 ^ level)) d) init
    obtain ⟨hb1, hb2, hb3⟩ := ih hxs init' ha1
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨hb1, fun l q hs => hb2 l q ⟨tv l q, ha2 l q hs⟩, fun i hi l hl => ?_⟩
    rcases List.mem_cons.mp hi with rfl | htail
    · have hmemZip : (tv l (sibling (i / 2 ^ l)), l) ∈ (pth i).zipIdx := by
        rw [hx, List.mem_iff_getElem]
        refine ⟨l, by simp [hl], ?_⟩
        simp
      exact hb2 l (sibling (i / 2 ^ l)) ⟨tv l (sibling (i / 2 ^ l)), ha3 _ hmemZip⟩
    · exact hb3 i htail l hl

/-- The candidate's frontier loop emits, per level, the nodes of the missing siblings. -/
theorem b1FrontFold (tv : ℕ → ℕ → Dig) (depth : ℕ) (positions : List ℕ) (sibs : Nodes)
    (hsibs : ∀ i ∈ positions, ∀ l < depth,
      sibs.get? (l, sibling (i / 2 ^ l)) = some (tv l (sibling (i / 2 ^ l)))) :
    ∀ (k : ℕ) (_hk : k ≤ depth),
      (List.range k).foldlM (fun (a : List ℕ × List (List Dig)) level => do
        let frontier ← (missingSiblings a.1).mapM (node sibs level)
        pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2))
        (selectedAt positions 0, []) =
      .ok (selectedAt positions k,
        ((List.range k).map (fun l => (missingSiblings (selectedAt positions l)).map (tv l))).reverse) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hk
    rw [List.range_succ, List.foldlM_append, ih (by omega)]
    simp only [Bind.bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
    have hmap : (missingSiblings (selectedAt positions m)).mapM (node sibs m) =
        .ok ((missingSiblings (selectedAt positions m)).map (tv m)) := by
      apply list_mapM_ok
      intro s hs
      have hq : sibling s ∈ selectedAt positions m := ((mem_missingSiblings_iff _ _).mp hs).1
      obtain ⟨i, hi, heq⟩ := (mem_selectedAt_iff positions m (sibling s)).mp hq
      have hsEq : s = sibling (i / 2 ^ m) := by rw [heq, sibling_involutive]
      rw [hsEq]
      unfold node
      rw [hsibs i hi m (by omega)]
    rw [hmap]
    simp only [pure, Except.pure, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    rfl

/-- **A native record reads back** as its position, payload and path. -/
theorem b1RdRecord (D : Columns) (pos : ℕ) (c : Col) (hp : pos < 2 ^ D.depth) (hd : 2 ^ D.depth ≤ 2 ^ 64)
    (hw : c.words.length = D.rows) (hpl : c.path.length = D.depth) (rest : List UInt8) :
    rdRecord D (plainRecord pos c ++ rest) =
      .ok ((pos, c.words.flatMap Fp.toBytes ++ c.salt.toList, c.path), rest) := by
  have hpayLen : (c.words.flatMap Fp.toBytes ++ c.salt.toList).length = 8 * D.rows + 32 := by
    rw [List.length_append, flatMap_toBytes_len, hw, List.Vector.toList_length]
  have hpathRd : rdMany nativeDig D.depth (c.path.flatMap (fun d => d.toList) ++ rest) = .ok (c.path, rest) := by
    have h := rdMany_enc (r := nativeDig) (enc := fun d : Dig => d.toList) (P := fun _ => True)
      (fun d r _ => nativeDig_enc d r) c.path rest (fun _ _ => trivial)
    rw [hpl] at h
    exact h
  have heq : plainRecord pos c ++ rest = le64 (UInt64.ofNat pos) ++
      ((c.words.flatMap Fp.toBytes ++ c.salt.toList) ++ (c.path.flatMap (fun d => d.toList) ++ rest)) := by
    unfold plainRecord
    simp only [List.append_assoc]
  rw [heq]
  unfold rdRecord
  rw [Rd.bnd_of_ok (rdPosition_enc D pos hp hd _), Rd.bnd_of_ok (nativeTake_enc _ _ (8 * D.rows + 32) hpayLen),
    Rd.bnd_of_ok hpathRd]
  rfl

theorem b1PlainRecord_len (D : Columns) (pos : ℕ) (c : Col) (hw : c.words.length = D.rows)
    (hpl : c.path.length = D.depth) :
    (plainRecord pos c).length = 8 + (8 * D.rows + 32) + 32 * D.depth := by
  have hp : (c.path.flatMap (fun d => d.toList)).length = 32 * c.path.length := by
    induction c.path with
    | nil => rfl
    | cons d ds ih =>
      have hd : (List.Vector.toList d).length = 32 := d.2
      rw [List.flatMap_cons, List.length_append, ih, hd, List.length_cons]
      ring
  have hs : (List.Vector.toList c.salt).length = 32 := c.salt.2
  unfold plainRecord
  rw [List.length_append, List.length_append, List.length_append, le64_length, flatMap_toBytes_len, hw, hs, hp, hpl]
  ring

/-- **The candidate of honest records** (the leaf-free pack totality): when every record is its position's payload
`pay` and the nodes `tv` of its siblings, the candidate is the position header, the payload of every distinct position,
then per level the nodes of the missing siblings. -/
theorem b1PackCand (D : Columns) (lim : ℕ) (hLim : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (pay : ℕ → List UInt8) (tv : ℕ → ℕ → Dig) (xs : List (ℕ × Col)) (hlen : xs.length = D.count)
    (hx : ∀ x ∈ xs, x.1 < 2 ^ D.depth ∧ x.2.words.length = D.rows ∧
      x.2.words.flatMap Fp.toBytes ++ x.2.salt.toList = pay x.1 ∧
      x.2.path = (List.range D.depth).map (fun l => tv l (sibling (x.1 / 2 ^ l)))) :
    packCandidate D (xs.flatMap fun x => plainRecord x.1 x.2) =
      .ok ((xs.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ ((selectedAt (xs.map Prod.fst) 0).map pay).flatten ++
        ((List.range D.depth).map (fun l => (missingSiblings (selectedAt (xs.map Prod.fst) l)).map (tv l))).flatten.flatMap
          (fun d => d.toList)) := by
  set positions := xs.map Prod.fst with hposDef
  let pth : ℕ → List Dig := fun i => (List.range D.depth).map (fun l => tv l (sibling (i / 2 ^ l)))
  have hd64 := jOutColumnsLimit_depth D.count D.rows D.depth lim hLim
  have hLimEq := (jOutColumnsLimit_val D.count D.rows D.depth lim hLim).2
  have hpl : ∀ x ∈ xs, x.2.path.length = D.depth := fun x hx' => by
    rw [(hx x hx').2.2.2, List.length_map, List.length_range]
  have hB : ∀ i ∈ positions, i < 2 ^ D.depth := fun i hi => by
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hi
    exact (hx x hx').1
  have hNatLen : (xs.flatMap fun x => plainRecord x.1 x.2).length = lim := by
    have hg : ∀ ys : List (ℕ × Col), (∀ x ∈ ys, x.2.words.length = D.rows ∧ x.2.path.length = D.depth) →
        (ys.flatMap fun x => plainRecord x.1 x.2).length = ys.length * (8 + (8 * D.rows + 32) + 32 * D.depth) := by
      intro ys
      induction ys with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hys
        rw [List.flatMap_cons, List.length_append, ih (fun x hx' => hys x (by simp [hx'])),
          b1PlainRecord_len D y.1 y.2 (hys y (by simp)).1 (hys y (by simp)).2, List.length_cons]
        ring
    rw [hg xs (fun x hx' => ⟨(hx x hx').2.1, hpl x hx'⟩), hlen, hLimEq]
  have hRd : rdMany (rdRecord D) D.count (xs.flatMap fun x => plainRecord x.1 x.2) =
      .ok (positions.map (fun i => (i, pay i, pth i)), []) := by
    have hGen : ∀ (ys : List (ℕ × Col)) (rest : List UInt8), (∀ x ∈ ys, x ∈ xs) →
        rdMany (rdRecord D) ys.length ((ys.flatMap fun x => plainRecord x.1 x.2) ++ rest) =
          .ok ((ys.map Prod.fst).map (fun i => (i, pay i, pth i)), rest) := by
      intro ys
      induction ys with
      | nil => intro rest _; simp [rdMany, Rd.ret]
      | cons y ys ih =>
        intro rest hys
        have hy := hx y (hys y (by simp))
        simp only [List.length_cons, List.map_cons, List.flatMap_cons, List.append_assoc, rdMany]
        rw [Rd.bnd_of_ok (b1RdRecord D y.1 y.2 hy.1 hd64 hy.2.1 (hpl y (hys y (by simp))) _),
          Rd.bnd_of_ok (ih rest (fun x hx' => hys x (by simp [hx'])))]
        rw [hy.2.2.1, hy.2.2.2]
        rfl
    have h0 := hGen xs [] (fun _ h => h)
    rw [List.append_nil, hlen] at h0
    exact h0
  have hPay := (b1PayTbl pay pth positions ∅ (fun i p h => by rw [rec_get?_empty] at h; cases h)).2
  have hSib := (b1SibTbl pay pth tv D.depth positions (fun _ _ => rfl) ∅
    (fun l q d h => by rw [node_get?_empty] at h; cases h)).2.2
  set items := positions.map (fun i => (i, pay i, pth i))
  set payloads : Records := items.foldl (fun table (i, data, _) => table.insertIfNew i data) ∅
  set siblings : Nodes := items.foldl (fun tree (i, _, path) =>
    path.zipIdx.foldl (fun t (d, level) => t.insertIfNew (level, sibling (i / 2 ^ level)) d) tree) ∅
  have hPosEq : items.map Prod.fst = positions := by
    simp only [items, List.map_map]
    exact List.map_id' positions
  have hColsMap : (selectedAt positions 0).mapM (fun i =>
      match payloads.get? i with
      | some data => Except.ok data
      | none => Except.error "missing native column") =
      .ok ((selectedAt positions 0).map pay) := by
    apply list_mapM_ok
    intro i hi
    have hmem : i ∈ positions := ((sortedUnique_exact positions).2 i).mp hi
    rw [hPay i (Or.inr hmem)]
  have hFront := b1FrontFold tv D.depth positions siblings hSib D.depth (le_refl _)
  unfold packCandidate
  simp only [hLim, hNatLen, ne_eq, not_true_eq_false, ↓reduceIte, hRd, List.isEmpty_nil,
    Bool.not_true, Bind.bind, Except.bind, pure, Except.pure]
  change (do
    let columns ← (sortedUnique (items.map Prod.fst)).mapM (fun i =>
      match payloads.get? i with
      | some data => Except.ok data
      | none => Except.error "missing native column")
    let (_, frontiers) ← (List.range D.depth).foldlM (fun (a : List ℕ × List (List Dig)) level => do
      let frontier ← (missingSiblings a.1).mapM (node siblings level)
      pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2)) (sortedUnique (items.map Prod.fst), [])
    pure ((items.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ columns.flatten ++
      frontiers.reverse.flatten.flatMap (fun (d : Dig) => d.toList))) = _
  rw [hPosEq]
  change (do
    let columns ← (selectedAt positions 0).mapM (fun i =>
      match payloads.get? i with
      | some data => Except.ok data
      | none => Except.error "missing native column")
    let (_, frontiers) ← (List.range D.depth).foldlM (fun (a : List ℕ × List (List Dig)) level => do
      let frontier ← (missingSiblings a.1).mapM (node siblings level)
      pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2)) (selectedAt positions 0, [])
    pure (positions.flatMap (le64 ∘ UInt64.ofNat) ++ columns.flatten ++
      frontiers.reverse.flatten.flatMap (fun (d : Dig) => d.toList))) = _
  rw [hColsMap]
  simp only [Bind.bind, Except.bind]
  simp only [Bind.bind, Except.bind] at hFront
  rw [hFront]
  simp only [pure, Except.pure, List.reverse_reverse]

end Gen

/-! ## 2. At the stored levels -/

/-- The stored node `k` of level `l` (`zeroDig` past the level). -/
def b1Tv (lv : List (Array Dig)) (l k : ℕ) : Dig := (lv.getD l #[])[k]?.getD zeroDig

theorem b1SibI_eq (j : ℕ) : sibI j = sibling j := by
  unfold sibI sibling
  rfl

/-- An honest opening's path is the stored siblings. -/
theorem b1Path_of_openOk (enc : List (Array Fp)) (salts : ℕ → Dig) (s : Shp) (lv : List (Array Dig)) (pos : ℕ)
    (col : Col) (h : OpenOk enc salts s lv pos col) (hpl : col.path.length = s.codeLog) :
    col.path = (List.range s.codeLog).map (fun l => b1Tv lv l (sibling (pos / 2 ^ l))) := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range, hpl]) fun u hu _ => ?_
  have hs := h.2.2.2 u hu
  rw [List.getElem?_eq_getElem hu, b1SibI_eq] at hs
  rw [List.getElem_map, List.getElem_range]
  unfold b1Tv
  rw [hs]
  rfl

theorem b1FlatMap_flatten {α β : Type} (g : α → List β) :
    ∀ L : List (List α), L.flatten.flatMap g = L.flatMap (fun x => x.flatMap g)
  | [] => rfl
  | x :: xs => by rw [List.flatten_cons, List.flatMap_append, List.flatMap_cons, b1FlatMap_flatten g xs]

/-- The stored levels' frontier bytes are the generic frontier at `b1Tv`. -/
theorem b1Front_bytes (lv : List (Array Dig)) (ps : List ℕ) (n : ℕ) :
    ((List.range n).map (fun l => (missingSiblings (selectedAt ps l)).map (b1Tv lv l))).flatten.flatMap
      (fun d => d.toList) = frB lv ps 0 n := by
  unfold frB sibB
  rw [b1FlatMap_flatten, List.flatMap_map, List.range_eq_range']
  simp only [List.flatMap_map]
  rfl

/-- **The candidate of the honest openings is the honest compact wire** `hcW` over the stored levels. -/
theorem packCandidate_hcW (enc : List (Array Fp)) (salts : ℕ → Dig) (s : Shp) (lv : List (Array Dig)) (lim : ℕ)
    (hLim : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit s.checks s.lanes s.codeLog = .ok lim) (hrows : enc.length = s.lanes)
    (xs : List (ℕ × Col)) (hlen : xs.length = s.checks)
    (hok : ∀ x ∈ xs, OpenOk enc salts s lv x.1 x.2 ∧ x.2.path.length = s.codeLog) :
    packCandidate (geometry s) (xs.flatMap fun x => plainRecord x.1 x.2) =
      .ok (hcW (geometry s) (xs.map Prod.fst) enc salts lv) := by
  have h := b1PackCand (geometry s) lim hLim (payB enc salts) (b1Tv lv) xs hlen fun x hx => by
    obtain ⟨ho, hpl⟩ := hok x hx
    refine ⟨ho.1, by rw [ho.2.1, List.length_map, hrows]; rfl, ?_, b1Path_of_openOk enc salts s lv x.1 x.2 ho hpl⟩
    unfold payB
    rw [ho.2.1, ho.2.2.1]
  rw [h, b1Front_bytes]
  unfold hcW
  rw [List.append_assoc]
  rfl

/-! ## 3. The encoder's success -/

/-- A successful pack returns its candidate. -/
theorem packCandidate_of_packR (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig)
    (native a : List UInt8) (h : packR lr H tag D root native = .ok a) : packCandidate D native = .ok a := by
  unfold packR at h
  cases hc : packCandidate D native with
  | error e => rw [hc] at h; cases h
  | ok c =>
    rw [hc] at h
    simp only [Bind.bind, Except.bind] at h
    cases hx : expandR lr H tag D root c with
    | error e => rw [hx] at h; cases h
    | ok r =>
      rw [hx] at h
      dsimp only at h
      split at h
      · cases h; rfl
      · cases h

/-- A successful candidate passed the geometry limit. -/
theorem limit_of_packCandidate (D : Columns) (native a : List UInt8) (h : packCandidate D native = .ok a) :
    ∃ lim, ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim := by
  unfold packCandidate at h
  cases hl : ZK60.Lib.SegmentRun.JHonest.OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | error e => rw [hl] at h; cases h
  | ok lim => exact ⟨lim, rfl⟩

/-- **The encoder's success**: its guards hold, both frontier candidates succeed, and the bytes are the first-rung
framing of the two compact outputs (the H output without its position header). -/
theorem firstEncodeR_some (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (p : FirstRungP) (b : List UInt8) (h : firstEncodeR lr H tags G aRoot hRoot p = some b) :
    (G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k) ∧
      (canon p.fold.maskSum && p.fold.rounds.all (fun (a, b) => canon a && canon b)) = true ∧
      (p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h)) = true ∧
      ∃ a hb, packCandidate (geometry G.a) (p.cols.flatMap fun o => plainRecord o.pos o.a) = .ok a ∧
        packCandidate (geometry G.h) (p.cols.flatMap fun o => plainRecord o.pos o.h) = .ok hb ∧
        a.take (G.a.checks * 8) = hb.take (G.a.checks * 8) ∧
        b = magic ++ p.w2Root.toList ++ foldBytes p.fold ++ a ++ hb.drop (G.a.checks * 8) := by
  unfold firstEncodeR at h
  by_cases g1 : G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k
  swap
  · simp [g1, guard] at h
  by_cases g2 : (canon p.fold.maskSum && p.fold.rounds.all (fun (a, b) => canon a && canon b)) = true
  swap
  · simp [g1, g2, guard] at h
  by_cases g3 : (p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h)) = true
  swap
  · simp only [guard, if_pos g1, if_pos g2] at h
    simp [g3] at h
  refine ⟨g1, g2, g3, ?_⟩
  simp only [guard, if_pos g1, if_pos g2, if_pos g3, Option.bind_eq_bind] at h
  cases hA : packR lr H (tags G.a.role) (geometry G.a) aRoot (p.cols.flatMap fun o => plainRecord o.pos o.a) with
  | error e => simp [hA, Except.toOption] at h
  | ok a =>
    cases hH : packR lr H (tags G.h.role) (geometry G.h) hRoot (p.cols.flatMap fun o => plainRecord o.pos o.h) with
    | error e => simp [hA, hH, Except.toOption] at h
    | ok hb =>
      by_cases g4 : a.take (G.a.checks * 8) = hb.take (G.a.checks * 8)
      · simp only [hA, hH, Except.toOption, g4, Option.bind_some, if_true] at h
        refine ⟨a, hb, packCandidate_of_packR lr H _ _ _ _ a hA, packCandidate_of_packR lr H _ _ _ _ hb hH, g4, ?_⟩
        simpa using h.symm
      · simp [hA, hH, Except.toOption, g4] at h

/-! ## 4. Fixture and failure control -/

section NonVac

/-- A one-word column with the zero salt and an empty path. -/
def b1PkCol : Col := ⟨[Fp.new 1], zeroDig, []⟩

/-- **Fixture**: one record at position `0` of a depth-0 tree meets every premise of `b1PackCand`, so its candidate
succeeds (the header, then the payload). -/
theorem nv_pack : packCandidate ⟨1, 1, 0⟩ ([(0, b1PkCol)].flatMap fun x => plainRecord x.1 x.2) =
    .ok (([(0, b1PkCol)].map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++
      ((selectedAt ([(0, b1PkCol)].map Prod.fst) 0).map (fun _ => b1PkCol.words.flatMap Fp.toBytes ++ b1PkCol.salt.toList)).flatten ++
      ((List.range 0).map (fun l => (missingSiblings (selectedAt ([(0, b1PkCol)].map Prod.fst) l)).map
        ((fun _ _ => zeroDig : ℕ → ℕ → Dig) l))).flatten.flatMap (fun d => d.toList)) :=
  b1PackCand ⟨1, 1, 0⟩ 48 (by decide) (fun _ => b1PkCol.words.flatMap Fp.toBytes ++ b1PkCol.salt.toList)
    (fun _ _ => zeroDig) [(0, b1PkCol)] rfl fun x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨by decide, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- **Failure control**: a record at position `1` is outside a depth-0 tree; the candidate refuses. -/
theorem nv_pack_fail : packCandidate ⟨1, 1, 0⟩ ([(1, b1PkCol)].flatMap fun x => plainRecord x.1 x.2) =
    .error "index outside committed domain" := by
  rfl

/-- **Non-vacuity**: the honest record's candidate succeeds; the out-of-domain record's candidate refuses. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × Col)
  premises xs := xs = [(0, b1PkCol)]
  honestAccepts xs := (∃ out, packCandidate ⟨1, 1, 0⟩ (xs.flatMap fun x => plainRecord x.1 x.2) = .ok out) ∧
    ∀ out, packCandidate ⟨1, 1, 0⟩ ([(1, b1PkCol)].flatMap fun x => plainRecord x.1 x.2) ≠ .ok out

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[(0, b1PkCol)], rfl, ⟨_, nv_pack⟩, fun out h => by rw [nv_pack_fail] at h; cases h⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1Pack

