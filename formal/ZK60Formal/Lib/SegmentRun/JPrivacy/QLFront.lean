/-
The shared query-log model of the honest prover, part 11: the retained-frontier reader and writer at any leaf rule.

The block tower's compact first-rung wire packs and expands its opened A and H columns with the retained frontier
(`firstEncodeR` calls `packR`, `firstDecodeR` calls `expandR`). Lane J8's `RetainedFrontierOC.expandOC` is at the v1
leaf (two queries per column); here, at any `QLTree.LeafOC lr L`, with run EQUAL to the leaf-generic twin under
`liftH` on EVERY input:

* `payloadLeafOC` (`payloadLeafR lr`, `bd` queries), `readInitOC` (`readInitialLevelR lr`),
  `readParentsOC` / `readLevelOC` / `readLevelsOC` (the private `readParentLevel`, one node query per parent);
* **`expandOCR`** (`expandR lr`; budget `(bd + D.depth) * D.count`);
* **`packOCR`** (`packR lr`: the pure candidate, then `expandOCR`; same budget).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at v2 a one-word payload leaf is its single query, and a payload with a
trailing byte is refused with no query.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTree
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleProver

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLFront

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (hq hq_run hq_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 toyH toyDig)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (payloadLeafR readInitialLevelR expandR packR)
open private Records Nodes sortedUnique nativeTake nativeDig node readParentLevel readRestored packCandidate
  rdPosition missingSiblings frontierUnique_len rdManyNative_len posNative_len
  from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-! ## 1. The leaf and the initial level -/

/-- **`payloadLeafR lr` by queries**: the pure payload checks, then the rule's leaf. -/
def payloadLeafOC (tag : MTag) (D : Columns) (payload : List UInt8) : OC (QB L) Dig (Except String Dig) :=
  match (rdMany rdFp D.rows) payload with
  | .error e => .ret (.error (if e = noncanonMsg then "noncanonical column word" else e))
  | .ok (_, rest) =>
    match nativeDig rest with
    | .error e => .ret (.error e)
    | .ok (salt, ending) =>
      if ending.isEmpty then (lo.oc tag salt (payload.take (8 * D.rows))).bind fun d => .ret (.ok d)
      else .ret (.error "invalid column payload extent")

theorem payloadLeafOC_run (G : QB L → Dig) (tag : MTag) (D : Columns) (payload : List UInt8) :
    (payloadLeafOC lo tag D payload).run G = payloadLeafR lr (liftH G) tag D payload := by
  unfold payloadLeafOC payloadLeafR
  cases rdMany rdFp D.rows payload with
  | error e => rfl
  | ok p =>
    rcases p with ⟨_, rest⟩
    dsimp only [Bind.bind, Except.bind]
    cases nativeDig rest with
    | error e => rfl
    | ok q =>
      rcases q with ⟨salt, ending⟩
      dsimp only [Bind.bind, Except.bind]
      cases ending.isEmpty
      · rfl
      · simp only [↓reduceIte, OC.run_bind, lo.run_eq]
        rfl

theorem payloadLeafOC_bounded (tag : MTag) (D : Columns) (payload : List UInt8) :
    (payloadLeafOC lo tag D payload).Bounded lo.bd := by
  unfold payloadLeafOC
  cases rdMany rdFp D.rows payload with
  | error e => trivial
  | ok p =>
    rcases p with ⟨_, rest⟩
    dsimp only
    cases nativeDig rest with
    | error e => trivial
    | ok q =>
      rcases q with ⟨salt, ending⟩
      dsimp only
      cases ending.isEmpty
      · trivial
      · simp only [↓reduceIte]
        exact OC.Bounded.mono (q := lo.bd + 0) (OC.Bounded.bind (lo.bounded tag salt _) fun _ => trivial) le_rfl

/-- The initial level's loop: per selected position the payload and its leaf. -/
def readInitOC (tag : MTag) (D : Columns) :
    List ℕ → Records × Nodes × List UInt8 → OC (QB L) Dig (Except String (Records × Nodes × List UInt8))
  | [], acc => .ret (.ok acc)
  | i :: is, acc =>
    match nativeTake (8 * D.rows + 32) acc.2.2 with
    | .error e => .ret (.error e)
    | .ok (payload, rest) =>
      (payloadLeafOC lo tag D payload).bind fun r =>
        match r with
        | .error e => .ret (.error e)
        | .ok h => readInitOC tag D is (acc.1.insert i payload, acc.2.1.insert (0, i) h, rest)

theorem readInitOC_run (G : QB L → Dig) (tag : MTag) (D : Columns) :
    ∀ (sel : List ℕ) (acc : Records × Nodes × List UInt8),
    (readInitOC lo tag D sel acc).run G =
      sel.foldlM (fun a i => do
        let (payload, rest) ← nativeTake (8 * D.rows + 32) a.2.2
        let h ← payloadLeafR lr (liftH G) tag D payload
        pure (a.1.insert i payload, a.2.1.insert (0, i) h, rest)) acc
  | [], _ => rfl
  | i :: is, acc => by
    simp only [readInitOC, List.foldlM_cons]
    cases nativeTake (8 * D.rows + 32) acc.2.2 with
    | error e => rfl
    | ok pr =>
      rcases pr with ⟨payload, rest⟩
      dsimp only [Bind.bind, Except.bind]
      rw [OC.run_bind, payloadLeafOC_run]
      cases payloadLeafR lr (liftH G) tag D payload with
      | error e => rfl
      | ok h =>
        dsimp only [Pure.pure, Except.pure]
        exact readInitOC_run G tag D is _

theorem readInitialLevelR_eq (H : HIn → Dig) (tag : MTag) (D : Columns) (sel : List ℕ) (wire : List UInt8) :
    readInitialLevelR lr H tag D sel wire =
      sel.foldlM (fun a i => do
        let (payload, rest) ← nativeTake (8 * D.rows + 32) a.2.2
        let h ← payloadLeafR lr H tag D payload
        pure (a.1.insert i payload, a.2.1.insert (0, i) h, rest)) (∅, ∅, wire) := rfl

theorem readInitOC_bounded (tag : MTag) (D : Columns) :
    ∀ (sel : List ℕ) (acc : Records × Nodes × List UInt8), (readInitOC lo tag D sel acc).Bounded (lo.bd * sel.length)
  | [], _ => trivial
  | i :: is, acc => by
    unfold readInitOC
    cases nativeTake (8 * D.rows + 32) acc.2.2 with
    | error e => trivial
    | ok pr =>
      rcases pr with ⟨payload, rest⟩
      dsimp only
      refine OC.Bounded.mono (q := lo.bd + lo.bd * is.length) ?_ (by rw [List.length_cons, Nat.mul_succ]; omega)
      refine OC.Bounded.bind (payloadLeafOC_bounded lo tag D payload) fun r => ?_
      rcases r with e | h
      · trivial
      · exact readInitOC_bounded tag D is _

/-! ## 2. The parent levels (leaf-free: one node query per parent) -/

/-- One level's parents, each asked. -/
def readParentsOC (tag : MTag) (level : ℕ) : List ℕ → Nodes → OC (QB L) Dig (Except String Nodes)
  | [], tree => .ret (.ok tree)
  | i :: is, tree =>
    match node tree level (2 * i) with
    | .error e => .ret (.error e)
    | .ok left =>
      match node tree level (2 * i + 1) with
      | .error e => .ret (.error e)
      | .ok right =>
        (hq ⟨tag.node, left.toList ++ right.toList⟩).bind fun parent =>
          readParentsOC tag level is (tree.insert (level + 1, i) parent)

theorem readParentsOC_run (G : QB L → Dig) (tag : MTag) (level : ℕ) :
    ∀ (parents : List ℕ) (tree : Nodes),
    (readParentsOC tag level parents tree).run G =
      parents.foldlM (fun t i => do
        let left ← node t level (2 * i)
        let right ← node t level (2 * i + 1)
        pure (t.insert (level + 1, i) (hashPair (liftH G) tag left right))) tree
  | [], _ => rfl
  | i :: is, tree => by
    simp only [readParentsOC, List.foldlM_cons]
    cases node tree level (2 * i) with
    | error e => rfl
    | ok left =>
      dsimp only [Bind.bind, Except.bind]
      cases node tree level (2 * i + 1) with
      | error e => rfl
      | ok right =>
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        rw [OC.run_bind, hq_run]
        exact readParentsOC_run G tag level is _

theorem readParentsOC_bounded (tag : MTag) (level : ℕ) :
    ∀ (parents : List ℕ) (tree : Nodes), (readParentsOC (L := L) tag level parents tree).Bounded parents.length
  | [], _ => trivial
  | i :: is, tree => by
    unfold readParentsOC
    cases node tree level (2 * i) with
    | error e => trivial
    | ok left =>
      dsimp only
      cases node tree level (2 * i + 1) with
      | error e => trivial
      | ok right =>
        dsimp only
        refine OC.Bounded.mono (q := 1 + is.length) ?_ (by rw [List.length_cons]; omega)
        exact OC.Bounded.bind (hq_bounded _) fun _ => readParentsOC_bounded tag level is _

/-- One level (`readParentLevel`): the pure sibling reads, then the parents asked. -/
def readLevelOC (tag : MTag) (lvl : ℕ) (acc : List ℕ × Nodes × List UInt8) :
    OC (QB L) Dig (Except String (List ℕ × Nodes × List UInt8)) :=
  match (missingSiblings acc.1).foldlM (fun a i => do
      let (d, raw) ← nativeDig a.2
      pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
  | .error e => .ret (.error e)
  | .ok (full, rest) =>
    (readParentsOC tag lvl (sortedUnique (acc.1.map (fun i => i / 2))) full).bind fun r =>
      match r with
      | .error e => .ret (.error e)
      | .ok next => .ret (.ok (sortedUnique (acc.1.map (fun i => i / 2)), next, rest))

theorem readLevelOC_run (G : QB L → Dig) (tag : MTag) (lvl : ℕ) (acc : List ℕ × Nodes × List UInt8) :
    (readLevelOC tag lvl acc).run G = readParentLevel (liftH G) tag lvl acc := by
  unfold readLevelOC readParentLevel
  cases (missingSiblings acc.1).foldlM (fun a i => do
      let (d, raw) ← nativeDig a.2
      pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
  | error e => rfl
  | ok pr =>
    rcases pr with ⟨full, rest⟩
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [OC.run_bind, readParentsOC_run]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    split <;> rename_i heq <;> simp only [heq] <;> rfl

theorem readLevelOC_bounded (tag : MTag) (lvl : ℕ) (cap : ℕ) (acc : List ℕ × Nodes × List UInt8)
    (hcap : acc.1.length ≤ cap) : (readLevelOC (L := L) tag lvl acc).Bounded cap := by
  unfold readLevelOC
  cases (missingSiblings acc.1).foldlM (fun a i => do
      let (d, raw) ← nativeDig a.2
      pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
  | error e => trivial
  | ok pr =>
    rcases pr with ⟨full, rest⟩
    dsimp only
    have hp : (sortedUnique (acc.1.map (fun i => i / 2))).length ≤ cap :=
      (frontierUnique_len (acc.1.map (fun i => i / 2))).trans (by simpa [List.length_map] using hcap)
    refine OC.Bounded.mono (q := (sortedUnique (acc.1.map (fun i => i / 2))).length + 0) ?_ (by omega)
    refine OC.Bounded.bind (readParentsOC_bounded tag lvl _ full) fun r => ?_
    rcases r with e | next <;> trivial

/-- Every value `readLevelOC` can return keeps the active positions within `cap`. -/
theorem readLevelOC_allRet (tag : MTag) (lvl : ℕ) (cap : ℕ) (acc : List ℕ × Nodes × List UInt8)
    (hcap : acc.1.length ≤ cap) :
    QLBase.AllRet (fun r : Except String (List ℕ × Nodes × List UInt8) => ∀ a, r = .ok a → a.1.length ≤ cap)
      (readLevelOC (L := L) tag lvl acc) := by
  unfold readLevelOC
  cases (missingSiblings acc.1).foldlM (fun a i => do
      let (d, raw) ← nativeDig a.2
      pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
  | error e => exact fun a h => by cases h
  | ok pr =>
    rcases pr with ⟨full, rest⟩
    dsimp only
    have hp : (sortedUnique (acc.1.map (fun i => i / 2))).length ≤ cap :=
      (frontierUnique_len (acc.1.map (fun i => i / 2))).trans (by simpa [List.length_map] using hcap)
    refine QLBase.allRet_bind (QLBase.allRet_true _) fun r _ => ?_
    rcases r with e | next
    · exact fun a h => by cases h
    · intro a h
      cases h
      exact hp

/-- All levels, in order. -/
def readLevelsOC (tag : MTag) : List ℕ → List ℕ × Nodes × List UInt8 →
    OC (QB L) Dig (Except String (List ℕ × Nodes × List UInt8))
  | [], acc => .ret (.ok acc)
  | lvl :: lvls, acc =>
    (readLevelOC tag lvl acc).bind fun r =>
      match r with
      | .error e => .ret (.error e)
      | .ok a => readLevelsOC tag lvls a

theorem readLevelsOC_run (G : QB L → Dig) (tag : MTag) :
    ∀ (lvls : List ℕ) (acc : List ℕ × Nodes × List UInt8),
    (readLevelsOC tag lvls acc).run G = lvls.foldlM (fun a level => readParentLevel (liftH G) tag level a) acc
  | [], _ => rfl
  | lvl :: lvls, acc => by
    simp only [readLevelsOC, List.foldlM_cons, OC.run_bind, readLevelOC_run]
    cases readParentLevel (liftH G) tag lvl acc with
    | error e => rfl
    | ok a => exact readLevelsOC_run G tag lvls a

theorem readLevelsOC_bounded (tag : MTag) (cap : ℕ) :
    ∀ (lvls : List ℕ) (acc : List ℕ × Nodes × List UInt8), acc.1.length ≤ cap →
    (readLevelsOC (L := L) tag lvls acc).Bounded (lvls.length * cap)
  | [], _, _ => trivial
  | lvl :: lvls, acc, hcap => by
    unfold readLevelsOC
    refine OC.Bounded.mono (q := cap + lvls.length * cap) ?_ (by rw [List.length_cons, Nat.succ_mul]; omega)
    refine QLBase.bounded_bind_dep (readLevelOC_bounded tag lvl cap acc hcap)
      (readLevelOC_allRet tag lvl cap acc hcap) fun r hr => ?_
    rcases r with e | a
    · trivial
    · exact readLevelsOC_bounded tag cap lvls a (hr a rfl)

/-! ## 3. The reader and the writer -/

/-- **`expandR lr` by queries.** -/
def expandOCR (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  match OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | .error e => .ret (.error e)
  | .ok _ =>
    match rdMany (rdPosition D) D.count wire with
    | .error e => .ret (.error e)
    | .ok (positions, rest) =>
      (readInitOC lo tag D (sortedUnique positions) (∅, ∅, rest)).bind fun r =>
        match r with
        | .error e => .ret (.error e)
        | .ok (records, tree, rest') =>
          (readLevelsOC tag (List.range D.depth) (sortedUnique positions, tree, rest')).bind fun r2 =>
            match r2 with
            | .error e => .ret (.error e)
            | .ok (_, tree', ending) =>
              .ret (do
                let actual ← node tree' D.depth 0
                if !ending.isEmpty || actual ≠ root then .error "compact proof extent or commitment root differs" else
                  let restored ← positions.mapM (readRestored D records tree')
                  pure restored.flatten)

theorem expandOCR_run (G : QB L → Dig) (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    (expandOCR lo tag D root wire).run G = expandR lr (liftH G) tag D root wire := by
  unfold expandOCR expandR
  cases OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | error e => rfl
  | ok _ =>
    dsimp only [Bind.bind, Except.bind]
    cases rdMany (rdPosition D) D.count wire with
    | error e => rfl
    | ok pr =>
      rcases pr with ⟨positions, rest⟩
      dsimp only [Bind.bind, Except.bind]
      rw [OC.run_bind, readInitOC_run, ← readInitialLevelR_eq]
      cases readInitialLevelR lr (liftH G) tag D (sortedUnique positions) rest with
      | error e => rfl
      | ok res =>
        rcases res with ⟨records, tree, rest'⟩
        dsimp only [Bind.bind, Except.bind]
        rw [OC.run_bind, readLevelsOC_run]
        cases (List.range D.depth).foldlM (fun a level => readParentLevel (liftH G) tag level a)
            (sortedUnique positions, tree, rest') with
        | error e => rfl
        | ok res' =>
          rcases res' with ⟨_, tree', ending⟩
          rfl

theorem expandOCR_bounded (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    (expandOCR lo tag D root wire).Bounded ((lo.bd + D.depth) * D.count) := by
  unfold expandOCR
  cases OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | error e => trivial
  | ok _ =>
    dsimp only
    cases hp : rdMany (rdPosition D) D.count wire with
    | error e => trivial
    | ok pr =>
      rcases pr with ⟨positions, rest⟩
      dsimp only
      have hposLen : positions.length = D.count :=
        (rdManyNative_len (rdPosition D) 8 (fun _ _ _ h => posNative_len D h) D.count wire rest positions hp).1
      have hselLen : (sortedUnique positions).length ≤ D.count :=
        (frontierUnique_len positions).trans hposLen.le
      refine OC.Bounded.mono (q := lo.bd * (sortedUnique positions).length + ((List.range D.depth).length * D.count
        + 0)) ?_ (by rw [List.length_range, Nat.add_mul]; have := Nat.mul_le_mul_left lo.bd hselLen; omega)
      refine OC.Bounded.bind (readInitOC_bounded lo tag D _ _) fun r => ?_
      rcases r with e | ⟨records, tree, rest'⟩
      · trivial
      · dsimp only
        refine OC.Bounded.bind (readLevelsOC_bounded tag D.count _ _ hselLen) fun r2 => ?_
        rcases r2 with e | ⟨_, tree', ending⟩ <;> trivial

/-- **`packR lr` by queries**: the pure candidate, then the reader. -/
def packOCR (tag : MTag) (D : Columns) (root : Dig) (native : List UInt8) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  match packCandidate D native with
  | .error e => .ret (.error e)
  | .ok compact =>
    (expandOCR lo tag D root compact).bind fun r =>
      .ret (match r with
        | .error e => .error e
        | .ok restored => if restored = native then .ok compact else .error "native path or repeated column differs")

theorem packOCR_run (G : QB L → Dig) (tag : MTag) (D : Columns) (root : Dig) (native : List UInt8) :
    (packOCR lo tag D root native).run G = packR lr (liftH G) tag D root native := by
  unfold packOCR packR
  cases packCandidate D native with
  | error e => rfl
  | ok compact =>
    dsimp only [Bind.bind, Except.bind]
    rw [OC.run_bind, expandOCR_run]
    cases expandR lr (liftH G) tag D root compact with
    | error e => rfl
    | ok restored => rfl

theorem packOCR_bounded (tag : MTag) (D : Columns) (root : Dig) (native : List UInt8) :
    (packOCR lo tag D root native).Bounded ((lo.bd + D.depth) * D.count) := by
  unfold packOCR
  cases packCandidate D native with
  | error e => trivial
  | ok compact =>
    dsimp only
    exact OC.Bounded.mono (q := (lo.bd + D.depth) * D.count + 0)
      (OC.Bounded.bind (expandOCR_bounded lo tag D root compact) fun _ => trivial) le_rfl

/-! ## 4. Non-vacuity -/

/-- **Fixture**: at v2 the leaf of a one-word payload is its single query; a payload with a trailing byte is refused
with no query (and the refusal is not the leaf). -/
theorem payloadLeafOC_fixture (G : QB 256 → Dig) :
    (payloadLeafOC (lrV2OC (L := 256)) MTag.legacy ⟨1, 1, 0⟩ (List.replicate 8 0 ++ (toyDig 1).toList)).run G =
        .ok (liftH G ⟨MTag.legacy.leaf, (toyDig 1).toList ++ List.replicate 8 0⟩) ∧
      (payloadLeafOC (lrV2OC (L := 256)) MTag.legacy ⟨1, 1, 0⟩
        (List.replicate 8 0 ++ (toyDig 1).toList ++ [0])).Bounded 0 := by
  refine ⟨?_, ?_⟩
  · rw [payloadLeafOC_run]
    rfl
  · exact trivial

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Columns
  premises D := D = ⟨1, 1, 0⟩
  honestAccepts D := ∀ G : QB 256 → Dig,
    (payloadLeafOC (lrV2OC (L := 256)) MTag.legacy D (List.replicate 8 0 ++ (toyDig 1).toList)).run G =
        .ok (liftH G ⟨MTag.legacy.leaf, (toyDig 1).toList ++ List.replicate 8 0⟩) ∧
      (payloadLeafOC (lrV2OC (L := 256)) MTag.legacy D (List.replicate 8 0 ++ (toyDig 1).toList ++ [0])).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨1, 1, 0⟩, rfl, payloadLeafOC_fixture⟩

end ZK60.Lib.SegmentRun.JPrivacy.QLFront
