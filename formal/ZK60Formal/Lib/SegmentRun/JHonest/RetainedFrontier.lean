/-
J8 retained column records. Mirror multiproof/src/lib.rs::expand, using
the existing executable commitment keys and digest functions.
-/
import Std.Data.TreeMap
import Mathlib.Data.Nat.Bitwise
import ZK60Formal.Lib.SegmentRun.JHonest.OutWire
import ZK60Formal.ProtocolClassify

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.RetainedFrontier

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV

structure Columns where
  count : ℕ
  rows : ℕ
  depth : ℕ

private abbrev Records := Std.TreeMap ℕ (List UInt8)
private def compareNode (a b : ℕ × ℕ) : Ordering :=
  match compare a.1 b.1 with
  | .eq => compare a.2 b.2
  | order => order

private abbrev Nodes := Std.TreeMap (ℕ × ℕ) Dig compareNode

private def insertPosition (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | p :: ps =>
    if i < p then i :: p :: ps else
    if i = p then p :: ps else p :: insertPosition i ps

private def sortedUnique (ps : List ℕ) : List ℕ :=
  ps.foldl (fun ordered i => insertPosition i ordered) []


private theorem insertPosition_mem (i j : ℕ) (ps : List ℕ) :
    j ∈ insertPosition i ps ↔ j = i ∨ j ∈ ps := by
  induction ps with
  | nil => simp [insertPosition]
  | cons p ps ih =>
    by_cases hp : i < p
    · simp [insertPosition, hp]
    · by_cases he : i = p
      · subst p
        simp [insertPosition]
      · simp [insertPosition, hp, he, ih, or_left_comm]

private theorem insertPosition_strict (i : ℕ) {ps : List ℕ}
    (h : ps.Pairwise (· < ·)) : (insertPosition i ps).Pairwise (· < ·) := by
  induction ps with
  | nil => simp [insertPosition]
  | cons p ps ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp h
    by_cases hp : i < p
    · simp only [insertPosition, hp, ite_true, List.pairwise_cons]
      refine ⟨?_, hl, ht⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hp
      · exact Nat.lt_trans hp (hl j hm)
    · by_cases he : i = p
      · subst i
        simpa [insertPosition] using h
      · simp only [insertPosition, hp, he, ite_false, List.pairwise_cons]
        refine ⟨?_, ih ht⟩
        intro j hj
        rcases (insertPosition_mem i j ps).mp hj with rfl | hm
        · exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hp) (fun eq => he eq.symm)
        · exact hl j hm

private theorem positionsFold (acc more : List ℕ) (ha : acc.Pairwise (· < ·)) :
    let f := more.foldl (fun ps i => insertPosition i ps) acc
    f.Pairwise (· < ·) ∧ ∀ j, j ∈ f ↔ j ∈ acc ∨ j ∈ more := by
  induction more generalizing acc with
  | nil => simp [ha]
  | cons p more ih =>
    change (more.foldl (fun ps i => insertPosition i ps) (insertPosition p acc)).Pairwise (· < ·) ∧ _
    obtain ⟨ht, hm⟩ := ih (insertPosition p acc) (insertPosition_strict p ha)
    refine ⟨ht, ?_⟩
    intro j
    simp only [List.foldl_cons, hm, insertPosition_mem, List.mem_cons]
    tauto

/-- The table iterator has the same selected-position semantics as a
native ordered set: strictly increasing, no repeats, and exactly the
positions named by the caller. -/
theorem sortedUnique_exact (ps : List ℕ) :
    (sortedUnique ps).Pairwise (· < ·) ∧
      ∀ i, i ∈ sortedUnique ps ↔ i ∈ ps := by
  simpa [sortedUnique] using positionsFold [] ps (by simp)


private def sibling (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- The arithmetic toggle reads the native sibling at every position. -/
theorem sibling_eq_xor (i : ℕ) : sibling i = i ^^^ 1 := by
  unfold sibling
  split
  · rename_i he
    exact (Nat.xor_one_of_even (Nat.even_iff.mpr he)).symm
  · rename_i ho
    exact (Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))).symm


/-- Iterate selected positions in increasing order, then visit their
missing siblings in that order. Sorting the sibling outputs anew would
be a different wire rule. -/
private def missingSiblings (selected : List ℕ) : List ℕ :=
  (selected.filter fun i => !(selected.contains (sibling i))).map sibling

private def nativeTake (n : ℕ) : Rd (List UInt8) := fun raw =>
  match rdBytes n raw with
  | .ok p => .ok p
  | .error _ => .error "truncated column opening"

private def nativeDig : Rd Dig :=
  Rd.bnd (nativeTake 32) fun d =>
    match digOf? d with
    | some a => Rd.ret a
    | none => Rd.fail "truncated column opening"

private def rdPosition (D : Columns) : Rd ℕ :=
  Rd.bnd (nativeTake 8) fun i =>
    Rd.bnd (Rd.guard (2 ^ D.depth ≤ leNat i) "index outside committed domain") fun _ => Rd.ret (leNat i)

private def node (tree : Nodes) (level pos : ℕ) : Except String Dig :=
  match tree.get? (level, pos) with
  | some d => .ok d
  | none => .error "missing frontier node"

private def payloadLeaf (H : HIn → Dig) (tag : MTag) (D : Columns) (payload : List UInt8) :
    Except String Dig := do
  let (_, rest) ← match (rdMany rdFp D.rows) payload with
    | .ok p => .ok p
    | .error e => .error (if e = noncanonMsg then "noncanonical column word" else e)
  let (salt, ending) ← nativeDig rest
  if ending.isEmpty then
    pure (saltLeaf H tag (H ⟨tag.col, payload.take (8 * D.rows)⟩) salt)
  else
    .error "invalid column payload extent"

private def readInitialLevel (H : HIn → Dig) (tag : MTag) (D : Columns)
    (selected : List ℕ) (wire : List UInt8) : Except String (Records × Nodes × List UInt8) :=
  selected.foldlM (fun a i => do
    let (payload, rest) ← nativeTake (8 * D.rows + 32) a.2.2
    let h ← payloadLeaf H tag D payload
    pure (a.1.insert i payload, a.2.1.insert (0, i) h, rest)) (∅, ∅, wire)

private def readParentLevel (H : HIn → Dig) (tag : MTag) (level : ℕ)
    (a : List ℕ × Nodes × List UInt8) : Except String (List ℕ × Nodes × List UInt8) := do
  let (full, rest) ← (missingSiblings a.1).foldlM (fun acc i => do
    let (d, raw) ← nativeDig acc.2
    pure (acc.1.insert (level, i) d, raw)) (a.2.1, a.2.2)
  let parents := sortedUnique (a.1.map (fun i => i / 2))
  let next ← parents.foldlM (fun tree i => do
    let left ← node tree level (2 * i)
    let right ← node tree level (2 * i + 1)
    pure (tree.insert (level + 1, i) (hashPair H tag left right))) full
  pure (parents, next, rest)

private def readRestored (D : Columns) (records : Records) (tree : Nodes) (i : ℕ) :
    Except String (List UInt8) := do
  let payload ← match records.get? i with
    | some r => .ok r
    | none => .error "missing compact column"
  let path ← (List.range D.depth).mapM (fun level => node tree level (sibling (i / 2 ^ level)))
  pure (le64 (UInt64.ofNat i) ++ payload ++ path.flatMap (fun d => d.toList))

/-- Restore in the original draw order, retaining repeat visits. Leaf
payloads are read once per distinct position; every root is checked
before returning the expanded columns. -/
def expand (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    Except String (List UInt8) := do
  let _ ← OutWire.jOutColumnsLimit D.count D.rows D.depth
  let (positions, rest) ← rdMany (rdPosition D) D.count wire
  let selected := sortedUnique positions
  let (records, tree, rest) ← readInitialLevel H tag D selected rest
  let (_, tree, ending) ← (List.range D.depth).foldlM
    (fun a level => readParentLevel H tag level a) (selected, tree, rest)
  let actual ← node tree D.depth 0
  if !ending.isEmpty || actual ≠ root then .error "compact proof extent or commitment root differs" else
    let restored ← positions.mapM (readRestored D records tree)
    pure restored.flatten

/-- Resolve the three endpoint group geometries from the same ordinary
stage layout as `jOutRetainedRead`. -/
def outColumns (g : StageGeom) (i : ℕ) : Option Columns :=
  match i with
  | 0 => some ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩
  | 1 => some ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩
  | 2 => some ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩
  | _ => none

/-- Concrete value for the decoder's local expansion argument. `H`
and `tag` are the same commitment hash and keys used by the stage. -/
def expandOut (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (i : ℕ) (key compact : List UInt8) : Except String (List UInt8) := do
  let d ← match outColumns g i with
    | some d => .ok d
    | none => .error "unexpected OUT-C retained group"
  let root ← match digOf? key with
    | some root => .ok root
    | none => .error "invalid retained root extent"
  expand H tag d root compact

private def fixtureDigest (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
private def fixtureTag : MTag := ⟨some (fixtureDigest 3), some (fixtureDigest 5), some (fixtureDigest 7)⟩
private def fixtureHash (q : HIn) : Dig :=
  fixtureDigest ((q.msg.headD 0) * 11 + q.msg[32]?.getD 0 * 23 +
    (q.key.map (fun d => d.toList.headD 0)).getD 0)
private def fixtureBody (x s : UInt8) : List UInt8 :=
  le64 (UInt64.ofNat x.toNat) ++ (fixtureDigest s).toList
private def leaf0 : Dig := saltLeaf fixtureHash fixtureTag (fixtureHash ⟨fixtureTag.col, le64 1⟩) (fixtureDigest 13)
private def leaf2 : Dig := saltLeaf fixtureHash fixtureTag (fixtureHash ⟨fixtureTag.col, le64 2⟩) (fixtureDigest 17)
private def parent0 : Dig := hashPair fixtureHash fixtureTag leaf0 (fixtureDigest 19)
private def parent1 : Dig := hashPair fixtureHash fixtureTag leaf2 (fixtureDigest 29)
private def fixtureRoot : Dig := hashPair fixtureHash fixtureTag parent0 parent1
private def fixtureProof : List UInt8 :=
  le64 2 ++ le64 0 ++ le64 2 ++ fixtureBody 1 13 ++ fixtureBody 2 17 ++
    (fixtureDigest 19).toList ++ (fixtureDigest 29).toList
private def fixtureNative : List UInt8 :=
  let rec2 := le64 2 ++ fixtureBody 2 17 ++ (fixtureDigest 29).toList ++ parent0.toList
  let rec0 := le64 0 ++ fixtureBody 1 13 ++ (fixtureDigest 19).toList ++ parent1.toList
  rec2 ++ rec0 ++ rec2

set_option maxRecDepth 8192 in
/-- Two distinct leaves with omitted siblings and a repeated,
out-of-order draw. The restored output includes both native paths and
the duplicate record in the third position. -/
theorem expand_accepts_repeat_fixture :
    expand fixtureHash fixtureTag ⟨3, 1, 2⟩ fixtureRoot fixtureProof = .ok fixtureNative := by
  rfl

set_option maxRecDepth 8192 in
/-- The frontier cannot be used under a different commitment. -/
theorem expand_rejects_root_fixture :
    expand fixtureHash fixtureTag ⟨3, 1, 2⟩ (fixtureDigest 0) fixtureProof =
      .error "compact proof extent or commitment root differs" := by
  rfl


/-! ## Retained frontier writer -/

private def rdRecord (D : Columns) :
    Rd (ℕ × List UInt8 × List Dig) :=
  Rd.bnd (rdPosition D) fun i => Rd.bnd (nativeTake (8 * D.rows + 32)) fun payload =>
    Rd.bnd (rdMany nativeDig D.depth) fun path => Rd.ret (i, payload, path)

private def nativeRoot (H : HIn → Dig) (tag : MTag) (D : Columns) (native : List UInt8) :
    Except String Dig := do
  let ((i, raw, path), _) ← rdRecord D native
  let leaf ← payloadLeaf H tag D raw
  pure (foldPath H tag leaf i path)

private def packCandidate (D : Columns) (original : List UInt8) : Except String (List UInt8) := do
  let size ← OutWire.jOutColumnsLimit D.count D.rows D.depth
  if original.length ≠ size then .error "native opening extent differs" else
    let (items, ending) ← rdMany (rdRecord D) D.count original
    if !ending.isEmpty then .error "native opening extent differs" else
      let positions := items.map Prod.fst
      let headers := positions.flatMap (le64 ∘ UInt64.ofNat)
      let selected := sortedUnique positions
      let payloads : Records := items.foldl (fun table (i, data, _) => table.insertIfNew i data) ∅
      let siblings : Nodes := items.foldl (fun tree (i, _, path) =>
        (path.zipIdx).foldl (fun t (d, level) => t.insertIfNew (level, sibling (i / 2 ^ level)) d) tree) ∅
      let columns ← selected.mapM (fun i =>
        match payloads.get? i with
        | some data => .ok data
        | none => .error "missing native column")
      let (_, frontiers) ← (List.range D.depth).foldlM (fun a level => do
        let frontier ← (missingSiblings a.1).mapM (node siblings level)
        pure (sortedUnique (a.1.map (fun i => i / 2)), frontier :: a.2)) (selected, [])
      pure (headers ++ columns.flatten ++ frontiers.reverse.flatten.flatMap (fun d => d.toList))

/-- The native writer checks every restored byte, so a conflicting
repeat or sibling cannot be lost when building a unique-position map. -/
def pack (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig) (native : List UInt8) :
    Except String (List UInt8) := do
  let compact ← packCandidate D native
  let restored ← expand H tag D root compact
  if restored = native then .ok compact else .error "native path or repeated column differs"

theorem expand_of_pack (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig)
    (native compact : List UInt8) (h : pack H tag D root native = .ok compact) :
    expand H tag D root compact = .ok native := by
  cases hp : packCandidate D native with
  | error e => simp [pack, hp, Bind.bind, Except.bind] at h
  | ok bytes =>
    cases hx : expand H tag D root bytes with
    | error e => simp [pack, hp, hx, Bind.bind, Except.bind] at h
    | ok restored =>
      by_cases hg : restored = native
      · have he : bytes = compact := by simpa [pack, hp, hx, hg, Bind.bind, Except.bind] using h
        rw [← he, hx, hg]
      · simp [pack, hp, hx, hg, Bind.bind, Except.bind] at h

/-- Writer-side counterpart to `expandOut`. Compute the root from the
first path before packing and prepend the clear vectors and u32 size.
The original root need not be written a second time. -/
def packOut (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (i : ℕ) (ordinary : List UInt8) : Except String (List UInt8) := do
  let d ← match outColumns g i with
    | some d => .ok d
    | none => .error "unexpected OUT-C retained group"
  let clear := match i with
    | 0 => 2 * g.g.maskVec * 16
    | 1 => (g.g.aGroups + 1) * g.g.blk.vec * 16
    | _ => (g.g.hGroups + 1) * g.g.blk.vec * 16
  let extent ← OutWire.jOutColumnsLimit d.count d.rows d.depth
  let (head, native) ← nativeTake clear ordinary
  if native.length ≠ extent then .error "native opening length" else
    let root ← nativeRoot H tag d native
    let compact ← pack H tag d root native
    if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      pure (head ++ leBytes 4 compact.length ++ compact)

set_option maxRecDepth 8192 in
theorem pack_canonical_repeat_fixture :
    pack fixtureHash fixtureTag ⟨3, 1, 2⟩ fixtureRoot fixtureNative = .ok fixtureProof := by
  rfl

private def conflictingRepeat : List UInt8 :=
  fixtureNative.take 232 ++ le64 3 ++ fixtureNative.drop 240

set_option maxRecDepth 8192 in
/-- The first occurrence is selected when writing the compact payload,
but the original third record is not silently replaced. -/
theorem pack_refuses_conflicting_repeat_fixture :
    pack fixtureHash fixtureTag ⟨3, 1, 2⟩ fixtureRoot conflictingRepeat =
      .error "native path or repeated column differs" := by
  rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises data := data = fixtureNative
  honestAccepts data := pack fixtureHash fixtureTag ⟨3, 1, 2⟩ fixtureRoot data = .ok fixtureProof ∧
    expand fixtureHash fixtureTag ⟨3, 1, 2⟩ fixtureRoot fixtureProof = .ok data

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fixtureNative, rfl, pack_canonical_repeat_fixture, expand_accepts_repeat_fixture⟩

/-! Successful public expansion is within the parser's native byte cap.
Count the bytes consumed by the actual reads. Deduplication cannot add
columns, and each traversed level reads at most a sibling per active
node. The proof does not change either writer or verifier. -/

private theorem frontierInsert_len (i : ℕ) (xs : List ℕ) :
    (insertPosition i xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [insertPosition]
  | cons x xs ih =>
    by_cases h : i < x
    · simp [insertPosition, h]
    · by_cases he : i = x
      · simp [insertPosition, he]
      · simp only [insertPosition, h, he, ↓reduceIte, List.length_cons]
        omega

private theorem frontierUnique_len (xs : List ℕ) : (sortedUnique xs).length ≤ xs.length := by
  have loop : ∀ (more acc : List ℕ),
      (more.foldl (fun acc i => insertPosition i acc) acc).length ≤ acc.length + more.length := by
    intro more
    induction more with
    | nil => intro acc; simp
    | cons x more ih =>
      intro acc
      have h1 := ih (insertPosition x acc)
      have h0 := frontierInsert_len x acc
      simp only [List.foldl_cons, List.length_cons]
      omega
  simpa [sortedUnique] using loop xs []

private theorem takeNative_len (k : ℕ) {bs b rest : List UInt8} (h : nativeTake k bs = .ok (b, rest)) :
    bs.length = rest.length + k := by
  unfold nativeTake at h
  cases hb : rdBytes k bs with
  | error e => simp [hb] at h
  | ok p =>
    obtain ⟨a, x⟩ := p
    simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨he, hk⟩ := rdBytes_ok hb
    simp [he, hk, Nat.add_comm]

private theorem digNative_len {bs rest : List UInt8} {d : Dig} (h : nativeDig bs = .ok (d, rest)) :
    bs.length = rest.length + 32 := by
  unfold nativeDig at h
  obtain ⟨b, mid, htake, hs⟩ := Rd.bnd_ok h
  cases hh : digOf? b with
  | none =>
    rw [hh] at hs
    exact absurd hs Rd.fail_ok
  | some x =>
    have h0 : Rd.ret x mid = .ok (d, rest) := by simpa [hh] using hs
    obtain ⟨_, hr⟩ := Rd.ret_ok h0
    subst rest
    exact takeNative_len 32 htake

private theorem posNative_len (D : Columns) {bs rest : List UInt8} {i : ℕ}
    (h : rdPosition D bs = .ok (i, rest)) : bs.length = rest.length + 8 := by
  unfold rdPosition at h
  obtain ⟨b, mid, ht, hi⟩ := Rd.bnd_ok h
  obtain ⟨u, afterGuard, hg, he⟩ := Rd.bnd_ok hi
  obtain ⟨_, hm⟩ := Rd.guard_ok hg
  obtain ⟨_, hr⟩ := Rd.ret_ok he
  rw [hr, hm]
  exact takeNative_len 8 ht

private theorem rdManyNative_len {A : Type} (r : Rd A) (k : ℕ)
    (hr : ∀ bs a rest, r bs = .ok (a, rest) → bs.length = rest.length + k) :
    ∀ (n : ℕ) (bs rest : List UInt8) (xs : List A), rdMany r n bs = .ok (xs, rest) →
      xs.length = n ∧ bs.length = rest.length + n * k
  | 0, bs, rest, xs, h => by
    obtain ⟨rfl, rfl⟩ := Rd.ret_ok h
    simp
  | n + 1, bs, rest, xs, h => by
    obtain ⟨a, mid, h0, h1⟩ := Rd.bnd_ok h
    obtain ⟨ys, ending, h2, h3⟩ := Rd.bnd_ok h1
    obtain ⟨hxs, hrest⟩ := Rd.ret_ok h3
    subst xs
    subst rest
    obtain ⟨hLen, hBytes⟩ := rdManyNative_len r k hr n mid ending ys h2
    refine ⟨by simp [hLen], ?_⟩
    rw [hr bs a mid h0, hBytes, Nat.succ_mul]
    omega

private theorem budgetFoldNative {A B : Type} (f : A → B → Except String A) (size : A → ℕ)
    (ok : A → Prop) (cost : ℕ)
    (hf : ∀ a b q, ok a → f a b = .ok q → ok q ∧ size a ≤ size q + cost) :
    ∀ (xs : List B) (a q : A), ok a → xs.foldlM f a = .ok q →
      ok q ∧ size a ≤ size q + xs.length * cost
  | [], a, q, hOk, h => by
    cases h
    exact ⟨hOk, by simp⟩
  | i :: xs, a, q, hOk, h => by
    simp only [List.foldlM_cons, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨mid, hm, hq⟩ := h
    obtain ⟨hmid, ha⟩ := hf a i mid hOk hm
    obtain ⟨hend, hb⟩ := budgetFoldNative f size ok cost hf xs mid q hmid hq
    refine ⟨hend, ?_⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

private theorem initialNative_len (H : HIn → Dig) (tag : MTag) (D : Columns) (sel : List ℕ)
    {bs rest : List UInt8} {rc : Records} {tree : Nodes}
    (h : readInitialLevel H tag D sel bs = .ok (rc, tree, rest)) :
    bs.length ≤ rest.length + sel.length * (8 * D.rows + 32) := by
  unfold readInitialLevel at h
  refine (budgetFoldNative _ (fun a : Records × Nodes × List UInt8 => a.2.2.length) (fun _ => True)
    (8 * D.rows + 32) ?_ sel _ _ trivial h).2
  intro a i q _ hstep
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hstep
  obtain ⟨⟨payload, tail⟩, ht, leaf, _, he⟩ := hstep
  cases he
  exact ⟨trivial, (takeNative_len _ ht).le⟩

private theorem parentNative_len (H : HIn → Dig) (tag : MTag) (level : ℕ)
    (a q : List ℕ × Nodes × List UInt8) (h : readParentLevel H tag level a = .ok q) :
    q.1.length ≤ a.1.length ∧ a.2.2.length ≤ q.2.2.length + a.1.length * 32 := by
  unfold readParentLevel at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨⟨full, tail⟩, hRead, parentsTree, _, hret⟩ := h
  cases hret
  have hPar := frontierUnique_len (a.1.map (fun i => i / 2))
  simp only [List.length_map] at hPar
  have hMissing : (missingSiblings a.1).length ≤ a.1.length := by simp [missingSiblings, List.length_filter_le]
  have hBytes := (budgetFoldNative _ (fun a : Nodes × List UInt8 => a.2.length) (fun _ => True)
    32 (fun a i q _ hstep => by
      simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hstep
      obtain ⟨⟨d, rest⟩, hd, he⟩ := hstep
      cases he
      exact ⟨trivial, (digNative_len hd).le⟩) (missingSiblings a.1) (a.2.1, a.2.2) (full, tail) trivial hRead).2
  exact ⟨hPar, hBytes.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 32 hMissing) tail.length)⟩

/-- On a successful `expand`, every byte is accounted for within the
native record count times record extent. This discharges the retained
header's cap for any successful writer pack. -/
theorem expand_within_native_extent (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig)
    (compact ordinary : List UInt8) (lim : ℕ)
    (hl : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (h : expand H tag D root compact = .ok ordinary) : compact.length ≤ lim := by
  unfold expand at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨_, _, ⟨positions, afterPos⟩, hPos, ⟨rc, tree, afterInitial⟩, hInitial,
    ⟨sel, terminal, ending⟩, hFold, actual, _, h⟩ := h
  split at h
  · cases h
  · rename_i hEnd
    have he : ending = [] := (show ending = [] ∧ actual = root by simpa [List.isEmpty_iff] using hEnd).1
    obtain ⟨hN, hBytes⟩ := rdManyNative_len (rdPosition D) 8 (fun _ _ _ h => posNative_len D h)
      D.count compact afterPos positions hPos
    have hu := (frontierUnique_len positions).trans hN.le
    have hi := initialNative_len H tag D (sortedUnique positions) hInitial
    have hi' := hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) afterInitial.length)
    have hp := (budgetFoldNative (fun a i => readParentLevel H tag i a) (fun a : List ℕ × Nodes × List UInt8 => a.2.2.length)
      (fun a => a.1.length ≤ D.count) (D.count * 32) (fun a i q ha hread => by
        obtain ⟨hn, hb⟩ := parentNative_len H tag i a q hread
        exact ⟨hn.trans ha, hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 32 ha) q.2.2.length)⟩)
      (List.range D.depth) (sortedUnique positions, tree, afterInitial) (sel, terminal, ending) hu hFold).2
    simp only [List.length_range, he, List.length_nil, zero_add] at hp
    have hLim : lim = D.count * (8 + (8 * D.rows + 32) + 32 * D.depth) := by
      unfold OutWire.jOutColumnsLimit at hl
      split at hl
      · cases hl
      · dsimp only at hl
        split at hl
        · cases hl
        · split at hl
          · cases hl
          · simpa only [Nat.mul_comm D.rows 8] using (Except.ok.inj hl).symm
    calc
      compact.length = afterPos.length + D.count * 8 := hBytes
      _ ≤ (afterInitial.length + D.count * (8 * D.rows + 32)) + D.count * 8 := Nat.add_le_add_right hi' _
      _ ≤ (D.depth * (D.count * 32) + D.count * (8 * D.rows + 32)) + D.count * 8 :=
        Nat.add_le_add_right (Nat.add_le_add_right hp _) _
      _ = lim := by
        rw [hLim]
        simp only [Nat.mul_add]
        ac_rfl

/-- The actual writer fits the verifier's cap, retaining the exact
bytes previously proved by `expand_of_pack`. -/
theorem pack_within_native_extent (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig)
    (native compact : List UInt8) (lim : ℕ)
    (hl : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim)
    (h : pack H tag D root native = .ok compact) : compact.length ≤ lim :=
  expand_within_native_extent H tag D root compact native lim hl (expand_of_pack H tag D root native compact h)

/-! ## Generic Monadic Hash `expandM` (Exact `Id` Equivalence, Homomorphism, and Query Bound) -/

private def payloadLeafM {m : Type → Type} [Monad m] (hashM : HIn → m Dig)
    (tag : MTag) (D : Columns) (payload : List UInt8) : m (Except String Dig) :=
  match (rdMany rdFp D.rows) payload with
  | .error e => pure (.error (if e = noncanonMsg then "noncanonical column word" else e))
  | .ok (_, rest) =>
    match nativeDig rest with
    | .error e => pure (.error e)
    | .ok (salt, ending) =>
      if ending.isEmpty then do
        let colDig ← hashM ⟨tag.col, payload.take (8 * D.rows)⟩
        let leaf ← hashM ⟨tag.leaf, colDig.toList ++ salt.toList⟩
        pure (.ok leaf)
      else
        pure (.error "invalid column payload extent")

private def readInitialGoM {m : Type → Type} [Monad m] (hashM : HIn → m Dig)
    (tag : MTag) (D : Columns) :
    List ℕ → Records × Nodes × List UInt8 → m (Except String (Records × Nodes × List UInt8))
  | [], acc => pure (.ok acc)
  | i :: restIdx, acc =>
    match nativeTake (8 * D.rows + 32) acc.2.2 with
    | .error e => pure (.error e)
    | .ok (payload, rest) => do
      let hRes ← payloadLeafM hashM tag D payload
      match hRes with
      | .error e => pure (.error e)
      | .ok h => readInitialGoM hashM tag D restIdx (acc.1.insert i payload, acc.2.1.insert (0, i) h, rest)

private def readParentsGoM {m : Type → Type} [Monad m] (hashM : HIn → m Dig)
    (tag : MTag) (level : ℕ) :
    List ℕ → Nodes → m (Except String Nodes)
  | [], tree => pure (.ok tree)
  | i :: restIdx, tree =>
    match node tree level (2 * i) with
    | .error e => pure (.error e)
    | .ok left =>
      match node tree level (2 * i + 1) with
      | .error e => pure (.error e)
      | .ok right => do
        let parent ← hashM ⟨tag.node, left.toList ++ right.toList⟩
        readParentsGoM hashM tag level restIdx (tree.insert (level + 1, i) parent)

private def readLevelsGoM {m : Type → Type} [Monad m] (hashM : HIn → m Dig)
    (tag : MTag) :
    List ℕ → List ℕ × Nodes × List UInt8 → m (Except String (List ℕ × Nodes × List UInt8))
  | [], acc => pure (.ok acc)
  | lvl :: lvls, acc =>
    match (missingSiblings acc.1).foldlM (fun a i => do
        let (d, raw) ← nativeDig a.2
        pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
    | .error e => pure (.error e)
    | .ok (full, rest) =>
      let parents := sortedUnique (acc.1.map (fun i => i / 2))
      do
        let nextRes ← readParentsGoM hashM tag lvl parents full
        match nextRes with
        | .error e => pure (.error e)
        | .ok next => readLevelsGoM hashM tag lvls (parents, next, rest)

/-- Monadic-hash retained-frontier expansion: identical to `expand` at `m := Id` (`expandM_id`),
and directly instantiable over `OC (QB L) Dig` for query-bounded oracle replay (`FirstOC`). -/
def expandM {m : Type → Type} [Monad m] (hashM : HIn → m Dig) (tag : MTag)
    (D : Columns) (root : Dig) (wire : List UInt8) : m (Except String (List UInt8)) :=
  match OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | .error e => pure (.error e)
  | .ok _ =>
    match rdMany (rdPosition D) D.count wire with
    | .error e => pure (.error e)
    | .ok (positions, rest) =>
      let selected := sortedUnique positions
      do
        let initRes ← readInitialGoM hashM tag D selected (∅, ∅, rest)
        match initRes with
        | .error e => pure (.error e)
        | .ok (records, tree, rest) => do
          let lvlRes ← readLevelsGoM hashM tag (List.range D.depth) (selected, tree, rest)
          match lvlRes with
          | .error e => pure (.error e)
          | .ok (_, tree, ending) =>
            match node tree D.depth 0 with
            | .error e => pure (.error e)
            | .ok actual =>
              if !ending.isEmpty || actual ≠ root then
                pure (.error "compact proof extent or commitment root differs")
              else
                match positions.mapM (readRestored D records tree) with
                | .error e => pure (.error e)
                | .ok restored => pure (.ok restored.flatten)

private theorem payloadLeafM_id (H : HIn → Dig) (tag : MTag) (D : Columns) (payload : List UInt8) :
    payloadLeafM (m := Id) H tag D payload = payloadLeaf H tag D payload := by
  unfold payloadLeafM payloadLeaf
  cases hr : rdMany rdFp D.rows payload with
  | error e => rfl
  | ok p =>
    rcases p with ⟨_, rest⟩
    dsimp only [Bind.bind, Except.bind]
    cases hd : nativeDig rest with
    | error e => rfl
    | ok q =>
      rcases q with ⟨salt, ending⟩
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, saltLeaf]

private theorem readInitialGoM_id (H : HIn → Dig) (tag : MTag) (D : Columns)
    (selected : List ℕ) (acc : Records × Nodes × List UInt8) :
    readInitialGoM (m := Id) H tag D selected acc =
      selected.foldlM (fun a i => do
        let (payload, rest) ← nativeTake (8 * D.rows + 32) a.2.2
        let h ← payloadLeaf H tag D payload
        pure (a.1.insert i payload, a.2.1.insert (0, i) h, rest)) acc := by
  induction selected generalizing acc with
  | nil => rfl
  | cons i restIdx ih =>
    simp only [readInitialGoM, List.foldlM_cons]
    cases ht : nativeTake (8 * D.rows + 32) acc.2.2 with
    | error e => rfl
    | ok pr =>
      rcases pr with ⟨payload, rest⟩
      dsimp only [Bind.bind, Id.run, Except.bind]
      rw [payloadLeafM_id]
      cases hl : payloadLeaf H tag D payload with
      | error e => rfl
      | ok h =>
        dsimp only [Pure.pure, Except.pure]
        exact ih _

private theorem readParentsGoM_id (H : HIn → Dig) (tag : MTag) (level : ℕ)
    (parents : List ℕ) (tree : Nodes) :
    readParentsGoM (m := Id) H tag level parents tree =
      parents.foldlM (fun t i => do
        let left ← node t level (2 * i)
        let right ← node t level (2 * i + 1)
        pure (t.insert (level + 1, i) (hashPair H tag left right))) tree := by
  induction parents generalizing tree with
  | nil => rfl
  | cons i restIdx ih =>
    simp only [readParentsGoM, List.foldlM_cons]
    cases hl : node tree level (2 * i) with
    | error e => rfl
    | ok left =>
      dsimp only [Bind.bind, Except.bind]
      cases hr : node tree level (2 * i + 1) with
      | error e => rfl
      | ok right =>
        dsimp only [Bind.bind, Id.run, Pure.pure, Except.pure, hashPair]
        exact ih _

private theorem readParentLevel_id (H : HIn → Dig) (tag : MTag) (lvl : ℕ)
    (acc : List ℕ × Nodes × List UInt8) :
    (match (missingSiblings acc.1).foldlM (fun a i => do
        let (d, raw) ← nativeDig a.2
        pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
      | .error e => .error e
      | .ok (full, rest) =>
        let parents := sortedUnique (acc.1.map (fun i => i / 2))
        match readParentsGoM (m := Id) H tag lvl parents full with
        | .error e => .error e
        | .ok next => .ok (parents, next, rest)) = readParentLevel H tag lvl acc := by
  unfold readParentLevel
  cases hm : (missingSiblings acc.1).foldlM (fun a i => do
      let (d, raw) ← nativeDig a.2
      pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
  | error e => rfl
  | ok pr =>
    rcases pr with ⟨full, rest⟩
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [readParentsGoM_id]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    split <;> rename_i heq <;> simp only [heq]

private theorem readLevelsGoM_id (H : HIn → Dig) (tag : MTag)
    (lvls : List ℕ) (acc : List ℕ × Nodes × List UInt8) :
    readLevelsGoM (m := Id) H tag lvls acc =
      lvls.foldlM (fun a level => readParentLevel H tag level a) acc := by
  induction lvls generalizing acc with
  | nil => rfl
  | cons lvl lvls ih =>
    simp only [readLevelsGoM, List.foldlM_cons]
    have hstep := readParentLevel_id H tag lvl acc
    cases hm : (missingSiblings acc.1).foldlM (fun a i => do
        let (d, raw) ← nativeDig a.2
        pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
    | error e =>
      rw [hm] at hstep
      dsimp only [Bind.bind, Id.run, Except.bind, Pure.pure, Except.pure] at hstep ⊢
      rw [← hstep]
    | ok pr =>
      rcases pr with ⟨full, rest⟩
      rw [hm] at hstep
      dsimp only [Bind.bind, Id.run, Except.bind, Pure.pure, Except.pure] at hstep ⊢
      cases hn : readParentsGoM (m := Id) H tag lvl (sortedUnique (acc.1.map (fun i => i / 2))) full with
      | error e =>
        rw [hn] at hstep
        dsimp only at hstep
        rw [← hstep]
      | ok next =>
        rw [hn] at hstep
        dsimp only at hstep
        rw [← hstep]
        exact ih _

/-- Exact identity between `expandM (m := Id) H` and `expand H` for every hash, geometry, root,
and wire input. -/
theorem expandM_id (H : HIn → Dig) (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    expandM (m := Id) H tag D root wire = expand H tag D root wire := by
  unfold expandM expand
  cases hlim : OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | error e => rfl
  | ok _ =>
    dsimp only [Bind.bind, Id.run, Except.bind, Pure.pure, Except.pure]
    cases hp : rdMany (rdPosition D) D.count wire with
    | error e => rfl
    | ok pr =>
      rcases pr with ⟨positions, rest⟩
      dsimp only [Bind.bind, Id.run, Except.bind, Pure.pure, Except.pure]
      have h1 : readInitialGoM (m := Id) H tag D (sortedUnique positions) (∅, ∅, rest) =
          readInitialLevel H tag D (sortedUnique positions) rest := readInitialGoM_id _ _ _ _ _
      rw [h1]
      cases readInitialLevel H tag D (sortedUnique positions) rest with
      | error e => rfl
      | ok res =>
        rcases res with ⟨records, tree, rest'⟩
        dsimp only [Bind.bind, Id.run, Except.bind, Pure.pure, Except.pure]
        rw [readLevelsGoM_id]
        cases (List.range D.depth).foldlM (fun a level => readParentLevel H tag level a)
            (sortedUnique positions, tree, rest') with
        | error e => rfl
        | ok res' =>
          rcases res' with ⟨_, tree', ending⟩
          dsimp only [Bind.bind, Id.run, Except.bind, Pure.pure, Except.pure]
          cases node tree' D.depth 0 with
          | error e => rfl
          | ok actual =>
            dsimp only [Bind.bind, Id.run, Except.bind, Pure.pure, Except.pure]
            cases (!ending.isEmpty || decide (actual ≠ root))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases positions.mapM (readRestored D records tree') <;> rfl
            · simp only [↓reduceIte]

private theorem payloadLeafM_hom {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    (φ : ∀ {α : Type}, m₁ α → m₂ α)
    (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m₁ α) (f : α → m₁ β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (hashM : HIn → m₁ Dig) (tag : MTag) (D : Columns) (payload : List UInt8) :
    φ (payloadLeafM hashM tag D payload) = payloadLeafM (fun q => φ (hashM q)) tag D payload := by
  unfold payloadLeafM
  cases rdMany rdFp D.rows payload with
  | error e => exact hpure _
  | ok p =>
    rcases p with ⟨_, rest⟩
    dsimp only
    cases nativeDig rest with
    | error e => exact hpure _
    | ok q =>
      rcases q with ⟨salt, ending⟩
      dsimp only
      cases ending.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpure _
      · simp only [↓reduceIte, hbind, hpure]

private theorem readInitialGoM_hom {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    (φ : ∀ {α : Type}, m₁ α → m₂ α)
    (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m₁ α) (f : α → m₁ β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (hashM : HIn → m₁ Dig) (tag : MTag) (D : Columns)
    (selected : List ℕ) (acc : Records × Nodes × List UInt8) :
    φ (readInitialGoM hashM tag D selected acc) =
      readInitialGoM (fun q => φ (hashM q)) tag D selected acc := by
  induction selected generalizing acc with
  | nil => exact hpure _
  | cons i restIdx ih =>
    unfold readInitialGoM
    cases nativeTake (8 * D.rows + 32) acc.2.2 with
    | error e => exact hpure _
    | ok pr =>
      rcases pr with ⟨payload, rest⟩
      rw [hbind, payloadLeafM_hom φ hpure hbind]
      congr 1
      funext hRes
      cases hRes with
      | error e => exact hpure _
      | ok h => exact ih _

private theorem readParentsGoM_hom {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    (φ : ∀ {α : Type}, m₁ α → m₂ α)
    (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m₁ α) (f : α → m₁ β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (hashM : HIn → m₁ Dig) (tag : MTag) (level : ℕ) (parents : List ℕ) (tree : Nodes) :
    φ (readParentsGoM hashM tag level parents tree) =
      readParentsGoM (fun q => φ (hashM q)) tag level parents tree := by
  induction parents generalizing tree with
  | nil => exact hpure _
  | cons i restIdx ih =>
    unfold readParentsGoM
    cases node tree level (2 * i) with
    | error e => exact hpure _
    | ok left =>
      cases node tree level (2 * i + 1) with
      | error e => exact hpure _
      | ok right =>
        rw [hbind]
        congr 1
        funext parent
        exact ih _

private theorem readLevelsGoM_hom {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    (φ : ∀ {α : Type}, m₁ α → m₂ α)
    (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m₁ α) (f : α → m₁ β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (hashM : HIn → m₁ Dig) (tag : MTag) (lvls : List ℕ) (acc : List ℕ × Nodes × List UInt8) :
    φ (readLevelsGoM hashM tag lvls acc) =
      readLevelsGoM (fun q => φ (hashM q)) tag lvls acc := by
  induction lvls generalizing acc with
  | nil => exact hpure _
  | cons lvl lvls ih =>
    unfold readLevelsGoM
    cases (missingSiblings acc.1).foldlM (fun a i => do
        let (d, raw) ← nativeDig a.2
        pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
    | error e => exact hpure _
    | ok pr =>
      rcases pr with ⟨full, rest⟩
      dsimp only
      rw [hbind, readParentsGoM_hom φ hpure hbind]
      congr 1
      funext nextRes
      cases nextRes with
      | error e => exact hpure _
      | ok next => exact ih _

/-- Monad-homomorphism law for `expandM`: evaluating an oracle computation against `G` commutes
with `expandM` directly (`φ := fun oc => oc.run G` yields `expand (liftH G)` in one line). -/
theorem expandM_hom {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    (φ : ∀ {α : Type}, m₁ α → m₂ α)
    (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m₁ α) (f : α → m₁ β), φ (x >>= f) = φ x >>= fun a => φ (f a))
    (hashM : HIn → m₁ Dig) (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    φ (expandM hashM tag D root wire) = expandM (fun q => φ (hashM q)) tag D root wire := by
  unfold expandM
  cases OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | error e => exact hpure _
  | ok _ =>
    cases rdMany (rdPosition D) D.count wire with
    | error e => exact hpure _
    | ok pr =>
      rcases pr with ⟨positions, rest⟩
      dsimp only
      rw [hbind, readInitialGoM_hom φ hpure hbind]
      congr 1
      funext initRes
      cases initRes with
      | error e => exact hpure _
      | ok res =>
        rcases res with ⟨records, tree, rest'⟩
        rw [hbind, readLevelsGoM_hom φ hpure hbind]
        congr 1
        funext lvlRes
        cases lvlRes with
        | error e => exact hpure _
        | ok res' =>
          rcases res' with ⟨_, tree', ending⟩
          dsimp only
          cases node tree' D.depth 0 with
          | error e => exact hpure _
          | ok actual =>
            dsimp only
            cases (!ending.isEmpty || decide (actual ≠ root))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases positions.mapM (readRestored D records tree') with
              | error e => exact hpure _
              | ok restored => exact hpure _
            · simp only [↓reduceIte]; exact hpure _

private theorem payloadLeafM_bd {m : Type → Type} [Monad m]
    (Bd : ∀ {α : Type}, m α → ℕ → Prop)
    (hpure : ∀ {α : Type} (a : α) (n : ℕ), Bd (pure a) n)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (n₁ n₂ : ℕ),
      Bd x n₁ → (∀ a, Bd (f a) n₂) → Bd (x >>= f) (n₁ + n₂))
    (hashM : HIn → m Dig) (hhash : ∀ q, Bd (hashM q) 1)
    (tag : MTag) (D : Columns) (payload : List UInt8) :
    Bd (payloadLeafM hashM tag D payload) 2 := by
  unfold payloadLeafM
  cases rdMany rdFp D.rows payload with
  | error e => exact hpure _ 2
  | ok p =>
    rcases p with ⟨_, rest⟩
    dsimp only
    cases nativeDig rest with
    | error e => exact hpure _ 2
    | ok q =>
      rcases q with ⟨salt, ending⟩
      dsimp only
      cases ending.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpure _ 2
      · simp only [↓reduceIte]
        refine hbind _ _ 1 1 (hhash _) (fun colDig => ?_)
        have h1 : 1 + 0 = 1 := rfl
        rw [← h1]
        exact hbind _ _ 1 0 (hhash _) (fun leaf => hpure _ 0)

private theorem readInitialGoM_bd {m : Type → Type} [Monad m]
    (Bd : ∀ {α : Type}, m α → ℕ → Prop)
    (hpure : ∀ {α : Type} (a : α) (n : ℕ), Bd (pure a) n)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (n₁ n₂ : ℕ),
      Bd x n₁ → (∀ a, Bd (f a) n₂) → Bd (x >>= f) (n₁ + n₂))
    (hashM : HIn → m Dig) (hhash : ∀ q, Bd (hashM q) 1)
    (tag : MTag) (D : Columns) (selected : List ℕ) (acc : Records × Nodes × List UInt8) :
    Bd (readInitialGoM hashM tag D selected acc) (2 * selected.length) := by
  induction selected generalizing acc with
  | nil => exact hpure _ 0
  | cons i restIdx ih =>
    unfold readInitialGoM
    cases nativeTake (8 * D.rows + 32) acc.2.2 with
    | error e => exact hpure _ _
    | ok pr =>
      rcases pr with ⟨payload, rest⟩
      have hlen : 2 + 2 * restIdx.length = 2 * (i :: restIdx).length := by
        simp only [List.length_cons]; omega
      rw [← hlen]
      refine hbind _ _ 2 (2 * restIdx.length)
        (payloadLeafM_bd Bd hpure hbind hashM hhash tag D payload) (fun hRes => ?_)
      cases hRes with
      | error e => exact hpure _ _
      | ok h => exact ih _

private theorem readParentsGoM_bd {m : Type → Type} [Monad m]
    (Bd : ∀ {α : Type}, m α → ℕ → Prop)
    (hpure : ∀ {α : Type} (a : α) (n : ℕ), Bd (pure a) n)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (n₁ n₂ : ℕ),
      Bd x n₁ → (∀ a, Bd (f a) n₂) → Bd (x >>= f) (n₁ + n₂))
    (hashM : HIn → m Dig) (hhash : ∀ q, Bd (hashM q) 1)
    (tag : MTag) (level : ℕ) (parents : List ℕ) (tree : Nodes) :
    Bd (readParentsGoM hashM tag level parents tree) parents.length := by
  induction parents generalizing tree with
  | nil => exact hpure _ 0
  | cons i restIdx ih =>
    unfold readParentsGoM
    cases node tree level (2 * i) with
    | error e => exact hpure _ _
    | ok left =>
      cases node tree level (2 * i + 1) with
      | error e => exact hpure _ _
      | ok right =>
        have hlen : 1 + restIdx.length = (i :: restIdx).length := by
          simp only [List.length_cons]; omega
        rw [← hlen]
        exact hbind _ _ 1 restIdx.length (hhash _) (fun parent => ih _)

private theorem readLevelsGoM_bd {m : Type → Type} [Monad m]
    (Bd : ∀ {α : Type}, m α → ℕ → Prop)
    (hpure : ∀ {α : Type} (a : α) (n : ℕ), Bd (pure a) n)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (n₁ n₂ : ℕ),
      Bd x n₁ → (∀ a, Bd (f a) n₂) → Bd (x >>= f) (n₁ + n₂))
    (hmono : ∀ {α : Type} (x : m α) {n₁ n₂ : ℕ}, n₁ ≤ n₂ → Bd x n₁ → Bd x n₂)
    (hashM : HIn → m Dig) (hhash : ∀ q, Bd (hashM q) 1)
    (tag : MTag) (cap : ℕ) (lvls : List ℕ) (acc : List ℕ × Nodes × List UInt8)
    (hcap : acc.1.length ≤ cap) :
    Bd (readLevelsGoM hashM tag lvls acc) (lvls.length * cap) := by
  induction lvls generalizing acc with
  | nil =>
    dsimp only [readLevelsGoM, List.length_nil]
    exact hpure _ _
  | cons lvl lvls ih =>
    unfold readLevelsGoM
    cases (missingSiblings acc.1).foldlM (fun a i => do
        let (d, raw) ← nativeDig a.2
        pure (a.1.insert (lvl, i) d, raw)) (acc.2.1, acc.2.2) with
    | error e => exact hpure _ _
    | ok pr =>
      rcases pr with ⟨full, rest⟩
      dsimp only
      let parents := sortedUnique (acc.1.map (fun i => i / 2))
      have hplen : parents.length ≤ cap :=
        (frontierUnique_len (acc.1.map (fun i => i / 2))).trans (by simpa [List.length_map] using hcap)
      have htot : parents.length + lvls.length * cap ≤ (lvl :: lvls).length * cap := by
        simp only [List.length_cons, Nat.add_mul, one_mul]; omega
      refine hmono _ htot ?_
      refine hbind _ _ parents.length (lvls.length * cap)
        (readParentsGoM_bd Bd hpure hbind hashM hhash tag lvl parents full) (fun nextRes => ?_)
      cases nextRes with
      | error e => exact hpure _ _
      | ok next => exact ih (parents, next, rest) hplen

/-- Generic monadic query bound for `expandM`: at most `(2 + D.depth) * D.count` hash queries on
every execution path (2 leaf hashes per distinct opened column + 1 parent hash per tree level
per distinct opened column). -/
theorem expandM_bd {m : Type → Type} [Monad m]
    (Bd : ∀ {α : Type}, m α → ℕ → Prop)
    (hpure : ∀ {α : Type} (a : α) (n : ℕ), Bd (pure a) n)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (n₁ n₂ : ℕ),
      Bd x n₁ → (∀ a, Bd (f a) n₂) → Bd (x >>= f) (n₁ + n₂))
    (hmono : ∀ {α : Type} (x : m α) {n₁ n₂ : ℕ}, n₁ ≤ n₂ → Bd x n₁ → Bd x n₂)
    (hashM : HIn → m Dig) (hhash : ∀ q, Bd (hashM q) 1)
    (tag : MTag) (D : Columns) (root : Dig) (wire : List UInt8) :
    Bd (expandM hashM tag D root wire) ((2 + D.depth) * D.count) := by
  unfold expandM
  cases OutWire.jOutColumnsLimit D.count D.rows D.depth with
  | error e => exact hpure _ _
  | ok _ =>
    cases hp : rdMany (rdPosition D) D.count wire with
    | error e => exact hpure _ _
    | ok pr =>
      rcases pr with ⟨positions, rest⟩
      dsimp only
      have hposLen : positions.length = D.count :=
        (rdManyNative_len (rdPosition D) 8 (fun _ _ _ h => posNative_len D h) D.count wire rest positions hp).1
      have hselLen : (sortedUnique positions).length ≤ D.count :=
        (frontierUnique_len positions).trans hposLen.le
      have htot : 2 * (sortedUnique positions).length + D.depth * D.count ≤ (2 + D.depth) * D.count := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hselLen) _
      refine hmono _ htot ?_
      refine hbind _ _ (2 * (sortedUnique positions).length) (D.depth * D.count)
        (readInitialGoM_bd Bd hpure hbind hashM hhash tag D (sortedUnique positions) (∅, ∅, rest))
        (fun initRes => ?_)
      cases initRes with
      | error e => exact hpure _ _
      | ok res =>
        rcases res with ⟨records, tree, rest'⟩
        have hrg : (List.range D.depth).length * D.count + 0 = D.depth * D.count := by
          simp only [List.length_range, add_zero]
        rw [← hrg]
        refine hbind _ _ ((List.range D.depth).length * D.count) 0
          (readLevelsGoM_bd Bd hpure hbind hmono hashM hhash tag D.count (List.range D.depth)
            (sortedUnique positions, tree, rest') hselLen)
          (fun lvlRes => ?_)
        cases lvlRes with
        | error e => exact hpure _ 0
        | ok res' =>
          rcases res' with ⟨_, tree', ending⟩
          dsimp only
          cases node tree' D.depth 0 with
          | error e => exact hpure _ 0
          | ok actual =>
            dsimp only
            cases (!ending.isEmpty || decide (actual ≠ root))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases positions.mapM (readRestored D records tree') with
              | error e => exact hpure _ 0
              | ok restored => exact hpure _ 0
            · simp only [↓reduceIte]; exact hpure _ 0

/-! ## Parametric `packOut` / `expandOut` roundtrip (append-only) -/

private theorem nativeTake_enc (bs rest : List UInt8) (n : ℕ) (h : bs.length = n) :
    nativeTake n (bs ++ rest) = .ok (bs, rest) := by
  unfold nativeTake
  rw [rdBytes_enc bs rest n h]

private theorem nativeDig_enc (d : Dig) (rest : List UInt8) :
    nativeDig (d.toList ++ rest) = .ok (d, rest) := by
  unfold nativeDig
  rw [Rd.bnd_of_ok (nativeTake_enc d.toList rest 32 d.2)]
  simp [digOf?_toList, Rd.ret]

private theorem colBytes_eq_flatMap (col : List Fp) :
    colBytes col = col.flatMap Fp.toBytes := by
  induction col with
  | nil => rfl
  | cons x xs _ => simp [colBytes, Fp.toBytes]

private theorem flatMap_toBytes_len (col : List Fp) :
    (col.flatMap Fp.toBytes).length = 8 * col.length := by
  rw [← colBytes_eq_flatMap, colBytes_length]

private theorem rdPosition_enc (D : Columns) (j : ℕ) (hj : j < 2 ^ D.depth)
    (hd : 2 ^ D.depth ≤ 2 ^ 64) (rest : List UInt8) :
    rdPosition D (le64 (UInt64.ofNat j) ++ rest) = .ok (j, rest) := by
  have hj64 : j < 2 ^ 64 := lt_of_lt_of_le hj hd
  have hlen : (le64 (UInt64.ofNat j)).length = 8 := le64_length _
  have hval : leNat (le64 (UInt64.ofNat j)) = j := by
    rw [leNat_le64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj64]
  unfold rdPosition
  rw [Rd.bnd_of_ok (nativeTake_enc _ rest 8 hlen), hval,
    Rd.bnd_of_ok (Rd.guard_enc (c := 2 ^ D.depth ≤ j) _ (Nat.not_le.mpr hj))]
  rfl

private theorem payloadLeaf_enc (H : HIn → Dig) (tag : MTag) (D : Columns)
    (c : Column) (hcan : ColCanon c) (hrows : c.col.length = D.rows) :
    payloadLeaf H tag D (c.col.flatMap Fp.toBytes ++ c.salt.toList) =
      .ok (saltLeaf H tag (colDigest H tag c.col) c.salt) := by
  have hmany : rdMany rdFp D.rows (c.col.flatMap Fp.toBytes ++ c.salt.toList) =
      .ok (c.col, c.salt.toList) := by
    have h := rdMany_enc (r := rdFp) (enc := Fp.toBytes) (P := Fp.Canon)
      (fun x r hx => rdFp_enc x hx r) c.col c.salt.toList (fun x hx => hcan x hx)
    simpa [hrows] using h
  have hsalt : nativeDig c.salt.toList = .ok (c.salt, []) := by
    simpa using nativeDig_enc c.salt []
  have htake : (c.col.flatMap Fp.toBytes ++ c.salt.toList).take (8 * D.rows) = colBytes c.col := by
    rw [← hrows, ← flatMap_toBytes_len c.col, List.take_left, colBytes_eq_flatMap]
  unfold payloadLeaf
  simp only [hmany, hsalt, Bind.bind, Except.bind, List.isEmpty_nil, ↓reduceIte, htake,
    pure, Except.pure, colDigest]

private theorem nativeRoot_encColumn (H : HIn → Dig) (tag : MTag) (D : Columns)
    (c : Column) (hcan : ColCanon c) (hj : c.j < 2 ^ D.depth) (hd : 2 ^ D.depth ≤ 2 ^ 64)
    (hrows : c.col.length = D.rows) (hpath : c.path.length = D.depth) (rest : List UInt8) :
    nativeRoot H tag D (encColumn c ++ rest) =
      .ok (foldPath H tag (saltLeaf H tag (colDigest H tag c.col) c.salt) c.j c.path) := by
  have hpayLen : (c.col.flatMap Fp.toBytes ++ c.salt.toList).length = 8 * D.rows + 32 := by
    rw [List.length_append, flatMap_toBytes_len, hrows]
    exact congrArg (8 * D.rows + ·) c.salt.2
  have hpathRd : rdMany nativeDig D.depth (c.path.flatMap (fun d => d.toList) ++ rest) =
      .ok (c.path, rest) := by
    have h := rdMany_enc (r := nativeDig) (enc := fun d : Dig => d.toList) (P := fun _ => True)
      (fun d r _ => nativeDig_enc d r) c.path rest (fun _ _ => trivial)
    simpa [hpath] using h
  have hrec : rdRecord D (encColumn c ++ rest) =
      .ok ((c.j, c.col.flatMap Fp.toBytes ++ c.salt.toList, c.path), rest) := by
    have heq : encColumn c ++ rest =
        le64 (UInt64.ofNat c.j) ++ ((c.col.flatMap Fp.toBytes ++ c.salt.toList) ++
          (c.path.flatMap (fun d => d.toList) ++ rest)) := by
      simp [encColumn, List.append_assoc]
    rw [heq]
    unfold rdRecord
    rw [Rd.bnd_of_ok (rdPosition_enc D c.j hj hd _),
      Rd.bnd_of_ok (nativeTake_enc _ _ (8 * D.rows + 32) hpayLen),
      Rd.bnd_of_ok hpathRd]
    rfl
  unfold nativeRoot
  simp only [hrec, payloadLeaf_enc H tag D c hcan hrows, Bind.bind, Except.bind, pure, Except.pure]

private theorem rdU32_leBytes (n : ℕ) (hn : n < 2 ^ 32) (rest : List UInt8) :
    ZK60.J.Blk.rdU32 (leBytes 4 n ++ rest) = .ok (n, rest) := by
  unfold ZK60.J.Blk.rdU32
  rw [Rd.bnd_of_ok (rdBytes_enc (leBytes 4 n) rest 4 (leBytes_length 4 n)),
    leNat_leBytes, Nat.mod_eq_of_lt (by simpa using hn)]
  rfl

private theorem jOutColumnsLimit_depth (count rows depth lim : ℕ)
    (h : OutWire.jOutColumnsLimit count rows depth = .ok lim) : 2 ^ depth ≤ 2 ^ 64 := by
  unfold OutWire.jOutColumnsLimit at h
  split_ifs at h with h1
  have hle : depth ≤ 30 := by omega
  calc 2 ^ depth ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hle
    _ ≤ 2 ^ 64 := by decide

/-- Clear-vector byte count for OUT-C retained opening group `i`. -/
def outClearLen (g : StageGeom) (i : ℕ) : ℕ :=
  match i with
  | 0 => 2 * g.g.maskVec * 16
  | 1 => (g.g.aGroups + 1) * g.g.blk.vec * 16
  | _ => (g.g.hGroups + 1) * g.g.blk.vec * 16

/-- Parametric roundtrip for one OUT-C retained opening group (`i ∈ {0, 1, 2}`):
if `packOut` succeeds on `clearBytes ++ (encColumn c ++ restCols)` where `c` is a canonical
shaped column whose Merkle path folds to `root`, then `jOutRetainedRead` with `expandOut`
under `root` restores the exact ordinary bytes for every trailing suffix. -/
theorem packOut_restores (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ)
    (d : Columns) (hd : outColumns g i = some d)
    (clearBytes restCols compact : List UInt8) (c : Column) (root : Dig)
    (hclr : clearBytes.length = outClearLen g i)
    (hcan : ColCanon c) (hj : c.j < 2 ^ d.depth) (hrows : c.col.length = d.rows)
    (hpath : c.path.length = d.depth)
    (hroot : foldPath H tag (saltLeaf H tag (colDigest H tag c.col) c.salt) c.j c.path = root)
    (hp : packOut H tag g i (clearBytes ++ (encColumn c ++ restCols)) = .ok compact) :
    ∀ suffix, OutWire.jOutRetainedRead g (expandOut H tag g) i root.toList (compact ++ suffix) =
      .ok (clearBytes ++ (encColumn c ++ restCols), suffix) := by
  intro suffix
  unfold packOut at hp
  rw [hd] at hp
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
  obtain ⟨d', h1, extent, hext, ⟨head, native⟩, htake, hp⟩ := hp
  have hdEq : d = d' := Except.ok.inj h1
  subst hdEq
  have htake' : nativeTake (outClearLen g i) (clearBytes ++ (encColumn c ++ restCols)) =
      .ok (clearBytes, encColumn c ++ restCols) :=
    nativeTake_enc clearBytes (encColumn c ++ restCols) (outClearLen g i) hclr
  change nativeTake (outClearLen g i) (clearBytes ++ (encColumn c ++ restCols)) = .ok (head, native) at htake
  rw [htake'] at htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj htake)
  split at hp
  · cases hp
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
    obtain ⟨r0, hr0, packed, hpack, hp⟩ := hp
    split at hp
    · cases hp
    · rename_i h32
      have hcompact : compact = clearBytes ++ leBytes 4 packed.length ++ packed := by
        simpa [pure, Except.pure] using (Except.ok.inj hp).symm
      have hd64 := jOutColumnsLimit_depth d.count d.rows d.depth extent hext
      have hr0' := nativeRoot_encColumn H tag d c hcan hj hd64 hrows hpath restCols
      rw [hr0', hroot] at hr0
      have hrEq : root = r0 := Except.ok.inj hr0
      subst hrEq
      have hcap := pack_within_native_extent H tag d root (encColumn c ++ restCols) packed extent hext hpack
      have hexp := expand_of_pack H tag d root (encColumn c ++ restCols) packed hpack
      have hlt32 : packed.length < 2 ^ 32 := Nat.lt_of_not_ge h32
      have hmatch : i = 0 ∨ i = 1 ∨ i = 2 := by
        cases i with
        | zero => exact Or.inl rfl
        | succ n =>
          cases n with
          | zero => exact Or.inr (Or.inl rfl)
          | succ m =>
            cases m with
            | zero => exact Or.inr (Or.inr rfl)
            | succ _ => simp [outColumns] at hd
      rw [hcompact]
      simp only [List.append_assoc]
      rcases hmatch with rfl | rfl | rfl
      · simp only [outColumns, Option.some.injEq] at hd
        subst hd
        simp only [outClearLen] at hclr
        simp only [OutWire.jOutRetainedRead, ZK60.J.Blk.rdRestore, hext]
        rw [Rd.bnd_of_ok (rdBytes_enc clearBytes _ _ hclr),
          Rd.bnd_of_ok (rdU32_leBytes packed.length hlt32 _),
          Rd.bnd_of_ok (Rd.guard_enc (c := extent < packed.length) _ (Nat.not_lt.mpr hcap)),
          Rd.bnd_of_ok (rdBytes_enc packed suffix _ rfl)]
        simp [expandOut, outColumns, digOf?_toList, hexp, Bind.bind, Except.bind]
      · simp only [outColumns, Option.some.injEq] at hd
        subst hd
        simp only [outClearLen] at hclr
        simp only [OutWire.jOutRetainedRead, ZK60.J.Blk.rdRestore, hext]
        rw [Rd.bnd_of_ok (rdBytes_enc clearBytes _ _ hclr),
          Rd.bnd_of_ok (rdU32_leBytes packed.length hlt32 _),
          Rd.bnd_of_ok (Rd.guard_enc (c := extent < packed.length) _ (Nat.not_lt.mpr hcap)),
          Rd.bnd_of_ok (rdBytes_enc packed suffix _ rfl)]
        simp [expandOut, outColumns, digOf?_toList, hexp, Bind.bind, Except.bind]
      · simp only [outColumns, Option.some.injEq] at hd
        subst hd
        simp only [outClearLen] at hclr
        simp only [OutWire.jOutRetainedRead, ZK60.J.Blk.rdRestore, hext]
        rw [Rd.bnd_of_ok (rdBytes_enc clearBytes _ _ hclr),
          Rd.bnd_of_ok (rdU32_leBytes packed.length hlt32 _),
          Rd.bnd_of_ok (Rd.guard_enc (c := extent < packed.length) _ (Nat.not_lt.mpr hcap)),
          Rd.bnd_of_ok (rdBytes_enc packed suffix _ rfl)]
        simp [expandOut, outColumns, digOf?_toList, hexp, Bind.bind, Except.bind]

end ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
