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

end ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
