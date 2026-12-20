import CpuMerkleAuthenticate.Bytes

set_option maxHeartbeats 100000
set_option Elab.async false

namespace CpuMerkleAuthenticate

open Aeneas Aeneas.Std Result ControlFlow cpu_merkle_authenticate
open D102.TranscriptBridge (toExecBytes toExecFp)
open ZK60.Exec (Dig HIn MTag P64 colBytes saltedColLeaf foldPath verifyPath verifyColumnSalted)
open ZK60.B6b.TowerExec (Col Shp Role)
open ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted (authenticateSalted)

private theorem fold_loop {Backend : Type} {impl : MerkleHash Backend} {backend : Backend}
    {H : HIn → Dig} (hashLaw : HashAgrees impl backend H) (tag : MTag)
    (nodeKey : Option RustDigest) (node : tag.node = nodeKey.map toExecDig)
    (path : Slice RustDigest) (remaining : Nat) :
    ∀ (position : Std.Usize) (current : RustDigest) (j : Std.Usize),
      j.val + remaining = path.length →
      ∃ out, fold_path_loop impl backend nodeKey position current path j = ok out ∧
        toExecDig out = foldPath H tag (toExecDig current) position.val
          ((path.val.drop j.val).map toExecDig) := by
  induction remaining with
  | zero =>
    intro position current j size
    have atEnd : ¬ j < Slice.len path := by change ¬ j.val < path.length; omega
    have dropped : path.val.drop j.val = [] := List.drop_eq_nil_of_le (by simpa using size.ge)
    refine ⟨current, ?_, by simp [dropped, foldPath]⟩
    unfold fold_path_loop
    rw [loop]
    simp [fold_path_loop.body, atEnd]
  | succ remaining ih =>
    intro position current j size
    have hasNext : j < Slice.len path := by change j.val < path.length; omega
    have bound : j.val < path.length := hasNext
    obtain ⟨sibling, runSibling, siblingVal⟩ := spec_success (Slice.index_usize_spec path j bound)
    obtain ⟨bit, runBit, bitVal⟩ := spec_success
      (Usize.rem_spec position (y := 2#usize) (by decide))
    have parity : position.val &&& 1 = bit.val := by
      change bit.val = position.val % 2 at bitVal
      rw [Nat.and_one_is_mod, bitVal]
    have first : bit = 0#usize ↔ position.val &&& 1 = 0 := by
      rw [parity]
      constructor
      · intro h; rw [h]; rfl
      · intro h; scalar_tac
    let left := if bit = 0#usize then current else sibling
    let right := if bit = 0#usize then sibling else current
    obtain ⟨parent, runHash, parentVal⟩ := hash_parent_refines hashLaw nodeKey left right
    have digestModel : toExecDig parent =
        if position.val &&& 1 = 0 then ZK60.Exec.hashPair H tag (toExecDig current) (toExecDig sibling)
        else ZK60.Exec.hashPair H tag (toExecDig sibling) (toExecDig current) := by
      by_cases h : bit = 0#usize
      · simp [parentVal, left, right, h, first.mp h, ZK60.Exec.hashPair, node]
      · have notEven : position.val % 2 ≠ 0 := by
          rw [← Nat.and_one_is_mod]
          exact fun he => h (first.mpr he)
        simp [parentVal, left, right, h, notEven, ZK60.Exec.hashPair, node]
    obtain ⟨positionNext, runPosition, positionNextVal⟩ :=
      UScalar.div_spec position (y := 2#usize) (by decide)
    have shifted : positionNext.val = position.val >>> 1 := by
      change positionNext.val = position.val / 2 at positionNextVal
      simpa [Nat.shiftRight_eq_div_pow] using positionNextVal
    have limit : path.length ≤ Usize.max := path.length_ineq
    have nextFit : j.val + (1#usize).val ≤ Usize.max := by change j.val + 1 ≤ Usize.max; omega
    obtain ⟨next, runNext, nextVal⟩ := spec_success (Usize.add_spec nextFit)
    change next.val = j.val + 1 at nextVal
    obtain ⟨out, runRest, outVal⟩ := ih positionNext parent next (by omega)
    have chooseHash : (if bit = 0#usize then hash_parent impl backend nodeKey current sibling
        else hash_parent impl backend nodeKey sibling current) = ok parent := by
      by_cases h : bit = 0#usize <;> simpa [left, right, h] using runHash
    have runBody : fold_path_loop.body impl backend nodeKey path position current j =
        ok (cont (positionNext, parent, next)) := by
      simp [fold_path_loop.body, hasNext, runSibling, runBit, chooseHash, runPosition, runNext]
    refine ⟨out, ?_, ?_⟩
    · unfold fold_path_loop
      rw [loop]
      simp only [runBody, bind_ok]
      exact runRest
    · rw [outVal, nextVal, digestModel, shifted, List.drop_eq_getElem_cons bound, ← siblingVal,
        List.map_cons, foldPath]

theorem fold_path_refines {Backend : Type} {impl : MerkleHash Backend} {backend : Backend}
    {H : HIn → Dig} (hashLaw : HashAgrees impl backend H) (tag : MTag)
    (nodeKey : Option RustDigest) (node : tag.node = nodeKey.map toExecDig)
    (path : Slice RustDigest) (position : Std.Usize) (leaf : RustDigest) :
    ∃ out, fold_path impl backend nodeKey position leaf path = ok out ∧
      toExecDig out = foldPath H tag (toExecDig leaf) position.val (path.val.map toExecDig) := by
  obtain ⟨out, run, view⟩ := fold_loop hashLaw tag nodeKey node path path.length position leaf 0#usize
    (by simp)
  exact ⟨out, run, by simpa using view⟩

private theorem equal_byte_lists (a b : List Std.U8) (len : a.length = b.length) :
    List.allM (fun pair : Std.U8 × Std.U8 => ok (decide (pair.1.val = pair.2.val)))
      (List.zip a b) = ok (decide (a = b)) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp at len
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have tailLen : xs.length = ys.length := by simpa using len
      by_cases same : x = y
      · subst y
        simp [ih ys tailLen]
      · have distinct : x.val ≠ y.val := by
          intro h
          apply same
          scalar_tac
        simp [same, distinct, pure]

private theorem digest_ne (a b : RustDigest) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b =
      ok (decide (toExecDig a ≠ toExecDig b)) := by
  have valLen : a.val.length = b.val.length := by rw [a.property, b.property]
  have sameLen : a.length = b.length := valLen
  have valEq : a.val = b.val ↔ toExecDig a = toExecDig b := by
    constructor
    · intro h; exact congrArg toExecDig (Aeneas.Std.Array.ext a b h)
    · intro h
      have native : a = b := by simpa using congrArg ofExecDig h
      exact congrArg (fun x : RustDigest => x.val) native
  simp [core.array.equality.PartialEqArray.ne, core.array.equality.PartialEqArray.eq,
    sameLen,
    equal_byte_lists a.val b.val valLen, valEq]

private abbrev CheckResult := core.result.Result Unit Rejection

/-- Preserve the Rust result categories and the order of its pre-hash checks. -/
def modelOutcome (H : HIn → Dig) (tag : MTag) (domain lanes depth : Nat)
    (root : Dig) (position : Nat) (column : Col) : CheckResult :=
  if position ≥ domain ∨ column.words.length ≠ lanes ∨ column.path.length ≠ depth then
    .Err .Geometry
  else if !(column.words.all (fun w => decide (w.v.toNat < P64.toNat))) then
    .Err .NonCanonical
  else if tag.leaf.isNone then
    .Err .Geometry
  else if verifyPath H tag root position (saltedColLeaf H tag column.salt column.words) column.path then
    .Ok ()
  else
    .Err .Authentication

def modelColumn (words : Slice Std.U64) (salt : RustDigest) (path : Slice RustDigest) : Col :=
  ⟨words.val.map toExecFp, toExecDig salt, path.val.map toExecDig⟩

private theorem slice_count_eq {α : Type} (s : Slice α) (expected : Std.Usize) :
    Slice.len s = expected ↔ s.length = expected.val := by
  constructor
  · intro h
    simpa using congrArg UScalar.val h
  · intro h
    have values : (Slice.len s).val = expected.val := by simpa using h
    scalar_tac

theorem proposed_authenticate_result {Backend : Type} {impl : MerkleHash Backend} {backend : Backend}
    {H : HIn → Dig} (hashLaw : HashAgrees impl backend H)
    (tag : MTag) (domain lanes depth : Std.Usize) (leafKey nodeKey : Option RustDigest)
    (leaf : tag.leaf = leafKey.map toExecDig) (node : tag.node = nodeKey.map toExecDig)
    (root : RustDigest) (position : Std.Usize) (words : Slice Std.U64) (salt : RustDigest)
    (path : Slice RustDigest) (fits : 32 + 8 * words.length ≤ Usize.max) :
    proposed_authenticate impl backend domain lanes depth leafKey nodeKey root position words salt path =
      ok (modelOutcome H tag domain.val lanes.val depth.val (toExecDig root) position.val
        (modelColumn words salt path)) := by
  have wordCount : Slice.len words = lanes ↔ words.length = lanes.val := slice_count_eq words lanes
  have pathCount : Slice.len path = depth ↔ path.length = depth.val := slice_count_eq path depth
  by_cases pos : domain.val ≤ position.val
  · simp [proposed_authenticate, modelOutcome, modelColumn, pos]
  · by_cases nwords : words.length = lanes.val
    swap
    · simp [proposed_authenticate, modelOutcome, modelColumn, pos, wordCount, nwords]
    by_cases npath : path.length = depth.val
    swap
    · simp [proposed_authenticate, modelOutcome, modelColumn, pos, wordCount, nwords, pathCount, npath]
    by_cases valid : (words.val.map toExecFp).all (fun w => decide (w.v.toNat < P64.toNat)) = true
    swap
    · simp [proposed_authenticate, modelOutcome, modelColumn, pos, wordCount, nwords, pathCount,
        npath, canonical_refines, valid]
    cases leafKey with
    | none =>
      simp [proposed_authenticate, modelOutcome, modelColumn, pos, wordCount, nwords, pathCount,
        npath, canonical_refines, valid, leaf]
    | some key =>
      obtain ⟨payload, runPayload, payloadVal⟩ := leaf_payload_refines salt words fits
      obtain ⟨leafDigest, runLeaf, leafVal⟩ := hashLaw (some key) payload.deref
      obtain ⟨digest, runPath, digestVal⟩ :=
        fold_path_refines hashLaw tag nodeKey node path position leafDigest
      have leafModel : toExecDig leafDigest = saltedColLeaf H tag (toExecDig salt)
          (words.val.map toExecFp) := by
        rw [leafVal]
        simp [saltedColLeaf, leaf, alloc.vec.Vec.deref, payloadVal]
      have equalsRoot :
          (toExecDig digest = toExecDig root) ↔
            verifyPath H tag (toExecDig root) position.val
              (saltedColLeaf H tag (toExecDig salt) (words.val.map toExecFp))
              (path.val.map toExecDig) = true := by
        rw [digestVal, leafModel]
        simp [verifyPath]
      by_cases rootOk : toExecDig digest = toExecDig root
      · simp [proposed_authenticate, modelOutcome, modelColumn, pos, wordCount, nwords, pathCount,
          npath, canonical_refines, valid, leaf, runPayload, runLeaf, runPath,
          digest_ne, rootOk, equalsRoot.mp rootOk]
      · have rejects : verifyPath H tag (toExecDig root) position.val
            (saltedColLeaf H tag (toExecDig salt) (words.val.map toExecFp))
            (path.val.map toExecDig) = false := by
          cases h : verifyPath H tag (toExecDig root) position.val
              (saltedColLeaf H tag (toExecDig salt) (words.val.map toExecFp))
              (path.val.map toExecDig)
          · rfl
          · exact False.elim (rootOk (equalsRoot.mpr h))
        simp [proposed_authenticate, modelOutcome, modelColumn, pos, wordCount, nwords, pathCount,
          npath, canonical_refines, valid, leaf, runPayload, runLeaf, runPath, digest_ne, rootOk, rejects]

private theorem model_success (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (root : Dig) (position : Nat) (col : Col) (key : Dig) (leaf : (tags s.role).leaf = some key) :
    modelOutcome H (tags s.role) s.domain s.lanes s.codeLog root position col = .Ok () ↔
      authenticateSalted H tags s root position col = true := by
  by_cases hd : s.domain ≤ position
  · simp [modelOutcome, authenticateSalted, hd]
  · have inside : position < s.domain := Nat.lt_of_not_ge hd
    by_cases hl : col.words.length = s.lanes
    · by_cases hp : col.path.length = s.codeLog
      · by_cases hc : col.words.all (fun w => decide (w.v.toNat < P64.toNat)) = true
        · simp [modelOutcome, authenticateSalted, verifyColumnSalted, hd, inside, hl, hp, hc, leaf]
        · simp [modelOutcome, authenticateSalted, hd, inside, hl, hp, hc]
      · simp [modelOutcome, authenticateSalted, hd, inside, hl, hp]
    · simp [modelOutcome, authenticateSalted, hd, inside, hl]

/-- The J v2 branch called for both BASE roles agrees with the existing Lean
    salted-column authenticator. Geometry and role keys come from the verifier. -/
theorem proposed_authenticate_refines {Backend : Type} {impl : MerkleHash Backend} {backend : Backend}
    {H : HIn → Dig} (hashLaw : HashAgrees impl backend H) (tags : Role → MTag)
    (s : Shp) (domain lanes depth : Std.Usize) (leafKey : RustDigest) (nodeKey : Option RustDigest)
    (dom : domain.val = s.domain) (rows : lanes.val = s.lanes) (log : depth.val = s.codeLog)
    (leaf : (tags s.role).leaf = some (toExecDig leafKey))
    (node : (tags s.role).node = nodeKey.map toExecDig)
    (root : RustDigest) (position : Std.Usize) (words : Slice Std.U64) (salt : RustDigest)
    (path : Slice RustDigest) (fits : 32 + 8 * words.length ≤ Usize.max) :
    ∃ result,
      proposed_authenticate impl backend domain lanes depth (some leafKey) nodeKey root position words salt path =
        ok result ∧
      (result = .Ok () ↔ authenticateSalted H tags s (toExecDig root) position.val (modelColumn words salt path) = true) := by
  let tag := tags s.role
  let col := modelColumn words salt path
  refine ⟨modelOutcome H tag domain.val lanes.val depth.val (toExecDig root) position.val col,
    proposed_authenticate_result hashLaw tag domain lanes depth (some leafKey) nodeKey leaf node
      root position words salt path fits, ?_⟩
  rw [dom, rows, log]
  exact model_success H tags s (toExecDig root) position.val col (toExecDig leafKey) leaf

#print axioms proposed_authenticate_result
#print axioms proposed_authenticate_refines

end CpuMerkleAuthenticate
