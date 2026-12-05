/-
Honest B6b source/switch commitments. The packed witness, U coefficients,
RS pads and salts are distinct inputs. Physical lanes follow the installed
shape. Radix-two coset evaluation is checked on a nonzero fixture against
the existing point evaluator; no general fast/slow equivalence is assumed.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ProverFold
import ZK60Formal.ExecMerkle

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ProverCommit

open ZK60.Exec ZK60.B6b.TowerExec

private def vget (xs : Array Fp) (i : ℕ) : Fp := xs[i]?.getD Fp.zero

/-- Natural-order radix-two evaluations of polynomial coefficients.
The stage root is squared in the even/odd recursive calls. -/
def evalRadix : ℕ → Fp → Array Fp → Array Fp
  | 0, _, xs => #[vget xs 0]
  | l + 1, w, xs =>
    let half := List.range (2 ^ l)
    let lft := evalRadix l (w.mul w) (half.map (fun i => vget xs (2 * i))).toArray
    let rgt := evalRadix l (w.mul w) (half.map (fun i => vget xs (2 * i + 1))).toArray
    let (_, terms) := half.foldl (fun (p, acc) i =>
      (p.mul w, acc.push ((vget rgt i).mul p))) (Fp.one, (#[] : Array Fp))
    ((half.map (fun i => (vget lft i).add (vget terms i))) ++
      (half.map (fun i => (vget lft i).sub (vget terms i)))).toArray

/-- Coefficients of `m(z) + (z^width − 1)·p(z)`, twisted by the coset
generator before the evaluations on roots of unity. -/
def encodeCoeffRow (g : Shp) (m p : List Fp) : Array Fp :=
  let m := m.toArray
  let p := p.toArray
  let (_, coeff) := (List.range g.domain).foldl (fun (tw, acc) j =>
    let a := if j < g.width then (vget m j).sub (vget p j) else vget p (j - g.width)
    (tw.mul cosetGen, acc.push (a.mul tw))) (Fp.one, (#[] : Array Fp))
  evalRadix g.codeLog (twoAdicRoot g.codeLog) coeff

private def wantMask (s : Shp) : Bool := match s.role with
  | .h | .joint | .w2 | .w3 => true
  | _ => false
private def extRows (s : Shp) : Bool := match s.role with
  | .w2 | .w3 | .w4 | .baseMask => true
  | _ => false

structure SourceRows where
  data : List Fp2
  pads : List Fp2
  u : List Fp2

def sourceRowsOkWith (s : Shp) (uWords : ℕ) (rows : SourceRows) : Bool :=
  decide (s.width ≥ 2 ∧ s.rows > 0 ∧ s.checks > 0 ∧ s.checks ≤ s.pads ∧ s.pads ≤ s.width ∧ s.codeLog ≤ 32 ∧ s.width + s.pads + 2 ≤ s.domain ∧
    rows.data.length = s.rows * s.width ∧ rows.pads.length = s.rows * s.pads ∧
    rows.u.length = (if wantMask s then uWords + s.pads else 0)) && isPow2 s.width &&
    (rows.data ++ rows.pads ++ rows.u).all canon &&
    (extRows s || (rows.data ++ rows.pads).all (fun x => x.c1 == Fp.zero))

def sourceRowsOk (s : Shp) (rows : SourceRows) : Bool := sourceRowsOkWith s s.maskWords rows

private def rowSlice (v : List Fp2) (width r : ℕ) : List Fp2 := (v.drop (r * width)).take width
private def lanes (liftExt : Bool) (m p : List Fp2) : List (List Fp × List Fp) :=
  let real := (m.map Fp2.c0, p.map Fp2.c0)
  if liftExt then [real, (m.map Fp2.c1, p.map Fp2.c1)] else [real]

/-- Data rows first, in lane order, and then the two U lanes. U message
positions after its actual polynomial are zero; its RS pad is separate. -/
def physicalRows (s : Shp) (uWords : ℕ) (rows : SourceRows) : List (List Fp × List Fp) :=
  let data := (List.range s.rows).flatMap fun r =>
    lanes (extRows s) (rowSlice rows.data s.width r) (rowSlice rows.pads s.pads r)
  if wantMask s then
    data ++ lanes true (rows.u.take uWords ++ List.replicate (s.width - uWords) Fp2.zero)
      (rows.u.drop uWords)
  else data

structure OracleData where
  shape : Shp
  root : Dig
  rows : List (Array Fp)
  salts : ℕ → Dig
  tree : List (Array Dig)

private def treeLevels (node : Dig → Dig → Dig) (fallback : Dig) : ℕ → Array Dig → List (Array Dig)
  | 0, current => [current]
  | n + 1, current =>
    let up := ((List.range (current.size / 2)).map fun i =>
      node (current[2 * i]?.getD fallback) (current[2 * i + 1]?.getD fallback)).toArray
    current :: treeLevels node fallback n up

/-- Commit each encoded column exactly once and reuse the stored path
levels for all later openings. -/
def commitRowsWith (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (source : SourceRows) (salts : ℕ → Dig) :
    Option OracleData := do
  guard (sourceRowsOkWith s uWords source = true ∧ (!wantMask s || decide (uWords ≤ s.width)) = true)
  let phys := physicalRows s uWords source
  guard (phys.length = s.lanes ∧ phys.all (fun r => decide (r.1.length = s.width ∧ r.2.length = s.pads)) = true)
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  let tag := tags s.role
  let nodes := ((List.range s.domain).map fun i =>
    saltLeaf H tag (colDigest H tag (enc.map fun row => vget row i)) (salts i)).toArray
  let node := fun a b => H ((merkleEnc tag).nodeQ a b)
  let tree := treeLevels node (salts 0) s.codeLog nodes
  let root ← tree.getLast?.bind fun xs => xs[0]?
  some ⟨s, root, enc, salts, tree⟩

/-- Ordinary source: U is measured position this shape's row cube. H's paired
first fold instead calls `commitRowsWith` position the union's row cube. -/
def commitRows (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (source : SourceRows) (salts : ℕ → Dig) :
    Option OracleData := commitRowsWith H tags s s.maskWords source salts

def opening (data : OracleData) (position : ℕ) : Option Col := do
  guard (position < data.shape.domain)
  let path ← (data.tree.take data.shape.codeLog).zipIdx.mapM fun (level, i) =>
    let j := position / 2 ^ i
    level[if j % 2 = 0 then j + 1 else j - 1]?
  some ⟨data.rows.map (fun row => vget row position), data.salts position, path⟩

structure SwitchCoins where
  unusedWords : List Fp2
  freshPads : List Fp2
  freshU : List Fp2
  salts : ℕ → Dig

/-- Preserve the folded data, old pads and complete old U in order.
Fresh data-tail words cannot be supplied from the separately fresh
RS pads or the next rung's U. -/
def switchPack (old next : Shp) (fold : ProverFold.RoundState) (oldU : List Fp2) (coins : SwitchCoins) : Option SourceRows := do
  let carry := fold.data ++ fold.pads ++ oldU
  guard (fold.data.length = old.width ∧ fold.pads.length = old.pads ∧ oldU.length = old.maskWords + old.pads)
  guard (carry.length ≤ next.rows * next.width ∧ (next.rows - 1) * next.width < carry.length)
  let row := SourceRows.mk (carry ++ coins.unusedWords) coins.freshPads coins.freshU
  guard (sourceRowsOk next row = true)
  some row

private def d (b : UInt8) : Dig := ⟨List.replicate 32 b, by simp⟩
private def h (q : HIn) : Dig := d (q.msg.headD 0 * 7 + q.msg[32]?.getD 0 * 31)
private def toy : Shp := ⟨.a, 1, 2, 1, 1, 3⟩
private def base (i : UInt64) : Fp2 := Fp2.fromBase (Fp.new i)
private def toyWords : SourceRows := ⟨[base 3, base 5], [base 7], []⟩
private def tags : Role → MTag := fun _ => .legacy
private def fixture (alt : Bool) : Option Bool := do
  let rows := if alt then {toyWords with pads := []} else toyWords
  let a ← commitRows h tags toy rows (fun i => d (UInt8.ofNat i))
  let o ← opening a 3
  let y ← generatorAt toyWords.data toyWords.pads toy.codeLog 3
  some (decide (o.words = [y.c0]) && authenticate h tags toy a.root 3 o)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem coefficientOracle_fixture : fixture false = some true ∧ fixture true = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises alter := alter = false
  honestAccepts alter := fixture alter = some true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, coefficientOracle_fixture.1⟩

/-! ## Commitment Totality & Authenticated Column Openings (Append-Only) -/

private theorem slice_width (v : List Fp2) (r rows width : ℕ)
    (hlen : v.length = rows * width) (hr : r < rows) : (rowSlice v width r).length = width := by
  have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at h
  simp [rowSlice, hlen, Nat.min_eq_left (show width ≤ rows * width - r * width by omega)]

private theorem lane_widths (ext : Bool) (m p : List Fp2) (w q : ℕ) (hm : m.length = w) (hp : p.length = q) :
    ∀ v ∈ lanes ext m p, v.1.length = w ∧ v.2.length = q := by
  cases ext <;> simp [lanes, hm, hp]

private theorem data_lane_count (s : Shp) (src : SourceRows) : ((List.range s.rows).flatMap fun i =>
    lanes (extRows s) (rowSlice src.data s.width i) (rowSlice src.pads s.pads i)).length =
      s.rows * (if extRows s then 2 else 1) := by
  rw [List.length_flatMap]
  by_cases he : extRows s = true
  · simp [lanes, he]
  · simp [lanes, he]

private theorem physical_ok (s : Shp) (uWords : ℕ) (src : SourceRows)
    (hd : src.data.length = s.rows * s.width) (hp : src.pads.length = s.rows * s.pads)
    (hu : wantMask s = true → src.u.length = uWords + s.pads)
    (huw : wantMask s = true → uWords ≤ s.width) :
    let phys := physicalRows s uWords src
    phys.length = s.lanes ∧ phys.all (fun v => decide (v.1.length = s.width ∧ v.2.length = s.pads)) = true := by
  let d := (List.range s.rows).flatMap fun i =>
    lanes (extRows s) (rowSlice src.data s.width i) (rowSlice src.pads s.pads i)
  have hdc := data_lane_count s src
  have hds : ∀ v ∈ d, v.1.length = s.width ∧ v.2.length = s.pads := by
    intro v hv
    obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hv
    exact lane_widths _ _ _ _ _ (slice_width _ _ _ _ hd (List.mem_range.mp hi))
      (slice_width _ _ _ _ hp (List.mem_range.mp hi)) v hmem
  constructor
  · unfold physicalRows
    split <;> simp only [List.length_append, lanes, ite_true, List.length_cons, List.length_nil,
      Nat.zero_add] <;> try rw [hdc]
    all_goals cases hs : s.role <;> simp_all [wantMask, extRows, Shp.lanes] <;> omega
  · apply List.all_eq_true.mpr
    intro v hv
    apply decide_eq_true
    unfold physicalRows at hv
    split at hv
    · rename_i hm
      rcases List.mem_append.mp hv with h | h
      · exact hds v h
      · have hl := hu hm
        have hw := huw hm
        apply lane_widths _ _ _ _ _ _ _ v h
        · simp only [List.length_append, List.length_take, List.length_replicate, hl]
          omega
        · simp [hl]
    · exact hds v hv

private theorem last_level (node : Dig → Dig → Dig) (fallback : Dig) (n : ℕ) (nodes : Array Dig)
    (hlen : nodes.size = 2 ^ n) :
    ∃ top, (treeLevels node fallback n nodes).getLast? = some top ∧ top.size = 1 := by
  induction n generalizing nodes with
  | zero => exact ⟨nodes, rfl, by simpa using hlen⟩
  | succ n ih =>
    let up := ((List.range (nodes.size / 2)).map fun i =>
      node (nodes[2 * i]?.getD fallback) (nodes[2 * i + 1]?.getD fallback)).toArray
    have hu : up.size = 2 ^ n := by simp [up, hlen, pow_succ]
    obtain ⟨top, ht, hsize⟩ := ih up hu
    have hn : treeLevels node fallback n up ≠ [] := by
      intro h
      simp [h] at ht
    exact ⟨top, (List.getLast?_cons_of_ne_nil hn).trans ht, hsize⟩

/-- Every row set that passes the producer's public layout checks has a commitment.
For masked roles, the U polynomial must fit one row. Salts and the hash are arbitrary. -/
theorem commitRowsWith_total (H : HIn → Dig) (tags : Role → MTag) (s : Shp)
    (uWords : ℕ) (src : SourceRows) (salts : ℕ → Dig)
    (ok : sourceRowsOkWith s uWords src = true)
    (huw : s.role ∈ [Role.h, .joint, .w2, .w3] → uWords ≤ s.width) :
    ∃ o, commitRowsWith H tags s uWords src salts = some o ∧ o.shape = s ∧ o.salts = salts := by
  have hmask : wantMask s = true → uWords ≤ s.width := by
    intro h
    apply huw
    cases hs : s.role <;> simp_all [wantMask]
  have hspec := ok
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨⟨_, _, _, _, _, _, _, hd, hp, hu⟩, _⟩, _⟩, _⟩ := hspec
  have phys := physical_ok s uWords src hd hp (fun h => by simpa [h] using hu) hmask
  have mg : (!wantMask s || decide (uWords ≤ s.width)) = true := by
    cases hm : wantMask s <;> simp_all
  let physRows := physicalRows s uWords src
  let enc := physRows.map (fun r => encodeCoeffRow s r.1 r.2)
  let tag := tags s.role
  let nodes := ((List.range s.domain).map fun i =>
    saltLeaf H tag (colDigest H tag (enc.map (fun row => vget row i))) (salts i)).toArray
  let node := fun a b => H ((merkleEnc tag).nodeQ a b)
  obtain ⟨top, ht, hs⟩ := last_level node (salts 0) s.codeLog nodes (by simp [nodes, Shp.domain])
  have hi : 0 < top.size := by omega
  have hroot : ((treeLevels node (salts 0) s.codeLog nodes).getLast?.bind fun xs => xs[0]?) = some top[0] := by
    rw [ht]; exact Array.getElem?_eq_getElem hi
  refine ⟨⟨s, top[0], enc, salts, treeLevels node (salts 0) s.codeLog nodes⟩, ?_, rfl, rfl⟩
  unfold commitRowsWith
  simp only [ok, mg, phys.1, phys.2, true_and, guard_true, pure_bind]
  change (do
    let root ← (treeLevels node (salts 0) s.codeLog nodes).getLast?.bind fun xs => xs[0]?
    pure (OracleData.mk s root enc salts (treeLevels node (salts 0) s.codeLog nodes))) = _
  rw [hroot]; rfl

/-- A successful W2, W3 or BASE packing followed by commitment yields the exact target shape. -/
theorem commit_after_switch (H : HIn → Dig) (tags : Role → MTag) (old next : Shp)
    (st : ProverFold.RoundState) (u : List Fp2) (coins : SwitchCoins) (src : SourceRows)
    (h : switchPack old next st u coins = some src)
    (huw : next.role ∈ [Role.h, .joint, .w2, .w3] → next.maskWords ≤ next.width) :
    ∃ o, commitRows H tags next src coins.salts = some o ∧ o.shape = next ∧ o.salts = coins.salts := by
  unfold switchPack at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, hg, he⟩ := h
  obtain rfl := Option.some.inj he
  apply commitRowsWith_total _ _ _ _ _ _ _ huw
  simp [guard, sourceRowsOk] at hg
  simpa only [List.append_assoc] using hg

private def siblingAt (pos : ℕ) (entry : Array Dig × ℕ) : Option Dig :=
  let j := pos / 2 ^ entry.2
  entry.1[if j % 2 = 0 then j + 1 else j - 1]?

private theorem path_of_tree (H : HIn → Dig) (tag : MTag) (fb : Dig) (pos : ℕ)
    (depth off : ℕ) (nodes : Array Dig) (hs : nodes.size = 2 ^ depth) (hb : pos / 2 ^ off < nodes.size) :
    let lv := treeLevels (hashPair H tag) fb depth nodes
    ∃ root path, (lv.getLast?.bind (fun a => a[0]?)) = some root ∧
      ((lv.take depth).zipIdx off).mapM (siblingAt pos) = some path ∧ path.length = depth ∧
      foldPath H tag (nodes[pos / 2 ^ off]?.getD fb) (pos / 2 ^ off) path = root := by
  induction depth generalizing off nodes with
  | zero =>
    have hj : pos / 2 ^ off = 0 := Nat.lt_one_iff.mp (by simpa [hs] using hb)
    have h0 : 0 < nodes.size := by omega
    exact ⟨nodes[0], [], by simp [treeLevels, Array.getElem?_eq_getElem h0], rfl, rfl,
      by simp [hj, foldPath, Array.getElem?_eq_getElem h0]⟩
  | succ n ih =>
    let j := pos / 2 ^ off
    let up := ((List.range (nodes.size / 2)).map fun i =>
      hashPair H tag (nodes[2 * i]?.getD fb) (nodes[2 * i + 1]?.getD fb)).toArray
    have he : nodes.size = 2 ^ n * 2 := by rw [hs, pow_succ]
    have hu : up.size = 2 ^ n := by simp [up, he]
    have hdiv : pos / 2 ^ (off + 1) = j / 2 := by simp only [j, Nat.div_div_eq_div_mul, pow_succ]
    have hj : j < nodes.size := hb
    have hik : j / 2 < up.size := by omega
    let sib := if j % 2 = 0 then j + 1 else j - 1
    have hsi : sib < nodes.size := by
      change (if j % 2 = 0 then j + 1 else j - 1) < _
      split
      · omega
      · exact lt_of_le_of_lt (Nat.sub_le _ _) hj
    let lev := treeLevels (hashPair H tag) fb n up
    obtain ⟨root, path, hr, hp, hl, hfold⟩ := ih (off + 1) up hu (by rw [hdiv]; exact hik)
    have hn : lev ≠ [] := by
      intro hn
      change (lev.getLast?.bind _) = some root at hr
      simp [hn] at hr
    have hUget : up[j / 2]?.getD fb = hashPair H tag
        (nodes[2 * (j / 2)]?.getD fb) (nodes[2 * (j / 2) + 1]?.getD fb) := by
      simp [up, show j / 2 < nodes.size / 2 by omega]
    have hget : siblingAt pos (nodes, off) = some nodes[sib] := Array.getElem?_eq_getElem hsi
    refine ⟨root, nodes[sib] :: path, ?_, ?_, by simp [hl], ?_⟩
    · change ((nodes :: lev).getLast?.bind _) = _
      rw [List.getLast?_cons_of_ne_nil hn]; exact hr
    · change (((nodes :: lev).take (n + 1)).zipIdx off).mapM _ = _
      simp only [List.take_succ_cons, List.zipIdx_cons, List.mapM_cons, hget]
      simp [lev, hp]
    · change foldPath H tag (nodes[j]?.getD fb) j (nodes[sib] :: path) = _
      simp only [foldPath, Nat.shiftRight_eq_div_pow, pow_one, and_one_eq_zero_iff]
      rw [hdiv, hUget] at hfold
      by_cases hz : j % 2 = 0
      · have h1 : 2 * (j / 2) = j := by omega
        have h2 : 2 * (j / 2) + 1 = sib := by simp [sib, hz, h1]
        rw [h2, h1] at hfold
        simpa [hz, Array.getElem?_eq_getElem hsi] using hfold
      · have h1 : 2 * (j / 2) = sib := by simp [sib, hz]; omega
        have h2 : 2 * (j / 2) + 1 = j := by omega
        rw [h2, h1] at hfold
        simpa [hz, Array.getElem?_eq_getElem hsi] using hfold

private def canonicalArray (xs : Array Fp) : Prop := ∀ x ∈ xs, x.Canon

private theorem read_canon (xs : Array Fp) (h : canonicalArray xs) (i : ℕ) : (vget xs i).Canon := by
  unfold vget
  cases he : xs[i]? with
  | none => exact (by decide : Fp.zero.Canon)
  | some w => exact h w (Array.mem_of_getElem? he)

private theorem push_mul (xs : Array Fp) (a b : Fp) (ha : canonicalArray xs) :
    canonicalArray (xs.push (a.mul b)) := by
  intro x hx
  rcases Array.mem_push.mp hx with hm | hm
  · exact ha _ hm
  · subst x; exact Fp.mul_canon _ _

private theorem push_many (inds : List ℕ) (step : Fp × Array Fp → ℕ → Fp × Array Fp)
    (hc : ∀ a i, canonicalArray a.2 → canonicalArray (step a i).2) (a : Fp × Array Fp) (ha : canonicalArray a.2) :
    canonicalArray (inds.foldl step a).2 := by
  induction inds generalizing a with
  | nil => exact ha
  | cons i is ih => exact ih _ (hc a i ha)

private theorem canonical_map (inds : List ℕ) (f : ℕ → Fp) (hf : ∀ i, (f i).Canon) :
    canonicalArray (inds.map f).toArray := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hw)
  exact hf i

private theorem canonical_pair_maps (inds : List ℕ) (f g : ℕ → Fp)
    (hf : ∀ i, (f i).Canon) (hg : ∀ i, (g i).Canon) :
    canonicalArray ((inds.map f) ++ inds.map g).toArray := by
  intro w hw
  rcases List.mem_append.mp (List.mem_toArray.mp hw) with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact hf i
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact hg i

private theorem radix_canon (n : ℕ) (w : Fp) (xs : Array Fp) (hx : canonicalArray xs) :
    canonicalArray (evalRadix n w xs) := by
  induction n generalizing xs w with
  | zero =>
    intro x h
    have he : x = vget xs 0 := by simpa [evalRadix] using h
    rw [he]; exact read_canon _ hx _
  | succ n ih =>
    unfold evalRadix
    apply canonical_pair_maps
    · intro i; exact Fp.add_canon _ _
    · intro i
      apply Fp.sub_canon
      · apply read_canon; apply ih; apply canonical_map; intro j; exact read_canon _ hx _
      · apply read_canon; apply push_many
        · rintro ⟨a, acc⟩ j hacc; exact push_mul _ _ _ hacc
        · intro x hx; simp at hx

private theorem encoded_canon (s : Shp) (m p : List Fp) : canonicalArray (encodeCoeffRow s m p) := by
  unfold encodeCoeffRow
  apply radix_canon
  apply push_many
  · rintro ⟨a, acc⟩ i hacc; exact push_mul _ _ _ hacc
  · intro x hx; simp at hx

/-- The actual position lookup on a committed tree produces the original salted column and a path
accepted by the executable Merkle checker, for every position in the domain. -/
theorem committed_column_verifies (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData) (pos : ℕ)
    (hc : commitRowsWith H tags s uWords src salts = some o) (hpos : pos < s.domain) :
    ∃ col, opening o pos = some col ∧ col.salt = salts pos ∧
      authenticate H tags s o.root pos col = true := by
  let phys := physicalRows s uWords src
  let enc := phys.map fun r => encodeCoeffRow s r.1 r.2
  let vals := fun j => enc.map fun row => vget row j
  let tag := tags s.role
  let leaf := fun j => saltLeaf H tag (colDigest H tag (vals j)) (salts j)
  let nodes := ((List.range s.domain).map leaf).toArray
  let levels := treeLevels (hashPair H tag) (salts 0) s.codeLog nodes
  have hn : nodes.size = 2 ^ s.codeLog := by simp [nodes, Shp.domain]
  obtain ⟨root, path, hr, hp, hlen, hroot⟩ := path_of_tree H tag (salts 0) pos s.codeLog 0 nodes hn
    (by simpa [nodes] using hpos)
  have hleaf : nodes[pos]?.getD (salts 0) = leaf pos := by simp [nodes, hpos]
  simp only [pow_zero, Nat.div_one, hleaf] at hroot
  unfold commitRowsWith at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨_, _, _, hphys, x, hr', ho⟩ := hc
  have hpc : phys.length = s.lanes := by
    by_contra h
    change ¬ (physicalRows s uWords src).length = s.lanes at h
    simp [guard, h] at hphys
  have hx : x = root := Option.some.inj ((Option.bind_eq_some_iff.mpr hr').symm.trans hr)
  subst x
  obtain rfl := Option.some.inj ho
  let c : Col := ⟨vals pos, salts pos, path⟩
  refine ⟨c, ?_, rfl, ?_⟩
  · change (do
      guard (pos < s.domain)
      let a ← ((levels.take s.codeLog).zipIdx).mapM (siblingAt pos)
      some (Col.mk (vals pos) (salts pos) a)) = some c
    simp [levels, hpos, hp, c]
  · have hvc : (vals pos).length = s.lanes := by simp [vals, enc, hpc]
    have hcanon : (vals pos).all (fun w => decide (w.v.toNat < P64.toNat)) = true := by
      apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨arr, ha, rfl⟩ := List.mem_map.mp hw
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
      exact decide_eq_true (read_canon _ (encoded_canon _ _ _) _)
    change authenticate H tags s root pos c = true
    simp only [authenticate, c, hpos, hvc, hlen, hcanon, decide_true, Bool.and_self, Bool.true_and]
    simp only [verifyColumn, verifyPath, hlen, hvc, decide_true, Bool.and_self, Bool.true_and, decide_eq_true_eq]
    exact hroot

end ZK60.Lib.SegmentRun.JHonest.ProverCommit
