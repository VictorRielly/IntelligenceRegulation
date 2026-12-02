/-
D63 for profile J (`w16b6j-dev-v1`), lane J5, MILESTONE 2 (ruling D98: the first rung is frozen at the installed
shape): the B6b tower's EXECUTABLE FIRST RUNG, both forms, in the style of `B6bTowerExec.lean`, so that the block's
`towerVerify` and J's `jointVerify` are executable end to end except for the block's multiproof expansion.

Read 2026-12-02 at head 83ef401a6 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* the claim batch: `wide/row_fold.rs:227-293` (`Batch::with_zero_policy`, `Batch::single`, `from_weighted`: `extent =
  next_pow2(rows)`, `k = log₂ extent`, refused unless `1 + 2k ≤ width`; every value and weight canonical; a zero weight
  refused unless the /2 policy allows it; `targets = Σ weight·value`; every term `(base + row, column, 2^log, point,
  weight·coefficient)`, H's rows after A's, `base = union.a.rows`);
* the block's first rung: `wide/row_fold/native.rs:576-592` (`Geometry::transcript`: `new_tagged(OPENING_PROFILE,
  key)`, the parent, A's, H's and W2's shapes, the U word count; `source_positions`), `:1498-1547` (`replay_first`);
  `wide/row_fold.rs:584-623` (`start`: the pad budget, the 40-byte fold shape, the three roots (U's root is H's), the
  target and the U sum, then `ε` by `tr.draw()`, canonical, zero refused unless allowed), `:790-813` (`replay`: the round
  count, `advance` per round), `:407-424` (`fold_source_column`: `Σ_i eq(ρ, i)·row_i(at)` over A's then H's rows);
  `wide/row_fold/native/bat.rs:174-208` (`batch_next_with`: `draws` under `b6b-w2-bat-weights`, `generator_weights` on
  A's shape, `scale = scalar·ε`, `add_terms` on the data words with amounts `scale·coefficient·eq(ρ, row)`,
  `add_mask_target` from `width + pads`);
* J's first rung: `wide/row_fold/native/tower/joint.rs:133-139` (`start`), `:141-144` (`positions`), `:168-192`
  (`replay_first`: `replay_prebound`, the positions, each column authenticated, its data words folded with
  `eq(ρ, row)` and its last two lanes `[re, im]` read as U), `bat.rs:210-241` (`batch_from_source`, the same BAT as
  the block's);
* the term accumulation: `wide/row_fold/native/bat_kernel.rs:83-98` (`add_eq_slice`: the first point coordinate
  splits the span's halves, `1 − x` low, `x` high: `eq(point, i)` top bit first, as `eqW`), `:100-122` (`add_terms`:
  each term on its columns, clipped to the slice).

**What is executable here.**
* `termAmt`, `addTerms`: the sparse coefficient accumulation (`add_terms`), clipped to the slice as the release build
  does. A term whose point length is not its span's log is refused here; the Rust's `debug_assert` is off in release,
  but J's census refuses such a term (`SiteClaimOk`: `point.length = logSize`) and `eval_claims` builds none.
* `claimBatch`: `from_weighted` (the batched target, the weighted terms, its refusals).
* `srcCol`: one source column's `GeneratorTarget` for a source whose data words are base-field rows followed by U's
  two lanes (A ++ H's words, or J's).
* `firstBatchW`: `batch_next_with` / `batch_from_source` (shared): the draws, the generator weights, the terms, the
  mask target.
* `firstJoint`: **J's first rung** (`JointTower::replay_first`), an instance of `FirstJoint`.
* `FirstRungP`, `firstBlockReplay`, `firstBlock`: **the block's first rung** (`Geometry::replay_first` then
  `batch_next_with`), an instance of `FirstBlock`. Its decoder `FirstWire::decode` (`multiproof/src/wide.rs:156-191`)
  expands a Merkle multiproof; that expansion is the one abstract parameter `expand`. It is NOT trusted for soundness:
  `replay_first` authenticates every expanded column against its root again (`native.rs:1520-1521`), and so does
  `firstBlockReplay`.

**What is proved** (`B6bFirstExecSpec.lean`): the acceptance conditions and the agreement of the computed targets with
the J2 model of `B6bFirstSound.lean`.
-/
import ZK60Formal.B6bTowerExec

set_option autoImplicit false

namespace ZK60.B6b.TowerExec

open ZK60.Exec

/-! ## The claim batch (`from_weighted`) -/

/-- A weighted term: `(row, column, log, point, amount)`. -/
abbrev WTerm := ℕ × ℕ × ℕ × Option (List Fp2) × Fp2

/-- One term's contribution at column `j` (`add_eq_slice` / the plain add): `amount·eq(point, j − column)` inside the
term's span `[column, column + 2^log)`, `amount` without a point, zero outside. -/
def termAmt (j : ℕ) (t : WTerm) : Fp2 :=
  if t.2.1 ≤ j ∧ j < t.2.1 + 2 ^ t.2.2.1 then
    match t.2.2.2.1 with
    | some pt => t.2.2.2.2.mul (eqW pt (j - t.2.1))
    | none => t.2.2.2.2
  else Fp2.zero

/-- **`add_terms`** on a slice: every column gains each term's contribution, terms in order. -/
def addTerms (w : List Fp2) (ts : List WTerm) : List Fp2 :=
  w.zipIdx.map fun (x, j) => ts.foldl (fun s t => s.add (termAmt j t)) x

/-- A term is well formed: its point, if any, has one coordinate per span bit. -/
def WTerm.ok (t : WTerm) : Bool := match t.2.2.2.1 with
  | some pt => pt.length == t.2.2.1
  | none => true

/-- The weighted terms of one claim at row offset `base` and draw `w` (`from_weighted`, `row_fold.rs:276-284`). -/
def claimTerms (base : ℕ) (w : Fp2) (ts : List TermJ) : List WTerm :=
  ts.map fun m => (base + m.row, m.column, m.log, m.point, w.mul m.coef)

/-- **`from_weighted`** over claim groups `(row base, [(terms, value)])` with the draws in claim order: refused unless
`1 + 2k ≤ width`, every value and draw canonical, no zero draw unless allowed, every term well formed; returns the
batched target `Σ w·v` and the weighted terms. -/
def claimBatch (k width : ℕ) (allowZero : Bool) (groups : List (ℕ × List (List TermJ × Fp2))) (ws : List Fp2) :
    Option (Fp2 × List WTerm) := do
  guard (1 + 2 * k ≤ width)
  let cl := groups.flatMap fun g => g.2.map fun c => (g.1, c)
  guard (cl.length = ws.length)
  let pairs := List.zip cl ws
  guard (pairs.all fun p => canon p.1.2.2 && canon p.2 && (allowZero || !p.2.isZero))
  let ts := pairs.flatMap fun p => claimTerms p.1.1 p.2 p.1.2.1
  guard (ts.all WTerm.ok)
  pure (pairs.foldl (fun s p => s.add (p.2.mul p.1.2.2)) Fp2.zero, ts)

/-! ## One source column and the shared BAT -/

/-- **One source column's `GeneratorTarget`** (`fold_source_column`, `joint.rs:181-184`): the first `rows` words are
the source's base-field rows, folded with the row weights `rowW` (`Σ rowW_i·row_i`, `mul_base`), and the last two
lanes are U's `[re, im]`; refused unless there are exactly `rows + 2` words. -/
def srcCol (rowW : List Fp2) (rows : ℕ) (words : List Fp) : Option (Fp2 × Fp2) :=
  if words.length = rows + 2 then
    some ((List.zip rowW (words.take rows)).foldl (fun s (c, x) => s.add (c.mulBase x)) Fp2.zero,
      ⟨words.getD rows Fp.zero, words.getD (rows + 1) Fp.zero⟩)
  else none

section Bat

variable (H : HIn → Dig)

/-- **The first rung's BAT** (`batch_next_with`, `bat.rs:174-208`; `batch_from_source`, `:210-241`): the draws under
`label` on the scalar target and the ordered generator targets, the generator weights on the source shape `src` with
U's `maskWords` words, then
`add_terms` on the data words with amounts `scale·coefficient·eq(ρ, row)`, `scale = scalar·ε`, then `add_mask_target`
from `width + pads`. -/
def firstBatchW (nttLog : ℕ) (src : Shp) (maskWords : ℕ) (nxt : Shp) (t : Tr) (label : List UInt8) (eps ptarget : Fp2) (point : List Fp2)
    (ts : List WTerm) (gens : List (ℕ × Fp2 × Fp2)) (allowZero : Bool) : Option Batch := do
  let (sc, dtarget, pairs, t) ← draws H t label ptarget gens allowZero
  let w ← generatorWeights nttLog src maskWords nxt pairs
  let scale := sc.mul eps
  let amt : List WTerm := ts.map fun m => (m.1, m.2.1, m.2.2.1, m.2.2.2.1, (scale.mul m.2.2.2.2).mul (eqW point m.1))
  let w := addTerms (w.take src.width) amt ++ w.drop src.width
  let w := w.take (src.width + src.pads) ++ addPrefix (w.drop (src.width + src.pads)) (maskTargetAdd point sc)
  pure ⟨nxt.rows, nxt.width, w, dtarget, t, allowZero⟩

end Bat

/-! ## J's first rung (`JointTower::replay_first`) -/

section Joint

variable (H : HIn → Dig) (tags : Role → MTag)

/-- The draws' absorbs after the columns (`joint.rs:186-190`). -/
def jointT3 (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : Tr :=
  gens.foldl (fun t g =>
    (t.absorbU64 H (ascii "joint-classifier-sampled-source-index") (UInt64.ofNat g.1)).absorbFp2 H
      (ascii "joint-classifier-authenticated-source-and-u") [g.2.1, g.2.2])
    (t.absorbFp2 H (ascii "joint-classifier-scalar-target") [ptarget])

/-- The columns at the drawn positions: each at its position, authenticated against the root, then `srcCol`. -/
def srcCols (s : Shp) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    Option (List (ℕ × Fp2 × Fp2)) :=
  (List.zip pos cols).mapM fun x => do
    guard (x.1 = x.2.pos)
    guard (authenticate H tags s root x.1 x.2.col = true)
    let fu ← srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words
    pure (x.1, fu.1, fu.2)

/-- **J's first rung** (`Batch::single`, `joint.rs:117-119`, then `replay_first`, `:168-192`): the batch of the sites
with the bind's draws (zero allowed); `start` (the U sum canonical, the target and the U sum absorbed, `ε` drawn with
zero allowed); the rounds (`replay_prebound`: exactly `k` rounds, `advance` each); the positions after the W2 root;
each column at its position, authenticated, read by `srcCol`; the targets absorbed; the BAT. -/
def firstJoint (C : JointCfg) (sites : List SiteJ) : FirstJoint := fun child ws root fr => do
  let s := C.geo.src
  guard (sites ≠ [])
  let (tgt, ts) ← claimBatch s.rowVars s.width true [(0, sites.map fun c => (c.terms, c.value))] ws
  guard (fr.fold.rounds.length = s.rowVars)
  guard (canon fr.fold.maskSum = true)
  let t := (child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
    (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]
  let (eps, t) ← drawField H t true
  let (point, ptarget, t, _) ← foldRounds H fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t []
  let t := t.absorb H (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList
  let (pos, t) ← t.challengeIndices H s.checks s.domain
  guard (pos.length = fr.cols.length)
  let gens ← srcCols H tags s root point pos fr.cols
  firstBatchW H C.nttLog s s.maskWords C.geo.later.w2 (jointT3 H t ptarget gens)
    (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true

/-- **`JointWire::decode` then `JointTower::verify_attached` with the executable first rung**: J's tower verifier
with nothing abstract. -/
def jointVerifyX (C : JointCfg) (outer : Tr) (root : Dig) (sites : List SiteJ) (bytes : List UInt8) : Option Tr :=
  jointVerify H tags C (firstJoint H tags C sites) outer root sites bytes

end Joint

/-! ## The block's first rung (`Geometry::replay_first`, `batch_next_with`) -/

/-- `OPENING_PROFILE` (`native.rs:32`). -/
def firstOpeningProfile : String := "hashline-zk-mr1/b6b-wide-opening-dev-only/1"

/-- One decoded old column (`OldColumn`): its position, A's column, H's column. -/
structure OldCol where
  pos : ℕ
  a : Col
  h : Col

/-- The decoded first rung (`Rung`, `native.rs`): the W2 root, the fold, the old columns. -/
structure FirstRungP where
  w2Root : Dig
  fold : FoldP
  cols : List OldCol

/-- The block's source claims as `SourceClaims` holds them after `eval_claims` (`source.rs:218-251`): A's and H's
claims (terms, value), H's list ending with the balance; whether `audit_claims` passes (the claim kinds and the site
schedule, `row_fold.rs:427-451`; computed with the claims, outside the tower). -/
structure BlockSrc where
  a : List (List TermJ × Fp2)
  h : List (List TermJ × Fp2)
  auditOk : Bool

/-- The block's first-rung geometry: A's, H's and W2's shapes (`Geometry::first_shapes`). -/
structure FirstGeo where
  a : Shp
  h : Shp
  w2 : Shp

/-- The union's row variables `k` (`from_layouts`: `next_pow2(a.rows + h.rows)`). -/
def FirstGeo.k (G : FirstGeo) : ℕ := rowVars (G.a.rows + G.h.rows)

/-- U's words in H's tree, `2k + 1` (`Geometry::mask_words`, `native.rs:544`). -/
def FirstGeo.uWords (G : FirstGeo) : ℕ := 1 + 2 * G.k

section Block

variable (H : HIn → Dig) (tags : Role → MTag)

/-- `Geometry::transcript` (`native.rs:576-586`). -/
def firstT0 (kOpen : Dig) (G : FirstGeo) (parent : Dig) : Tr :=
  let t := Tr.newTagged H (ascii firstOpeningProfile) kOpen
  let t := t.absorb H (ascii "b6b-native-rung-parent") parent.toList
  let t := t.absorb H (ascii "b6b-a-geometry") G.a.bytes
  let t := t.absorb H (ascii "b6b-h-geometry") G.h.bytes
  let t := t.absorbU64 H (ascii "b6b-u-coefficients-in-h") (UInt64.ofNat G.uWords)
  t.absorb H (ascii "b6b-w2-geometry") G.w2.bytes

/-- `start`'s absorbs before `ε` (`row_fold.rs:598-614`): the 40-byte fold shape `[a.rows, h.rows, width, pads,
checks]`, the A, H and U roots (U's root is H's), the batched target, the U sum. -/
def firstStartT (G : FirstGeo) (t : Tr) (aRoot hRoot : Dig) (tgt maskSum : Fp2) : Tr :=
  let shape := le64 (UInt64.ofNat G.a.rows) ++ le64 (UInt64.ofNat G.h.rows) ++ le64 (UInt64.ofNat G.a.width)
    ++ le64 (UInt64.ofNat G.a.pads) ++ le64 (UInt64.ofNat G.a.checks)
  let t := t.absorb H (ascii "b6b-source-fold-shape") shape
  let t := t.absorb H (ascii "b6b-source-fold-a") aRoot.toList
  let t := t.absorb H (ascii "b6b-source-fold-h") hRoot.toList
  let t := t.absorb H (ascii "b6b-source-fold-mask") hRoot.toList
  (t.absorbFp2 H (ascii "b6b-source-fold-target") [tgt]).absorbFp2 H (ascii "b6b-source-fold-mask-sum") [maskSum]

/-- The old columns at the drawn positions (`native.rs:1523-1534`): each at its position, A's column authenticated
against A's root, H's against H's root, then `srcCol` on A's words followed by H's (`fold_source_column` over A's then
H's rows; U from H's last two lanes). -/
def oldCols (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (pos : List ℕ) (cols : List OldCol) :
    Option (List (ℕ × Fp2 × Fp2)) :=
  (List.zip pos cols).mapM fun x => do
    guard (x.1 = x.2.pos)
    guard (authenticate H tags G.a aRoot x.1 x.2.a = true)
    guard (authenticate H tags G.h hRoot x.1 x.2.h = true)
    let fu ← srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
      (x.2.a.words ++ x.2.h.words)
    pure (x.1, fu.1, fu.2)

/-- The absorbs after the columns (`native.rs:1536-1540`). -/
def blockT3 (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : Tr :=
  gens.foldl (fun t g =>
    (t.absorbU64 H (ascii "b6b-w2-old-index") (UInt64.ofNat g.1)).absorbFp2 H (ascii "b6b-w2-old-targets")
      [g.2.1, g.2.2]) (t.absorbFp2 H (ascii "b6b-w2-scalar-target") [ptarget])

/-- **The block's first rung** (`Batch::with_zero_policy`, `Geometry::replay_first`, `batch_next_with`), from the
context digest, the bind's draws, the two roots and the decoded rung: the batch (A's claims at row 0, H's after A's);
`start` (pad budget, canonical U sum, the absorbs, `ε` canonical and nonzero unless allowed); exactly `k` rounds; the
positions after the W2 root; each old column at its position with A and H authenticated; the targets absorbed; the
BAT on A's shape. -/
def firstBlockReplay (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc) (parent : Dig)
    (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) : Option Batch := do
  guard (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true)
  let k := G.k
  let (tgt, ts) ← claimBatch k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws
  guard (p.fold.rounds.length = k)
  guard (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width)
  guard (canon p.fold.maskSum = true)
  let (eps, t) ← some ((firstStartT H G (firstT0 H kOpen G parent) aRoot hRoot tgt p.fold.maskSum).challengeFp2 H)
  guard (canon eps = true ∧ (allowZero = true ∨ eps.isZero = false))
  let (point, ptarget, t, _) ← foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul tgt)) t []
  let (pos, t) ← (t.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices H
    G.a.checks G.a.domain
  guard (pos.length = p.cols.length)
  let gens ← oldCols H tags G aRoot hRoot point pos p.cols
  firstBatchW H nttLog G.a G.uWords G.w2 (blockT3 H t ptarget gens) (ascii "b6b-w2-bat-weights") eps ptarget point ts gens
    allowZero

/-- **The block's first rung as a `FirstBlock`**, with `FirstWire::decode`'s multiproof expansion `expand` (bytes and
the two roots to the decoded rung) as its one abstract part. -/
def firstBlock (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) : FirstBlock FirstRungP where
  decode := expand
  w2Root := FirstRungP.w2Root
  replay := firstBlockReplay H tags G kOpen nttLog allowZero src

end Block

end ZK60.B6b.TowerExec
