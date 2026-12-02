/-
D63 for profile J (`w16b6j-dev-v1`), lane J5, MILESTONE 1: the B6b tower's EXECUTABLE VERIFIER for the LATER RUNGS
(W2 → W3 → BASE), with the wire decoders, both forms of `verify_attached` (the block tower's two-source form and J's
single-source form), and the nested child transcripts keyed from the parent's state. The FIRST RUNG is an abstract
component (D89 may change it); its plug-in point is stated below.

Read 2026-12-02 at head 0abe48851 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* the later rung: `wide/row_fold/native/tower.rs:31-46` (`Transition::new`), `:48-68` (`start`), `:70-73`
  (`positions`), `:157-241` (`replay`), `:244-257` (`padded_coefficients`);
* BASE: `tower.rs:301-321` (`base_start`), `:323-338` (`base_positions`), `:340-344` (`dot`), `:404-447`
  (`verify_base`);
* the block form: `tower.rs:555-564` (`context`), `:731-751` (`verify_inner_with`), `:857-879`
  (`verify_attached_with`), `:881-884` (`absorb_terminal`); `wide/row_fold/native/source.rs:250-271`
  (`bind_with_zero_policy`), `:274-292` (`publications`);
* J's form: `wide/row_fold/native/tower/joint.rs:90-131` (`bind`), `:226-239` (`verify_attached`);
* the shared pieces: `wide/row_fold.rs:575-582` (`absorb_fields`), `:625-637` (`advance`), `:639-646` (`shrink`),
  `:895-921` (`generator_at`); `wide/row_fold/native/bat.rs:40-46` (`draw_field`), `:48-53` (`add_powers`), `:61-83`
  (`draws`), `:103-148` (`generator_weights_with`), `:150-156` (`add_mask_target`);
  `wide/row_fold/native/bat_kernel.rs:33-71` (`generator_message_with`: two forward NTTs of the sparse draw vector
  scaled by the coset powers, i.e. `weights[i] = Σ_q a_q·z_q^i`, which this file computes directly);
  `wide/row_fold/native.rs:146-171` (`Role::tag`), `:207-310` (`Shape`), `:542-562` (`authenticate`);
  `wide/wide_claim.rs:34-36` (`canonical`), `:259-264` (`eq`); `zkp-core/src/field.rs:86-91` (`two_adic_root`);
* the wire: `multiproof/src/lib.rs:20-58` (`Columns`, `take`, `Columns::index`), `multiproof/src/wide.rs:49-114`
  (`word`, `extension`, `get_fold`, `read_body`, `columns`), `multiproof/src/wide/tower.rs:18-56` (`LaterWire`),
  `:58-127` (`TowerWire`), `:129-170` (`write_base`, `read_base`), `multiproof/src/wide/tower/joint.rs:1-65`
  (`JointWire`).

**What is executable here** (parametric in the hash `H`, as `ExecTranscript.lean` and `ExecMerkle.lean` are; the
corpus instantiates BLAKE3):
* `Shp` (a rung's verifier-owned shape, `Shape`), its physical lanes, row variables, mask words and absorbed bytes;
* the byte decoders: `rdLater` (`LaterWire::read`), `rdBase` (`read_base`), `decodeTower` (`TowerWire::decode`, the
  first opening's `n` bytes handed to the first rung's decoder), `decodeJoint` (`JointWire::decode`: the exact length
  `jointWireLen`, the magic, three `LaterWire`s, BASE);
* `replay` (`Transition::replay`: `start`, the `advance` rounds, `positions`, the authenticated columns, `draws`,
  `generatorWeights`, the folded coefficient, `addMaskTarget`) and `verifyBase` (`verify_base`);
* `laterChain`: W2 → W3, W3 → BASE, BASE, from the first rung's output `SwitchBatch` (`Batch`) and the W2 root;
* `bindBlock` + `context` (the block's bind and its native-tower-plan child digest) and `bindJoint` (J's bind and
  its child transcript); `absorbTerminal`;
* `towerVerify` (`block_compact::verify` = `TowerWire::decode` then `Tower::verify_attached`) and `jointVerify`
  (`JointWire::decode` then `JointTower::verify_attached`).

**Where the first rung plugs in** (`FirstBlock`, `FirstJoint`; D89 may change both):
* block: after `context(bound.parent)`, the Rust calls `self.first.replay_first(batch, parent, a_root, h_root,
  &proof.first)?.batch_next_with(...)` (`tower.rs:741-744`), with `proof.first` decoded from the first opening's `n`
  bytes by `FirstWire::decode` (`multiproof/src/wide.rs:155-192`) inside `TowerWire::decode`. `FirstBlock FP` is that
  decoder (bytes and the two roots to a decoded rung of type `FP`), the rung's W2 root, and the replay (the context
  digest, the bind's batching draws, the two roots and the decoded rung to the W2 `SwitchBatch`); the source-claim
  `Batch` construction (`Batch::with_zero_policy`, `source.rs:267`) is inside the replay;
* J: after `bind`, the Rust calls `self.replay_first(&batch, tr, root, &proof.first, ntt)` (`joint.rs:230`, `:168-192`).
  J's first rung is on the wire as a `LaterWire` of the source shape, decoded here (`rdLater`); `FirstJoint` takes the
  child transcript, the draws, the root and that decoded rung, and returns the W2 `SwitchBatch`; the W2 root is
  `first.next_root`; `Batch::single` (`joint.rs:119`) is inside it.

Not modelled: `try_clone_state`'s `CallerState` refusal (an outer transcript with a round masker installed; the run
verifier's transcript never has one), the NTT tables' `max_log` (a parameter `nttLog`; the verifier's tables are
`2^21`), allocation failures. The generator weights are computed by the direct sum `Σ_q a_q·z_q^i` instead of the
Rust's NTT; the two are equal as field values when `NttTables::forward` evaluates at `ω^i` in natural order (the corpus
compares every output).
-/
import ZK60Formal.ExecMerkle
import ZK60Formal.B6bTowerGeom

set_option autoImplicit false

namespace ZK60.B6b.TowerExec

open ZK60.Exec

/-! ## Shapes -/

/-- `Role` (`native.rs:148-156`); each names a hash tag `"{OPENING_PROFILE}/{role}"` (`native.rs:158-171`). -/
inductive Role
  | a | h | joint | w2 | w3 | w4 | baseMask
  deriving DecidableEq, Repr

/-- The role's suffix in its hash-tag profile string. -/
def Role.name : Role → String
  | .a => "source-a"
  | .h => "source-h"
  | .joint => "source-joint-classifier-boundary"
  | .w2 => "switch-w2"
  | .w3 => "switch-w3"
  | .w4 => "switch-w4"
  | .baseMask => "switch-base-mask"

/-- A rung's verifier-owned `Shape` (`native.rs:197-205`). -/
structure Shp where
  role : Role
  rows : ℕ
  width : ℕ
  pads : ℕ
  checks : ℕ
  codeLog : ℕ
  deriving DecidableEq, Repr

/-- `Shape::physical_rows` (`native.rs:278-285`): the base-field words of one authenticated column. -/
def Shp.lanes (s : Shp) : ℕ :=
  match s.role with
  | .a => s.rows
  | .h | .joint => s.rows + 2
  | .w2 | .w3 => (s.rows + 1) * 2
  | .w4 | .baseMask => s.rows * 2

/-- `Shape::row_variables` (`native.rs:286-288`). -/
def Shp.rowVars (s : Shp) : ℕ := ZK60.B6b.rowVars s.rows

/-- `Shape::fold_mask_words` (`native.rs:289-291`). -/
def Shp.maskWords (s : Shp) : ℕ := 1 + 2 * s.rowVars

/-- `Shape::domain`. -/
def Shp.domain (s : Shp) : ℕ := 2 ^ s.codeLog

/-- `Shape::absorb`'s 40 bytes (`native.rs:295-309`): rows, width, pads, checks, code log, each `u64` LE. -/
def Shp.bytes (s : Shp) : List UInt8 :=
  le64 (UInt64.ofNat s.rows) ++ le64 (UInt64.ofNat s.width) ++ le64 (UInt64.ofNat s.pads)
    ++ le64 (UInt64.ofNat s.checks) ++ le64 (UInt64.ofNat s.codeLog)

/-- `Shape { role, ..s }`. -/
def Shp.withRole (s : Shp) (r : Role) : Shp := { s with role := r }

/-! ## Proof data, as the decoders return it -/

/-- `Column` (`native.rs:536-540`): the authenticated words, the salt, the path. -/
structure Col where
  words : List Fp
  salt : Dig
  path : List Dig
  deriving DecidableEq

/-- `OpenedColumn` (`tower.rs:272-276`). -/
structure Opened where
  pos : ℕ
  col : Col
  deriving DecidableEq

/-- `FoldProof`: the U sum and one `[c, q]` message per round. -/
structure FoldP where
  maskSum : Fp2
  rounds : List (Fp2 × Fp2)
  deriving DecidableEq

/-- `LaterRung` (`tower.rs:278-283`). -/
structure LaterP where
  nextRoot : Dig
  fold : FoldP
  cols : List Opened
  deriving DecidableEq

/-- `BaseColumn` (`tower.rs:285-290`). -/
structure BaseCol where
  pos : ℕ
  data : Col
  mask : Col

/-- `BaseProof` (`tower.rs:292-300`). -/
structure BaseP where
  maskRoot : Dig
  maskTarget : Fp2
  msg : List Fp2
  pads : List Fp2
  cols : List BaseCol

/-- The later rungs of a decoded proof: W2 → W3 (`second`), W3 → BASE (`third`), BASE. -/
structure LaterTail where
  second : LaterP
  third : LaterP
  base : BaseP

/-- `SwitchBatch` (`bat.rs:13-20`): the claim handed to the next rung (weights on its message cells, row-major), its
target, the rung's transcript, the zero-draw policy. -/
structure Batch where
  rows : ℕ
  width : ℕ
  weights : List Fp2
  target : Fp2
  tr : Tr
  allowZero : Bool

/-! ## The byte decoders (`multiproof/src/lib.rs`, `multiproof/src/wide.rs`, `multiproof/src/wide/tower.rs`) -/

/-- A reader: the remaining bytes in, a value and the rest out; `none` is the decoder's `Err`. -/
abbrev Rd (α : Type) := List UInt8 → Option (α × List UInt8)

/-- `take` (`lib.rs:26-32`): exactly `n` bytes, else "truncated". -/
def rdTake (n : ℕ) : Rd (List UInt8) := fun b => if n ≤ b.length then some (b.take n, b.drop n) else none

/-- A 32-byte digest. -/
def rdDig : Rd Dig := fun b =>
  match rdTake 32 b with
  | some (d, r) => (digOf? d).map fun x => (x, r)
  | none => none

/-- A little-endian `u64`. -/
def rdU64 : Rd ℕ := fun b => (rdTake 8 b).map fun (x, r) => (leNat x, r)

/-- A little-endian `u32`. -/
def rdU32 : Rd ℕ := fun b => (rdTake 4 b).map fun (x, r) => (leNat x, r)

/-- `word` (`wide.rs:49-55`): a `u64` below `p`, else "noncanonical field element". -/
def rdWord : Rd Fp := fun b =>
  match rdU64 b with
  | some (v, r) => if v < P64.toNat then some (⟨UInt64.ofNat v⟩, r) else none
  | none => none

/-- `extension` (`wide.rs:57-59`): two words, `c0` then `c1`. -/
def rdExt : Rd Fp2 := fun b =>
  match rdWord b with
  | some (c0, r) => (rdWord r).map fun (c1, r') => (⟨c0, c1⟩, r')
  | none => none

/-- `n` values in order. -/
def rdMany {α : Type} (rd : Rd α) : ℕ → Rd (List α)
  | 0, b => some ([], b)
  | n + 1, b =>
    match rd b with
    | some (x, r) => (rdMany rd n r).map fun (xs, r') => (x :: xs, r')
    | none => none

/-- `Columns` (`lib.rs:20-24`; `wide.rs:108-114` builds it from a `Shape`): count, rows (physical lanes), depth. -/
structure Cols where
  count : ℕ
  rows : ℕ
  depth : ℕ

/-- `columns(shape)`. -/
def Shp.cols (s : Shp) : Cols := ⟨s.checks, s.lanes, s.codeLog⟩

/-- `Columns::index` (`lib.rs:52-58`): a `u64` below `2^depth`, else "index outside committed domain". -/
def rdIndex (g : Cols) : Rd ℕ := fun b =>
  match rdU64 b with
  | some (v, r) => if v < 2 ^ g.depth then some (v, r) else none
  | none => none

/-- `read_body` (`wide.rs:97-106`): `rows` words, the salt, `depth` digests. -/
def rdBody (g : Cols) : Rd Col := fun b =>
  match rdMany rdWord g.rows b with
  | some (w, r) =>
    match rdDig r with
    | some (s, r) => (rdMany rdDig g.depth r).map fun (p, r') => (⟨w, s, p⟩, r')
    | none => none
  | none => none

/-- `get_fold` (`wide.rs:82-88`): the U sum, then `rounds` pairs. -/
def rdFold (rounds : ℕ) : Rd FoldP := fun b =>
  match rdExt b with
  | some (m, r) =>
    (rdMany (fun b => match rdExt b with
      | some (x, r) => (rdExt r).map fun (y, r') => ((x, y), r')
      | none => none) rounds r).map fun (rs, r') => (⟨m, rs⟩, r')
  | none => none

/-- One opened later column: an index, then its body. -/
def rdOpened (g : Cols) : Rd Opened := fun b =>
  match rdIndex g b with
  | some (i, r) => (rdBody g r).map fun (c, r') => (⟨i, c⟩, r')
  | none => none

/-- **`LaterWire::read`** (`tower.rs:40-55`): the next root, the fold, `count` opened columns. -/
def rdLater (g : Cols) (rounds : ℕ) : Rd LaterP := fun b =>
  match rdDig b with
  | some (nr, r) =>
    match rdFold rounds r with
    | some (f, r) => (rdMany (rdOpened g) g.count r).map fun (cs, r') => (⟨nr, f, cs⟩, r')
    | none => none
  | none => none

/-- One BASE column: an index, the data body, the mask body. -/
def rdBaseCol (g : Cols) : Rd BaseCol := fun b =>
  match rdIndex g b with
  | some (i, r) =>
    match rdBody g r with
    | some (d, r) => (rdBody g r).map fun (m, r') => (⟨i, d, m⟩, r')
    | none => none
  | none => none

/-- **`read_base`** (`tower.rs:150-170`): the mask root, the mask target, `message_words` then `pad_words`
responses, `count` columns. -/
def rdBase (g : Cols) (msgWords padWords : ℕ) : Rd BaseP := fun b =>
  match rdDig b with
  | some (mr, r) =>
    match rdExt r with
    | some (mt, r) =>
      match rdMany rdExt msgWords r with
      | some (ms, r) =>
        match rdMany rdExt padWords r with
        | some (ps, r) => (rdMany (rdBaseCol g) g.count r).map fun (cs, r') => (⟨mr, mt, ms, ps, cs⟩, r')
        | none => none
      | none => none
    | none => none
  | none => none

/-- The later geometry of a tower (W2, W3, W4 = BASE), as `wire_shapes` gives it. -/
structure LaterGeo where
  w2 : Shp
  w3 : Shp
  w4 : Shp

/-- The suffix after the first rung: `second.read`, `third.read`, `read_base` (`tower.rs:111-113`,
`joint.rs:58-61`). -/
def rdTail (G : LaterGeo) : Rd LaterTail := fun b =>
  match rdLater G.w2.cols G.w2.rowVars b with
  | some (s, r) =>
    match rdLater G.w3.cols G.w3.rowVars r with
    | some (t, r) => (rdBase G.w4.cols G.w4.width G.w4.pads r).map fun (bs, r') => (⟨s, t, bs⟩, r')
    | none => none
  | none => none

/-- `b"HLB6BT01"` (`tower.rs:12`). -/
def towerMagic : List UInt8 := ascii "HLB6BT01"

/-- `b"HLB6BJ01"` (`joint.rs:7`). -/
def jointMagic : List UInt8 := ascii "HLB6BJ01"

/-- **`TowerWire::decode`** (`tower.rs:106-120`): the magic, a `u32` length `n`, the first opening's `n` bytes
decoded by the first rung's own decoder `fdec` (`FirstWire::decode`, abstract), the later rungs, no trailing bytes. -/
def decodeTower {FP : Type} (G : LaterGeo) (fdec : List UInt8 → Option FP) (b : List UInt8) :
    Option (FP × LaterTail) :=
  match rdTake 8 b with
  | some (m, r) =>
    if m = towerMagic then
      match rdU32 r with
      | some (n, r) =>
        match rdTake n r with
        | some (first, r) =>
          match fdec first with
          | some fp =>
            match rdTail G r with
            | some (t, []) => some (fp, t)
            | _ => none
          | none => none
        | none => none
      | none => none
    else none
  | none => none

/-- J's geometry: the source shape and the later rungs. -/
structure JointGeo where
  src : Shp
  later : LaterGeo

/-- `ordinary_payload_bytes` (`joint.rs:70-79`) plus the magic: the exact length `JointWire::new` fixes. -/
def jointWireLen (J : JointGeo) : ℕ :=
  let nonterminal := fun s : Shp => s.checks * (8 + 32 + 8 * s.lanes + 32 * s.codeLog) + 16 * s.maskWords + 32
  let b := J.later.w4
  let column := 32 + 8 * b.lanes + 32 * b.codeLog
  8 + (nonterminal J.src + nonterminal J.later.w2 + nonterminal J.later.w3
    + 32 + 16 + 16 * (b.width + b.pads) + b.checks * (8 + 2 * column))

/-- **`JointWire::decode`** (`joint.rs:54-64`): the exact length, the magic, the source rung as a `LaterWire` (handed
to the first rung), the later rungs, no trailing bytes. -/
def decodeJoint (J : JointGeo) (b : List UInt8) : Option (LaterP × LaterTail) :=
  if b.length = jointWireLen J then
    match rdTake 8 b with
    | some (m, r) =>
      if m = jointMagic then
        match rdLater J.src.cols J.src.rowVars r with
        | some (f, r) =>
          match rdTail J.later r with
          | some (t, []) => some (f, t)
          | _ => none
        | none => none
      else none
    | none => none
  else none

/-! ## Field helpers, as the Rust computes them -/

/-- `canonical` (`wide_claim.rs:34-36`). -/
def canon (x : Fp2) : Bool := decide (x.c0.v.toNat < P64.toNat) && decide (x.c1.v.toNat < P64.toNat)

/-- `Fp2::double`. -/
def dbl (x : Fp2) : Fp2 := x.add x

/-- `Fp::two_adic_root(k)` (`field.rs:86-91`). -/
def twoAdicRoot (k : ℕ) : Fp := (Fp.pow ⟨7⟩ ((P64 - 1) >>> 32)).pow (UInt64.ofNat (2 ^ (32 - k)))

/-- The coset generator `GENERATOR = 7`. -/
def cosetGen : Fp := ⟨7⟩

/-- The evaluation point of position `at` on a domain of `2^codeLog` (`bat.rs:137`, `row_fold.rs:918`). -/
def evalPt (codeLog pos : ℕ) : Fp := cosetGen.mul ((twoAdicRoot codeLog).pow (UInt64.ofNat pos))

/-- `eq(point, index)` (`wide_claim.rs:259-264`): `point[0]` weighs the TOP bit. -/
def eqW (point : List Fp2) (index : ℕ) : Fp2 :=
  (point.zipIdx.foldl (fun acc (x, i) =>
    let bit := (index >>> (point.length - i - 1)) % 2
    acc.mul (if bit = 0 then Fp2.one.sub x else x)) Fp2.one)

/-- `shrink` (`row_fold.rs:639-646`): the top half folded onto the bottom, `l + x·(r − l)`. -/
def shrink (v : List Fp2) (x : Fp2) : List Fp2 :=
  let h := v.length / 2
  List.zipWith (fun l r => l.add (x.mul (r.sub l))) (v.take h) (v.drop h)

/-- `dot` (`tower.rs:340-344`). -/
def dot (c v : List Fp2) : Fp2 := (List.zip c v).foldl (fun s (x, y) => s.add (x.mul y)) Fp2.zero

/-- `v, v·z, v·z², …` (`n` terms; `add_powers`' increments, `bat.rs:48-53`). -/
def powSeq (v : Fp2) (z : Fp) : ℕ → List Fp2
  | 0 => []
  | n + 1 => v :: powSeq (v.mulBase z) z n

/-- Elementwise sum of two equal-length lists. -/
def vadd (a b : List Fp2) : List Fp2 := List.zipWith Fp2.add a b

/-- `generator_at` (`row_fold.rs:895-921`): `m(z) + (zⁿ − 1)·p(z)` at position `index`, by Horner; its refusals. -/
def generatorAt (msg pads : List Fp2) (codeLog index : ℕ) : Option Fp2 :=
  let n := msg.length
  if isPow2 n && !pads.isEmpty && decide (n + pads.length + 2 ≤ 2 ^ codeLog) && decide (index < 2 ^ codeLog)
      && decide (codeLog ≤ 32) then
    if (msg ++ pads).all canon then
      let z := evalPt codeLog index
      let horner := fun v : List Fp2 => v.foldr (fun c x => (x.mulBase z).add c) Fp2.zero
      some ((horner msg).add ((horner pads).mulBase ((z.pow (UInt64.ofNat n)).sub Fp.one)))
    else none
  else none

/-! ## The transcript steps -/

section Steps

variable (H : HIn → Dig)

/-- `draw_field` (`bat.rs:40-46`): a zero draw is refused unless the /2 policy allows it. -/
def drawField (t : Tr) (allowZero : Bool) : Option (Fp2 × Tr) :=
  let r := t.challengeFp2 H
  if !allowZero && r.1.isZero then none else some r

/-- `n` draws in order. -/
def drawFields : Tr → ℕ → Bool → Option (List Fp2 × Tr)
  | t, 0, _ => some ([], t)
  | t, n + 1, z =>
    match drawField H t z with
    | some (w, t) => (drawFields t n z).map fun (ws, t') => (w :: ws, t')
    | none => none

/-- `advance` (`row_fold.rs:625-637`): the message canonical, absorbed, `x` drawn (canonical), the next target
`c + x·(l + x·q)` with `l = T − 2c − q`. -/
def advance (m : Fp2 × Fp2) (target : Fp2) (t : Tr) : Option (Fp2 × Fp2 × Tr) :=
  if canon m.1 && canon m.2 then
    let t := t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]
    let r := t.challengeFp2 H
    if canon r.1 then
      let lin := (target.sub (dbl m.1)).sub m.2
      some (r.1, m.1.add (r.1.mul (lin.add (r.1.mul m.2))), r.2)
    else none
  else none

/-- The fold rounds: each `advance`, then `shrink` of the coefficients. Returns the point (in round order), the final
target, the transcript and the folded coefficients. -/
def foldRounds : List (Fp2 × Fp2) → List Fp2 → Fp2 → Tr → List Fp2 → Option (List Fp2 × Fp2 × Tr × List Fp2)
  | [], pt, tgt, t, c => some (pt, tgt, t, c)
  | m :: ms, pt, tgt, t, c =>
    match advance H m tgt t with
    | some (x, tgt', t') => foldRounds ms (pt ++ [x]) tgt' t' (shrink c x)
    | none => none

/-- `authenticate` (`native.rs:542-562`): the position on the domain, the column's length and the path's depth, every
word canonical, then the salted leaf's path to the root under the role's tag. -/
def authenticate (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) : Bool :=
  decide (pos < s.domain) && decide (c.words.length = s.lanes) && decide (c.path.length = s.codeLog)
    && c.words.all (fun w => decide (w.v.toNat < P64.toNat))
    && verifyColumn H (tags s.role) s.codeLog s.lanes root pos c.words c.salt c.path

/-- The `[re, im]` pairs of a column's words (`chunks_exact(2)`). -/
def pairsOf : List Fp → List Fp2
  | a :: b :: r => ⟨a, b⟩ :: pairsOf r
  | _ => []

/-- One later column's `GeneratorTarget` (`tower.rs:196-207`): `folded_source = Σ_i eq(ρ, i)·row_i(at)` and `U(at)`. -/
def genTarget (rowW : List Fp2) (rows : ℕ) (c : Col) : Option (Fp2 × Fp2) :=
  let ps := pairsOf c.words
  if rows < ps.length then
    some ((List.zip rowW (ps.take rows)).foldl (fun s (w, r) => s.add (r.mul w)) Fp2.zero, ps.getD rows Fp2.zero)
  else none

/-- One position's batching step of `draws` (`bat.rs:72-77`): two draws `a`, `u`; the target gains
`a·folded_source + u·U`. -/
def drawStep (allowZero : Bool) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (g : ℕ × Fp2 × Fp2) :
    Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr) :=
  match acc with
  | some (tg, ps, t) =>
    match drawField H t allowZero with
    | some (a, t) =>
      match drawField H t allowZero with
      | some (u, t) => some ((tg.add (a.mul g.2.1)).add (u.mul g.2.2), ps ++ [(g.1, a, u)], t)
      | none => none
    | none => none
  | none => none

/-- `draws` (`bat.rs:61-83`): the label, the scalar, then `(a, u)` per position; the batched target. -/
def draws (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (allowZero : Bool) :
    Option (Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) :=
  match drawField H (t.absorb H label (ascii "scalar,ordered-source-and-u")) allowZero with
  | some (sc, t) =>
    (gens.foldl (drawStep H allowZero) (some (target.mul sc, [], t))).map fun (tg, ps, t) => (sc, tg, ps, t)
  | none => none

end Steps

/-- `generator_weights` (`bat.rs:103-148`) with `bat_kernel::generator_message_with` computed directly:
`[Σ a·zⁱ (n words) | Σ a·(zⁿ−1)·zʲ (pads) | Σ u·zʲ (mask words) | Σ u·(zⁿ−1)·zʲ (pads) | 0 …]` on the next rung's
`rows·width` cells. Refused unless the NTT tables cover the source domain, the U part fits, every position is on the
domain. -/
def generatorWeights (nttLog : ℕ) (src : Shp) (maskWords : ℕ) (nxt : Shp) (pairs : List (ℕ × Fp2 × Fp2)) :
    Option (List Fp2) :=
  let n := src.width
  let uEnd := n + src.pads + maskWords
  let cells := nxt.rows * nxt.width
  if src.codeLog ≤ nttLog && uEnd + src.pads ≤ cells && pairs.all (fun p => decide (p.1 < src.domain)) then
    let zero := fun k => List.replicate k Fp2.zero
    let acc := fun (k : ℕ) (f : ℕ × Fp2 × Fp2 → Fp × Fp2) =>
      pairs.foldl (fun s p => let (z, v) := f p; vadd s (powSeq v z k)) (zero k)
    let div := fun z : Fp => (z.pow (UInt64.ofNat n)).sub Fp.one
    let msgW := acc n fun p => let z := evalPt src.codeLog p.1; (z, p.2.1)
    let padW := acc src.pads fun p => let z := evalPt src.codeLog p.1; (z, p.2.1.mulBase (div z))
    let uW := acc maskWords fun p => let z := evalPt src.codeLog p.1; (z, p.2.2)
    let uPadW := acc src.pads fun p => let z := evalPt src.codeLog p.1; (z, p.2.2.mulBase (div z))
    some (msgW ++ padW ++ uW ++ uPadW ++ zero (cells - (uEnd + src.pads)))
  else none

/-- `add_mask_target` (`bat.rs:150-156`) on the U words: `+ scalar` at 0, `+ scalar·x_i` at `1 + 2i`,
`+ scalar·x_i²` at `2 + 2i`. -/
def maskTargetAdd (point : List Fp2) (scalar : Fp2) : List Fp2 :=
  scalar :: point.flatMap fun x => [scalar.mul x, scalar.mul (x.mul x)]

/-- Add `d` into the prefix of `w` (the rest unchanged). -/
def addPrefix (w d : List Fp2) : List Fp2 :=
  vadd (w.take d.length) d ++ w.drop d.length

/-! ## A later rung and BASE -/

/-- A transition: the source rung and the next rung (`Transition`, `tower.rs:25-29`). -/
structure Trans where
  src : Shp
  nxt : Shp

section Rungs

variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- `start`'s absorbs before `ε` (`tower.rs:60-64`): both shapes, the source root, the incoming target, the U sum. -/
def laterT0 (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : Tr :=
  ((((b.tr.absorb H (ascii "b6b-later-fold-source") T.src.bytes).absorb H (ascii "b6b-later-fold-destination")
    T.nxt.bytes).absorb H (ascii "b6b-later-fold-data-and-u-root") root.toList).absorbFp2 H
    (ascii "b6b-later-fold-batched-target") [b.target]).absorbFp2 H (ascii "b6b-later-fold-u-sum") [p.fold.maskSum]

/-- `padded_coefficients` (`tower.rs:244-257`): the incoming weights, zero-extended to `2^k` rows. -/
def padded (s : Shp) (w : List Fp2) : List Fp2 := w ++ List.replicate (2 ^ s.rowVars * s.width - s.rows * s.width) Fp2.zero

/-- The opened columns at the drawn positions (`tower.rs:196-208`): each at its position, authenticated against the
source root, giving its `GeneratorTarget` (`folded_source`, `U(at)`) under the row weights `eq(ρ, i)`. -/
def laterCols (T : Trans) (root : Dig) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    Option (List (ℕ × Fp2 × Fp2)) :=
  (List.zip pos cols).mapM fun x => do
    guard (x.1 = x.2.pos)
    guard (authenticate H tags T.src root x.1 x.2.col = true)
    let fu ← genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows x.2.col
    pure (x.1, fu.1, fu.2)

/-- The absorbs after the columns (`tower.rs:209-213`): the scalar target, then each position and its two targets. -/
def laterT3 (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : Tr :=
  gens.foldl (fun t g =>
    (t.absorbU64 H (ascii "b6b-later-old-index") (UInt64.ofNat g.1)).absorbFp2 H (ascii "b6b-later-old-targets")
      [g.2.1, g.2.2]) (t.absorbFp2 H (ascii "b6b-later-scalar-target") [ptarget])

/-- The outgoing weights (`tower.rs:221-232`): the generator weights, plus `scalar·ε` times the folded coefficients
on the data cells, plus `add_mask_target` on the U words. -/
def laterWeights (s : Shp) (w coeff point : List Fp2) (sc eps : Fp2) : List Fp2 :=
  let w := addPrefix w (coeff.map fun c => c.mul (sc.mul eps))
  w.take (s.width + s.pads) ++ addPrefix (w.drop (s.width + s.pads)) (maskTargetAdd point sc)

/-- **`Transition::replay`** (`tower.rs:157-241`), on the source root and the incoming batch. -/
def replay (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : Option Batch := do
  guard (p.fold.rounds.length = T.src.rowVars)
  -- `start` (`tower.rs:48-68`)
  guard (b.width = T.src.width ∧ b.rows = T.src.rows)
  guard (canon p.fold.maskSum = true)
  let (eps, t) ← drawField H (laterT0 H T root b p) b.allowZero
  -- `padded_coefficients`, then the rounds (`advance`, `shrink`)
  guard (b.weights.length = T.src.rows * T.src.width)
  let (point, ptarget, t, coeff) ←
    foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul b.target)) t (padded T.src b.weights)
  -- `positions` (`tower.rs:70-73`)
  let (pos, t) ← (t.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
    H T.src.checks T.src.domain
  guard (pos.length = p.cols.length)
  let gens ← laterCols H tags T root point pos p.cols
  let (sc, dtarget, pairs, t) ← draws H (laterT3 H t ptarget gens) (ascii "b6b-later-bat-weights") ptarget gens
    b.allowZero
  let w ← generatorWeights nttLog T.src T.src.maskWords T.nxt pairs
  pure ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w coeff point sc eps, dtarget, t, b.allowZero⟩

/-- **`verify_base`** (`tower.rs:404-447`, with `base_start` and `base_positions`): the λ line, the masked responses,
the claim check `mask_target + λ·target = ⟨weights, message_response⟩`, and at each position the two authenticated
columns with `λ·data(at) + mask(at) = generator_at(responses)(at)`. Returns the terminal transcript. -/
def verifyBase (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : Option Tr := do
  guard (s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width)
  guard (canon p.maskTarget = true)
  let t := b.tr.absorb H (ascii "b6b-base-geometry") s.bytes
  let t := t.absorb H (ascii "b6b-base-data-root") root.toList
  let t := t.absorb H (ascii "b6b-base-independent-mask-root") p.maskRoot.toList
  let t := t.absorbFp2 H (ascii "b6b-base-targets") [b.target, p.maskTarget]
  let (lam, t) ← drawField H t b.allowZero
  guard (p.msg.length = s.width ∧ p.pads.length = s.pads)
  guard ((p.msg ++ p.pads).all canon = true)
  let t := t.absorbFp2 H (ascii "b6b-base-masked-message") p.msg
  let t := t.absorbFp2 H (ascii "b6b-base-masked-pads") p.pads
  let (pos, t) ← t.challengeIndices H s.checks s.domain
  guard (pos.length = p.cols.length)
  guard (p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg)
  let _ ← (List.zip pos p.cols).mapM fun (q, c) => do
    guard (q = c.pos)
    guard (authenticate H tags s root q c.data = true)
    guard (authenticate H tags (s.withRole .baseMask) p.maskRoot q c.mask = true)
    let d : Fp2 := ⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩
    let m : Fp2 := ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩
    let r ← generatorAt p.msg p.pads s.codeLog q
    guard ((d.mul lam).add m = r)
    pure ()
  pure t

/-- **The later chain** (`tower.rs:745-751`, `joint.rs:231-235`): W2 → W3 on the W2 root, W3 → BASE on the W3 root,
BASE on the BASE root; from the first rung's W2 batch. Returns the terminal transcript. -/
def laterChain (G : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) : Option Tr := do
  let b3 ← replay H tags nttLog ⟨G.w2, G.w3⟩ w2Root b2 p.second
  let b4 ← replay H tags nttLog ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third
  verifyBase H tags G.w4 p.third.nextRoot b4 p.base

end Rungs

/-! ## The binds, the child transcripts, the terminal absorb -/

section Bind

variable (H : HIn → Dig)

/-- `absorb_terminal` (`tower.rs:881-884`): the parent absorbs the child's terminal state and draw counter. -/
def absorbTerminal (parent terminal : Tr) : Tr :=
  (parent.absorb H (ascii "b6b-checked-tower-terminal") terminal.state.toList).absorbU64 H
    (ascii "b6b-checked-tower-draws") terminal.counter

/-- **The block's bind** (`source.rs:250-271`, `publications` `:274-292`) on the CLONE of the outer transcript:
refused without a profile key; absorbs both roots and both value lists, draws one weight per claim; then the
native-tower anchor `new_tagged("b6b-source-bat-outer-anchor", K_open)` absorbs the profile key, the clone's state
and its draw counter. Returns the clone, `bound.parent` and the draws. -/
def bindBlock (kOpen : Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (allowZero : Bool) :
    Option (Tr × Dig × List Fp2) := do
  let key ← outer.key
  let t := outer.absorb H (ascii "b6b-source-bat-a-root") aRoot.toList
  let t := t.absorb H (ascii "b6b-source-bat-h-root") hRoot.toList
  let t := t.absorbFp2 H (ascii "b6b-source-bat-a-values") va
  let t := t.absorbFp2 H (ascii "b6b-source-bat-h-values") vh
  let (ws, t) ← drawFields H t (va.length + vh.length) allowZero
  let anchor := Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") kOpen
  let anchor := anchor.absorb H (ascii "b6b-outer-profile-key") key.toList
  let anchor := anchor.absorb H (ascii "b6b-outer-state") t.state.toList
  let anchor := anchor.absorbU64 H (ascii "b6b-outer-counter") t.counter
  pure (t, anchor.state, ws)

/-- **The block tower's child digest** (`Tower::context`, `tower.rs:555-564`): `new_tagged("b6b-native-tower-plan",
K_open)` absorbs `bound.parent`, then W3's and W4's shapes; its state is the first rung's parent. -/
def context (kOpen : Dig) (G : LaterGeo) (parent : Dig) : Dig :=
  let t := Tr.newTagged H (ascii "b6b-native-tower-plan") kOpen
  let t := t.absorb H (ascii "b6b-tower-parent") parent.toList
  let t := t.absorb H (ascii "b6b-tower-w3-geometry") G.w3.bytes
  (t.absorb H (ascii "b6b-tower-w4-geometry") G.w4.bytes).state

/-- One term of a J site claim, as `bind` absorbs it (`joint.rs:103-111`). -/
structure TermJ where
  row : ℕ
  column : ℕ
  log : ℕ
  coef : Fp2
  point : Option (List Fp2)

/-- A J site claim: whether its layout is J's, its kind (`some o` for `ClaimKind::Site(o)`), its value, its terms. -/
structure SiteJ where
  layoutOk : Bool
  kind : Option ℕ
  value : Fp2
  terms : List TermJ

/-- The absorbs of one J site (`joint.rs:100-111`). -/
def absorbSite (t : Tr) (o : ℕ) (c : SiteJ) : Tr :=
  let t := t.absorbU64 H (ascii "joint-classifier-final-site") (UInt64.ofNat o)
  let t := t.absorbFp2 H (ascii "joint-classifier-final-value") [c.value]
  let t := t.absorbU64 H (ascii "joint-classifier-final-part-count") (UInt64.ofNat c.terms.length)
  c.terms.foldl (fun t m =>
    let t := t.absorbU64 H (ascii "joint-classifier-term-row") (UInt64.ofNat m.row)
    let t := t.absorbU64 H (ascii "joint-classifier-term-column") (UInt64.ofNat m.column)
    let t := t.absorbU64 H (ascii "joint-classifier-term-log") (UInt64.ofNat m.log)
    let t := t.absorbFp2 H (ascii "joint-classifier-term-coefficient") [m.coef]
    let t := t.absorbU64 H (ascii "joint-classifier-term-is-evaluation") (if m.point.isSome then 1 else 0)
    t.absorbFp2 H (ascii "joint-classifier-term-point") (m.point.getD [])) t

/-- `JOINT_OPENING` (`joint.rs:13`). -/
def jointOpening : String := "hashline-zk-mr1/b6b-joint-classifier-boundary-opening-dev-only/1"

/-- **J's bind** (`joint.rs:90-131`) on the CLONE of the outer transcript: refused without a profile key, unless
there are exactly `evalSites` claims, each of J's layout and of kind `Site(ordinal)` with a canonical value; absorbs
the root, the count, every site; draws one weight per site with zero ALLOWED; then the CHILD transcript
`new_tagged(JOINT_OPENING, K_joint)` absorbs the profile key, the clone's state and draw counter, the root and the four
shapes. Returns the clone, the child and the draws. -/
def bindJoint (kJoint : Dig) (J : JointGeo) (evalSites : ℕ) (outer : Tr) (root : Dig) (sites : List SiteJ) :
    Option (Tr × Tr × List Fp2) := do
  let key ← outer.key
  guard (sites.length = evalSites)
  let t := outer.absorb H (ascii "joint-classifier-final-source-root") root.toList
  let t := t.absorbU64 H (ascii "joint-classifier-final-site-count") (UInt64.ofNat sites.length)
  let t ← sites.zipIdx.foldlM (fun t (c, o) => do
    guard (c.layoutOk = true ∧ c.kind = some o)
    guard (canon c.value = true)
    pure (absorbSite H t o c)) t
  let (ws, t) ← drawFields H t sites.length true
  let ch := Tr.newTagged H (ascii jointOpening) kJoint
  let ch := ch.absorb H (ascii "joint-classifier-outer-key") key.toList
  let ch := ch.absorb H (ascii "joint-classifier-outer-anchor") t.state.toList
  let ch := ch.absorbU64 H (ascii "joint-classifier-outer-draw-count") t.counter
  let ch := ch.absorb H (ascii "joint-classifier-bound-source") root.toList
  let ch := ch.absorb H (ascii "joint-classifier-source-shape") J.src.bytes
  let ch := ch.absorb H (ascii "joint-classifier-w2-shape") J.later.w2.bytes
  let ch := ch.absorb H (ascii "joint-classifier-w3-shape") J.later.w3.bytes
  let ch := ch.absorb H (ascii "joint-classifier-w4-shape") J.later.w4.bytes
  pure (t, ch, ws)

end Bind

/-! ## The two forms of `verify_attached`, with the first rung abstract -/

/-- **The block tower's first rung (abstract; D89)**, over its decoded proof type `FP`: the wire decoder
(`FirstWire::decode(bytes, a_root, h_root)`, `multiproof/src/wide.rs:155-192`, which Merkle-expands the A/H columns
against the two roots), the W2 root it carries (`Rung::w2_root`), and the replay: from the context digest, the bind's
draws and the two roots, the W2 batch (`Batch::with_zero_policy`, `Geometry::replay_first`,
`PendingSwitch::batch_next_with`), or `none`. -/
structure FirstBlock (FP : Type) where
  decode : Dig → Dig → List UInt8 → Option FP
  w2Root : FP → Dig
  replay : Dig → List Fp2 → Dig → Dig → FP → Option Batch

/-- **J's first rung (abstract; D89).** From the child transcript, the bind's draws, J's root and the decoded source
rung: the W2 batch, or `none` (`Batch::single`, `JointTower::replay_first`). The W2 root is the rung's `next_root`. -/
abbrev FirstJoint := Tr → List Fp2 → Dig → LaterP → Option Batch

/-- The block tower's verifier-owned constants. -/
structure BlockCfg where
  later : LaterGeo
  allowZero : Bool
  kOpen : Dig
  nttLog : ℕ

section Verify

variable (H : HIn → Dig) (tags : Role → MTag)

/-- **`block_compact::verify` restricted as stated**: `TowerWire::decode`, then `Tower::verify_attached`: bind on the
clone, the child digest, the first rung, the later chain, the terminal absorb; the result replaces the outer
transcript (`tower.rs:857-879`). -/
def towerVerify {FP : Type} (C : BlockCfg) (first : FirstBlock FP) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (bytes : List UInt8) : Option Tr := do
  let (fp, tail) ← decodeTower C.later (first.decode aRoot hRoot) bytes
  let (trial, parent, ws) ← bindBlock H C.kOpen outer aRoot hRoot va vh C.allowZero
  let b2 ← first.replay (context H C.kOpen C.later parent) ws aRoot hRoot fp
  let terminal ← laterChain H tags C.nttLog C.later (first.w2Root fp) b2 tail
  pure (absorbTerminal H trial terminal)

/-- J's verifier-owned constants. -/
structure JointCfg where
  geo : JointGeo
  evalSites : ℕ
  kJoint : Dig
  nttLog : ℕ

/-- **`JointWire::decode`, then `JointTower::verify_attached`** (`joint.rs:226-239`): bind on the clone (with its
child transcript), the first rung, the later chain, the terminal absorb. -/
def jointVerify (C : JointCfg) (first : FirstJoint) (outer : Tr) (root : Dig) (sites : List SiteJ)
    (bytes : List UInt8) : Option Tr := do
  let (fr, tail) ← decodeJoint C.geo bytes
  let (trial, child, ws) ← bindJoint H C.kJoint C.geo C.evalSites outer root sites
  let b2 ← first child ws root fr
  let terminal ← laterChain H tags C.nttLog C.geo.later fr.nextRoot b2 tail
  pure (absorbTerminal H trial terminal)

end Verify

end ZK60.B6b.TowerExec
