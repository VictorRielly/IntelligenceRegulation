/-
D63 for profile J (`w16b6j-dev-v1`), lane J1: the GEOMETRY of a B6b attached tower, generic, with the installed /2
block tower as an instance. Definitions only; the lemmas are sanity checks of the installed numbers, by `decide`.

Read 2026-12-01 at head 974aab818 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed; the
reading record with every number and line is `results/zk60_claude_lean_j1_20261201/J1_READING_RECORD.md`):
* `wide/row_fold/native.rs:208-232` (a rung's `Shape` accessors), `:286-291` (`row_variables`, `fold_mask_words`),
  `:338-370` (`Geometry::from_layouts`, the first rung of the block tower);
* `wide/row_fold/switch.rs:24-67` (`switch::Geometry::new`: the row count of the next rung);
* `wide/wide_claim.rs:48-82` (`Layout::new`: rows of a source; `mask_pair`), `:297-306` (`RowUnion`);
* `wide/row_fold/native/tower.rs:31-46` (`Transition::new`), `:486-535` (`Tower::new`, `allow_zero_draws`,
  `wire_shapes`);
* `hashline/src/private_block/block_compact.rs:48-87` (`policy`, `schedules`, `tower_at`: the installed block tower,
  /1 and /2), `:182-215` (`classifier_tower_error`, `tower_error_of`: the per-block allowance).

What is modelled: the numbers a rung carries (`Rung`), a tower as its list of rungs (`TowerGeom`: the source rung, the
code-switched middle rungs, BASE), the integer arithmetic from which the Rust derives a source's rows, the next rung's
rows and the fold rounds (`layoutRows`, `switchRows`, `rowVars`; `TowerGeom.consistent` checks an instance against
them), and the accounting's allowance for one tower as an exact rational (`TowerGeom.allowance`, the Rust's `f64`
formula without rounding). NOTHING about the codes, folds, Merkle trees or transcripts of the rungs is modelled here:
that is lanes J2 (soundness), J3 (zero knowledge) and J5 (the executable verifier).

The first rung's numbers are separate definitions (`firstRungV2` here, `ZK60.J.sourceRung` in `JGeom.lean`), marked,
because D89's second step (a denser first fold or a narrower first stage) would change them. The suffix W2, W3, BASE
is expected to stay. Nothing below assumes arity 2 or three rungs: `mids` is a list.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ZK60.B6b

/-! ## A rung and a tower -/

/-- One rung of a B6b tower, as the verifier-owned `Shape` carries it (`wide/row_fold/native.rs:208-232`). -/
structure Rung where
  /-- data words per row (`Shape::width`) -/
  width : ℕ
  /-- fresh Reed–Solomon pad words per row (`PadPolicy::words_per_row`) -/
  pads : ℕ
  /-- opened columns (`PadPolicy::sample_count`, `Shape::checks`) -/
  checks : ℕ
  /-- log₂ of the evaluation domain (`Shape::depth`, the `code_log`) -/
  codeLog : ℕ
  /-- logical rows committed on this rung (`Shape::logical_rows`); at the block tower's source rung, the rows of the
  union of A and H (`RowUnion`, `wide_claim.rs:297-306`) -/
  rows : ℕ
  /-- rounds of the eq-weighted row fold that leaves this rung (`row_variables`, `wire_shapes().fold_rounds`);
  `0` at BASE, whose λ line the accounting counts separately -/
  foldRounds : ℕ
  deriving DecidableEq, Repr

/-- A tower: its committed sources, its source rung, the code-switched middle rungs (W2, W3 at the installed
profiles) and BASE, in the order the verifier replays them (`tower.rs:878-896`, `tower/joint.rs:226-239`). -/
structure TowerGeom where
  /-- logical rows of each committed source, in the order the tower binds their roots: `[A, H]` for a block
  (`source.rs:250-271`), `[J]` for J (`tower/joint.rs:90-159`) -/
  sources : List ℕ
  /-- the source rung: the first, masked, eq-weighted fold runs on it -/
  first : Rung
  /-- the code switches between the source rung and BASE -/
  mids : List Rung
  /-- BASE: one row, opened against its own independent mask -/
  base : Rung
  /-- the /2 draw policy: a zero batching or fold draw is accepted, not refused (`bat.rs:39-45`,
  `tower.rs:502-505`; J: `tower/joint.rs:117`, `:119`, `:137`) -/
  allowZero : Bool
  deriving DecidableEq, Repr

/-- Every rung, in replay order. -/
def TowerGeom.rungs (g : TowerGeom) : List Rung := g.first :: g.mids ++ [g.base]

/-- The rungs that a row fold leaves (all but BASE): `wire_shapes().fold_rounds` lists their rounds. -/
def TowerGeom.folded (g : TowerGeom) : List Rung := g.first :: g.mids

/-- `wire_shapes().fold_rounds` (`tower.rs:511-534`, `tower/joint.rs:60-68`). -/
def TowerGeom.foldRounds (g : TowerGeom) : List ℕ := g.folded.map Rung.foldRounds

/-! ## The integer arithmetic the Rust derives the geometry from -/

/-- Bit length with a 64-step budget (`usize::BITS`): `bitLen n` is the number of binary digits of `n`. -/
def bitLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else bitLenAux fuel (n / 2) + 1

/-- `usize::BITS - n.leading_zeros()` for `n < 2^64`. -/
def bitLen (n : ℕ) : ℕ := bitLenAux 64 n

/-- `Shape::row_variables` (`native.rs:286-288`): `BITS - (rows - 1).leading_zeros()`, i.e. `⌈log₂ rows⌉`. -/
def rowVars (rows : ℕ) : ℕ := bitLen (rows - 1)

/-- `Shape::fold_mask_words` (`native.rs:289-291`): the first fold's mask words, `1 + 2·row_variables`. -/
def foldMaskWords (rows : ℕ) : ℕ := 1 + 2 * rowVars rows

/-- `usize::div_ceil` for a positive divisor. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `wide_claim.rs:48-58` (`Layout::new`): a source of `messageWords` words and `sites` evaluation sites, each with
its mask pair, in rows of `2^widthLog` words. -/
def layoutRows (widthLog messageWords sites : ℕ) : ℕ := ceilDiv (messageWords + 2 * sites) (2 ^ widthLog)

/-- `switch.rs:46-50` (`switch::Geometry::new`): the rows of the next rung, from the source width, the carried
source pads and the auxiliary words (`fold_mask_words + pads`, `tower.rs:33-39`, `native.rs:356-360`). -/
def switchRows (srcWidth srcPads aux nextWidth : ℕ) : ℕ := ceilDiv (srcWidth + srcPads + aux) nextWidth

/-- The rows the Rust derives for the rung after `r`, of data width `nextWidth`. -/
def Rung.nextRows (r : Rung) (nextWidth : ℕ) : ℕ :=
  switchRows r.width r.pads (foldMaskWords r.rows + r.pads) nextWidth

/-- Consecutive pairs of a list. -/
def pairs {α : Type} : List α → List (α × α)
  | a :: b :: t => (a, b) :: pairs (b :: t)
  | _ => []

/-- An instance agrees with the Rust's own derivations: the source rung holds the sources' rows; each folded rung's
rounds are its `row_variables`; each next rung's rows are `switch::Geometry`'s; BASE has one row (`tower.rs:488`,
`tower/joint.rs:56`) and no fold rounds. -/
def TowerGeom.consistent (g : TowerGeom) : Bool :=
  g.first.rows == g.sources.sum
  && g.folded.all (fun r => r.foldRounds == rowVars r.rows)
  && (pairs g.rungs).all (fun p => p.2.rows == p.1.nextRows p.2.width)
  && g.base.rows == 1 && g.base.foldRounds == 0

/-- Every rung has at least as many pads as opened columns (the premise of the coin-shift hiding argument, plan
§3), and its padded row fits the domain. -/
def TowerGeom.padded (g : TowerGeom) : Bool :=
  g.rungs.all (fun r => r.checks ≤ r.pads && r.width + r.pads ≤ 2 ^ r.codeLog)

/-! ## The accounting's allowance for one tower

`block_compact.rs:193-215` (`tower_error_of`, the block tower) and `token_io/classify_joint.rs:36-55` (`joint_error`,
J) compute the same sum: at each rung the δ/2 column term `(1 − (e + 1)/N)^t` with `N = 2^code_log`,
`K = width + pads`, `e = ⌊(N − K)/2⌋`, counted twice (folded source and U) at every folded rung and once at BASE; one
line `N/p²` per fold round and BASE's λ line `2^code_log(BASE)/p²`; and the carried `4096/p²`. The Rust's `K` is the
code's DIMENSION (`m(z) + (zⁿ − 1)p(z)` has degree `< width + pads`); `rs_proximity_half` takes the DEGREE bound, so
J2 instantiates it at `K − 1`. -/

/-- `e = ⌊(N − K)/2⌋`. -/
def Rung.radius (r : Rung) : ℕ := (2 ^ r.codeLog - (r.width + r.pads)) / 2

/-- `(1 − (e + 1)/N)^t`. -/
def Rung.columnMiss (r : Rung) : ℚ := (1 - ((r.radius + 1 : ℕ) : ℚ) / ((2 ^ r.codeLog : ℕ) : ℚ)) ^ r.checks

/-- The fold lines of a tower, in units of `1/p²`: `Σ rounds·2^code_log` over the folded rungs, BASE's λ line, and
the carried 4096 (`block_compact.rs:212-214`, `classify_joint.rs:40-53`). -/
def TowerGeom.lineCount (g : TowerGeom) : ℕ :=
  (g.folded.map fun r => r.foldRounds * 2 ^ r.codeLog).sum + 2 ^ g.base.codeLog + 4096

/-- One tower's allowance with `fieldSq = p²`. -/
def TowerGeom.allowance (g : TowerGeom) (fieldSq : ℚ) : ℚ :=
  2 * (g.folded.map Rung.columnMiss).sum + g.base.columnMiss + (g.lineCount : ℚ) / fieldSq

/-! ## The installed /2 block tower (`block_compact.rs:71-87`, revision 2) -/

/-- **THE FIRST RUNG OF THE /2 BLOCK TOWER — D89 may change these numbers.** `Geometry::from_layouts(union,
policy(275), 21, 1 << 15, …)` (`block_compact.rs:78`): rows of `2^20` words, 275 pads and 275 opened columns, code
`2^21`; the union of A (36 rows) and H (40 rows) is 76 rows, so the first fold has 7 rounds
(`block_compact.rs:307-309`). -/
def firstRungV2 : Rung :=
  { width := 2 ^ 20, pads := 275, checks := 275, codeLog := 21, rows := 76, foldRounds := 7 }

/-- W2 in /2: `2^15` wide, `policy(138)`, code `2^18` (`block_compact.rs:72-73`, `:77-78`, test `:292`); 33 rows
(`:293`, `:311`), 6 fold rounds (`:294`, `:307`). -/
def w2V2 : Rung :=
  { width := 2 ^ 15, pads := 138, checks := 138, codeLog := 18, rows := 33, foldRounds := 6 }

/-- W3: `Code { width: 1024, policy: policy(120), code_log: 15 }` (`block_compact.rs:80`); 33 rows and 6 fold
rounds (derived; `consistent` checks them). -/
def w3V2 : Rung :=
  { width := 1024, pads := 120, checks := 120, codeLog := 15, rows := 33, foldRounds := 6 }

/-- BASE: `Code { width: 2048, policy: policy(120), code_log: 16 }` (`block_compact.rs:81`); one row. -/
def baseV2 : Rung :=
  { width := 2048, pads := 120, checks := 120, codeLog := 16, rows := 1, foldRounds := 0 }

/-- A's and H's mask bases and evaluation sites in /2 (`block_compact.rs:58`, `:187-188`): `2280·2^14` words and
111 sites, `2516·2^14` words and 44 sites, in rows of `2^20` words. -/
def blockSourcesV2 : List ℕ := [layoutRows 20 (2280 * 2 ^ 14) 111, layoutRows 20 (2516 * 2 ^ 14) 44]

/-- The installed /2 block tower: sources A and H, the marked first rung, W2, W3, BASE; zero draws allowed
(`tower_at(…, true)`, `block_compact.rs:86`). -/
def blockTowerV2 : TowerGeom :=
  { sources := blockSourcesV2, first := firstRungV2, mids := [w2V2, w3V2], base := baseV2, allowZero := true }

/-! ## Sanity checks of the installed numbers -/

/-- `block_compact.rs:58-59`: A and H have 36 and 40 rows. -/
theorem blockSourcesV2_eq : blockSourcesV2 = [36, 40] := by decide

/-- The instance agrees with the Rust's derivations of rows and fold rounds. -/
theorem blockTowerV2_consistent : blockTowerV2.consistent = true := by decide

/-- `block_compact.rs:307` (fold rounds `[7, 6, 6]`, equal in /1 and /2 by `:294`). -/
theorem blockTowerV2_foldRounds : blockTowerV2.foldRounds = [7, 6, 6] := by decide

/-- Pads cover the opened columns and every padded row fits its domain. -/
theorem blockTowerV2_padded : blockTowerV2.padded = true := by decide

end ZK60.B6b
