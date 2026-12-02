/-
D63 for profile J (`w16b6j-dev-v1`), lane J6, MILESTONE 2, part 2: **J's installed block parameters** (the numbers of
`JParams` that the Rust fixes), checked against the Rust and against J1's /2 block tower (`B6bTowerGeom.lean`).

Read 2026-12-02 at head daca5510f (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* `hashline/src/private_block/protocol.rs:4474-4476` (`verify_core_joint` refuses unless `block_compact::revision2`):
  `revision2 = true`;
* `hashline/src/private_block/block_compact.rs:46-48` (`revision2`: the Shieldstral and 8B `_V2` profiles), `:52-75`
  (`schedules`: `SourceSchedule::new(14, a_data_rows, sites, 20)`; at the Shieldstral profile the installed layout is
  REFUSED unless the wide layouts have `(36, 40)` rows), `:77-90` (`tower_at`: `Geometry::from_layouts(union,
  policy(275), 21, 1 << 15, policy(138), 18)`, `Code { width: 1024, policy(120), 15 }`, `Code { width: 2048,
  policy(120), 16 }`, `allow_zero_draws` at /2), `:157-164` (`absorb_source`: `absorb_root(label, root,
  physical_lanes, width.ilog2())`, then `logical_rows`, `depth`, `pads`);
* `wide/row_fold/native.rs:338-371` (`from_layouts`: A and H shapes of `union.a.rows`, `union.h.rows` rows, width
  `2^width_log`, the source policy and code log), `:200-235` (`Shape`'s accessors: `logical_rows = rows`,
  `pads = words_per_row`, `depth = code_log`), `:244-256` (`Shape::new`'s refusals), `:278-285` (`physical_rows`: A its
  rows, H its rows `+ 2`, the two U lanes); `wide/row_fold/native/tower.rs:486-488` (`Tower::new`: W3, then W4);
* `wide/wide_claim.rs:297-306` (`RowUnion::new`: `a`, `h` kept, rows added).

So J's two `absorb_source` calls absorb, for A: 36 physical lanes, width log 20, 36 logical rows, code log 21, 275 pads;
for H: 42 physical lanes (40 rows and the two U lanes), width log 20, 40 logical rows, code log 21, 275 pads. These are
`jSrcAV2`, `jSrcHV2` below, derived from J1's `firstRungV2` and `blockSourcesV2` (whose `[36, 40]` J1 checked); the
later rungs' shapes are J1's `w2V2`, `w3V2`, `baseV2` with their roles (`laterV2`).

`jParamsV2` is the installed instance with the components the Rust leaves to other code as parameters: W16R2's
`BlockParams` of the layout (the circuit layer, `P`), the source-claim checks beyond the balance (`srcEval`, J4's
S-g), the Merkle tags, `K_OPEN`, the verifier's NTT size and the first rung (abstract, D89).

**The balance claim (`data_claim`, read for J6).** `SourceClaims::new` (`wide/row_fold/native/source.rs:197-225`)
refuses the balance unless its value is zero and its parts have no point, then appends `h.wide.data_claim(parts,
false)` (`wide/wide_claim.rs:122-143`): a `Sum` claim, refused when the parts are empty (`EmptyClaim`), a part has a
point (`Arity`), or a part's cube leaves the message (`split`, `Bounds`); each part's cube is split into aligned dyadic
pieces, so the claim is `Σ_parts coef · Σ_{x ∈ [offset, offset + 2^log)} H[x] = 0` on the logical H message. This is
W16R2's reading of the LogUp identity (`logup_sum_claim`, `protocol.rs:173-190`: every H plane, real and imaginary half,
signed, pointless; `Link.claimSem` of a pointless part weighs every cell of its cube by its coefficient,
`ExecOpening.lean` `zpartWeights`), so `TowerTrue`'s third conjunct is the same statement W16R2's H opening checks.
`balanceOk` (`JBlockVerify.lean`) models the value and point refusals; the empty-parts and bounds refusals sit inside
the abstract `srcEval` (each only refuses more).

**J6's note for J5 (`FirstBlock.replay` and the source claims).** The Rust's first rung reads the claims through
the batch: `verify_attached_with` binds the `SourceClaims` on the clone and passes `bound.batch` (the claims and the
bind's draws) to `verify_inner_with`, which calls `replay_first(batch, parent, a_root, h_root, proof)`
(`wide/row_fold/native/tower.rs:878-890`, `:739-752`; `wide/row_fold/native.rs:1017-1025`). J5's `towerVerify` passes the draws
(`ws`) but not the claims to `first.replay`; J6 supplies them by indexing the first rung by `srcEval`'s output
(`J.first sc`, `towerStep`), and `SrcC` is arbitrary, so every field of the first rung may depend on the claims. That
is the Rust's dependency (and more: the wire decoder may depend on them too, which only widens the abstract `hFirst`).
J5's interface therefore need not change; a `replay` taking the claims would be the same statement with the index
moved into the field, and would touch J5's corpus checker and spec for no gain. Recommendation: keep it; D89's concrete
first rung should be stated as `SrcC → FirstBlock FP` with `SrcC` the bound claims.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JBlockRel

set_option autoImplicit false

namespace ZK60.J.Blk

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b
open ZK60.B6b.TowerExec

/-! ## The sources' absorbed shapes -/

/-- A rung's shape with its role and logical rows (`Shape`, `native.rs:200-235`). -/
def shpOfRung (role : Role) (r : Rung) (rows : ℕ) : Shp :=
  ⟨role, rows, r.width, r.pads, r.checks, r.codeLog⟩

/-- What `absorb_source` absorbs of a source shape (`block_compact.rs:157-162`): physical lanes, `width.ilog2()`,
logical rows, code log, pads. `wl` is the width's log (`2^wl = width`, `srcShapeOf_width`). -/
def srcShapeOf (s : Shp) (wl : ℕ) : SrcShape := ⟨s.lanes, wl, s.rows, s.codeLog, s.pads⟩

/-- A's source shape at /2: J1's first rung, A's 36 rows. -/
def shpAV2 : Shp := shpOfRung .a firstRungV2 (blockSourcesV2.getD 0 0)

/-- H's source shape at /2: J1's first rung, H's 40 rows. -/
def shpHV2 : Shp := shpOfRung .h firstRungV2 (blockSourcesV2.getD 1 0)

/-- **`absorb_source(A)`'s shape at the installed /2 profile.** -/
def jSrcAV2 : SrcShape := srcShapeOf shpAV2 20

/-- **`absorb_source(H)`'s shape at the installed /2 profile.** -/
def jSrcHV2 : SrcShape := srcShapeOf shpHV2 20

theorem srcShapeOf_width : 2 ^ 20 = shpAV2.width ∧ 2 ^ 20 = shpHV2.width := ⟨rfl, rfl⟩

/-- A: 36 lanes, width log 20, 36 rows, code log 21, 275 pads. -/
theorem jSrcAV2_eq : jSrcAV2.lanes = 36 ∧ jSrcAV2.widthLog = 20 ∧ jSrcAV2.dataRows = 36 ∧ jSrcAV2.codeLog = 21
    ∧ jSrcAV2.pads = 275 := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩ <;> decide

/-- H: 42 lanes (40 rows and the two U lanes), width log 20, 40 rows, code log 21, 275 pads. -/
theorem jSrcHV2_eq : jSrcHV2.lanes = 42 ∧ jSrcHV2.widthLog = 20 ∧ jSrcHV2.dataRows = 40 ∧ jSrcHV2.codeLog = 21
    ∧ jSrcHV2.pads = 275 := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩ <;> decide

/-- `Shape::new`'s refusals pass at both sources (`native.rs:244-256`): width a power of two `≥ 2`, the checks within
the pads, the pads within the width, the code log in range, and `width + pads + 2 ≤ 2^code_log`. -/
theorem srcV2_shape_ok :
    shpAV2.width = 2 ^ 20 ∧ 0 < shpAV2.checks ∧ shpAV2.checks ≤ shpAV2.pads ∧ shpAV2.pads ≤ shpAV2.width
      ∧ shpAV2.width + shpAV2.pads + 2 ≤ 2 ^ shpAV2.codeLog
      ∧ shpHV2.width = shpAV2.width ∧ shpHV2.pads = shpAV2.pads ∧ shpHV2.checks = shpAV2.checks
      ∧ shpHV2.codeLog = shpAV2.codeLog := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> decide

/-! ## The later rungs and the configuration -/

/-- **The /2 block tower's later rungs as J5's `LaterGeo`**: W2 (`switch-w2`), W3 (`switch-w3`), BASE (`W4`,
`tower.rs:486-488`), J1's `w2V2`, `w3V2`, `baseV2`. -/
def laterV2 : LaterGeo :=
  ⟨shpOfRung .w2 w2V2 w2V2.rows, shpOfRung .w3 w3V2 w3V2.rows, shpOfRung .w4 baseV2 baseV2.rows⟩

theorem laterV2_tower : blockTowerV2.mids = [w2V2, w3V2] ∧ blockTowerV2.base = baseV2
    ∧ laterV2.w2.width = 2 ^ 15 ∧ laterV2.w2.pads = 138 ∧ laterV2.w2.codeLog = 18
    ∧ laterV2.w3.width = 1024 ∧ laterV2.w3.pads = 120 ∧ laterV2.w3.codeLog = 15
    ∧ laterV2.w4.width = 2048 ∧ laterV2.w4.pads = 120 ∧ laterV2.w4.codeLog = 16 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The installed block tower's configuration** (`tower_at(…, true)`: zero draws allowed at /2), with `K_OPEN` and
the verifier's NTT size as parameters. -/
def jCfgV2 (kOpen : Dig) (nttLog : ℕ) : BlockCfg := ⟨laterV2, true, kOpen, nttLog⟩

/-- **J's installed block parameters** (`w16b6j-dev-v1`, Shieldstral T128 /2): `revision2`, the constructible tower,
the two sources' absorbed shapes and the tower's configuration fixed as the Rust fixes them; W16R2's `BlockParams` of
the layout, the source-claim checks, the tags, `K_OPEN`, the NTT size and the first rung (D89) as parameters. -/
def jParamsV2 {SrcC FP : Type} (P : BlockParams) (srcEval : List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC)
    (tags : Role → MTag) (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP) : JParams SrcC FP where
  P := P
  revision2 := true
  srcA := jSrcAV2
  srcH := jSrcHV2
  towerOk := true
  srcEval := srcEval
  cfg := jCfgV2 kOpen nttLog
  tags := tags
  first := first

end ZK60.J.Blk
