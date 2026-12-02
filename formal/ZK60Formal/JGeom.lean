/-
D63 for profile J (`w16b6j-dev-v1`), lane J1: J's GEOMETRY, its site schedule, its statement-digest words, its tower
instance and its CENSUS predicate. Definitions only; the lemmas are sanity checks of the installed numbers.

Read 2026-12-01 at head 974aab818 (paths relative to `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`; nothing there
is changed; every number and line is in `results/zk60_claude_lean_j1_20261201/J1_READING_RECORD.md`):
* `joint_boundary.rs:9-25` (the constants), `:27-52` (`Stage`, `Lane`, `Site`, the site schedule), `:54-61`
  (`layout`, `canonical`), `:65-88` (`bind_root`: the statement digest), `:166-176` (`StageIo::record`), `:198-239`
  (`ClaimCensus::push`, `into_wide`), `:242-254` (`installed_tower`; re-read 2026-12-02 at head 83ef401a6: now
  `:552-568`, through `installed_tower_for(JointConfig::SHIELD_3B)`, with the constants at `:10-26`, numbers
  unchanged);
* `wire/joint.rs:7-9` (`MAGIC`, `TOTAL`, `OUT_INDEX`);
* `../../../wide/wide_claim.rs:48-82` (`Layout::new`, `mask_pair`);
* `token_io/classify_joint.rs:82-93` (the installed wire shapes, a test).

The census (`ClaimCensus`, `joint_boundary.rs:193-240`) is modelled EXACTLY at the level of its checks: a record is the
IO terminal's single data part (column offset, cube log, coefficient `coefficient·cd`, point), its `cm` and its value,
each `Fp2` as the two raw `u64` limbs the code holds (`Word2`); a push is refused unless the record's site is the next
in schedule order, its span is a power of two inside a plane and aligned, its point has one coordinate per cube
variable, and every word is canonical with `cm ≠ 0`. The finish (`into_wide`) requires all 54 sites. The conversion to
wide claims (`Layout::eval_claims`) is an abstract component of `JRunAccept.lean`.
-/
import ZK60Formal.B6bTowerGeom
import ZK60Formal.CircuitField

namespace ZK60.J

open ZK60.B6b

/-! ## The constants (`joint_boundary.rs:9-25`, `wire/joint.rs:8-9`) -/

/-- `BLOCKS` -/
def blocks : ℕ := 26
/-- `PLANES = BLOCKS + 1`: B_0 (IN-C's output), the 26 blocks' outputs -/
def planes : ℕ := blocks + 1
/-- `SITES = 2·PLANES`: every plane is claimed by its writer and by its reader -/
def sites : ℕ := 2 * planes
/-- `WIDTH_LOG` -/
def widthLog : ℕ := 19
/-- `WIDTH = 2^WIDTH_LOG`: one plane per row -/
def width : ℕ := 2 ^ widthLog
/-- `LOGICAL_ROWS = PLANES + 1`: the 27 planes and the compact mask row -/
def logicalRows : ℕ := planes + 1
/-- `PHYSICAL_ROWS = LOGICAL_ROWS + 2`: the two U lanes -/
def physicalRows : ℕ := logicalRows + 2
/-- `SOURCE_PADS` (pads and opened columns of J's source rung) -/
def sourcePads : ℕ := 275
/-- `SOURCE_CODE_LOG` -/
def sourceCodeLog : ℕ := 20
/-- `FOLD_ROUNDS` (the source rung's fold) -/
def foldRounds : ℕ := 5
/-- `DESTINATIONS`: `[width_log, code_log, pads, checks]` of W2, W3 and BASE. -/
def destinations : List (ℕ × ℕ × ℕ × ℕ) := [(14, 18, 120, 120), (10, 14, 120, 120), (11, 15, 120, 120)]
/-- `wire::joint::TOTAL = BLOCKS + 2`: the run's segments -/
def segments : ℕ := blocks + 2
/-- `wire::joint::OUT_INDEX = TOTAL − 1`: OUT-C's segment -/
def outIndex : ℕ := segments - 1

/-! ## The site schedule (`joint_boundary.rs:27-52`) -/

/-- `Stage`: IN-C, block `k`, OUT-C. -/
inductive Stage
  | inC
  | block (k : ℕ)
  | outC
  deriving DecidableEq, Repr

/-- `Lane`: a stage's incoming or outgoing plane. -/
inductive Lane
  | input
  | output
  deriving DecidableEq, Repr

/-- `Stage::site` (`:37-45`): IN-C writes site 0; block `k` reads `2k + 1` and writes `2(k + 1)`; OUT-C reads the
last. Every other pair is refused. -/
def Stage.site : Stage → Lane → Option ℕ
  | .inC, .output => some 0
  | .block k, .input => if k < blocks then some (2 * k + 1) else none
  | .block k, .output => if k < blocks then some (2 * (k + 1)) else none
  | .outC, .input => some (sites - 1)
  | _, _ => none

/-- `Site::row` (`:50`): sites `2j` and `2j + 1` both claim plane `j`. -/
def siteRow (s : ℕ) : ℕ := s / 2

/-- `Site::within_mask_row` (`:51`): the site's pair inside the mask row. -/
def withinMaskRow (s : ℕ) : ℕ × ℕ := (2 * s, 2 * s + 1)

/-- `Layout::mask_pair` (`wide_claim.rs:76-82`) at J's layout: absolute word offsets `PLANES·WIDTH + 2s`, `+ 1`. -/
def maskPair (s : ℕ) : ℕ × ℕ := (planes * width + 2 * s, planes * width + 2 * s + 1)

/-- The stages and lanes in run order: IN-C's output, then each block's input and output, then OUT-C's input. -/
def siteSchedule : List (Stage × Lane) :=
  [(.inC, .output)] ++ (List.range blocks).flatMap (fun k => [(.block k, .input), (.block k, .output)])
    ++ [(.outC, .input)]

/-! ## The statement digest's words (`bind_root`, `joint_boundary.rs:65-88`)

`bind_root` hashes, after the domain string `zk60-joint-classifier-boundary-layout-draft/1`, the context (the run's
binding digest) and `scale` (4 bytes, `i32`), these numbers: the nine constants as `u64`, the twelve destination
numbers as `u32`, and per site `[ordinal, row, ordinal mod 2, pair₀, pair₁]` as `u64`, with the pair WITHIN the mask
row (`within_mask_row`), not the absolute offsets. The hash itself is abstract (`RunSteps.bindRoot`). -/

/-- The nine `u64` constants, in `bind_root`'s order (`:71-74`). -/
def layoutConstants : List ℕ :=
  [blocks, planes, sites, widthLog, logicalRows, physicalRows, sourcePads, sourceCodeLog, foldRounds]

/-- The twelve `u32` destination numbers (`:75-77`). -/
def layoutDestinations : List ℕ := destinations.flatMap fun d => [d.1, d.2.1, d.2.2.1, d.2.2.2]

/-- The per-site `u64` words (`:78-84`). -/
def layoutSiteWords : List ℕ :=
  (List.range sites).flatMap fun o => [o, siteRow o, o % 2, (withinMaskRow o).1, (withinMaskRow o).2]

/-! ## J's tower (`installed_tower`, `joint_boundary.rs:552-568` at head 83ef401a6) -/

/-- **J'S SOURCE RUNG (its first rung), kept apart — D89 may change it.** `PadPolicy { words_per_row: SOURCE_PADS,
sample_count: SOURCE_PADS }`, `SOURCE_CODE_LOG`, rows of `WIDTH` words, `LOGICAL_ROWS` rows, `FOLD_ROUNDS` rounds
(`:247-251`; `classify_joint.rs:86`). -/
def sourceRung : Rung :=
  { width := width, pads := sourcePads, checks := sourcePads, codeLog := sourceCodeLog, rows := logicalRows,
    foldRounds := foldRounds }

/-- J's W2 (`DESTINATIONS[0]`): 33 rows, 6 fold rounds (`classify_joint.rs:87`, `joint_boundary.rs:250`). -/
def w2 : Rung := { width := 2 ^ 14, pads := 120, checks := 120, codeLog := 18, rows := 33, foldRounds := 6 }

/-- J's W3 (`DESTINATIONS[1]`): 17 rows, 5 fold rounds (`classify_joint.rs:88`). -/
def w3 : Rung := { width := 2 ^ 10, pads := 120, checks := 120, codeLog := 14, rows := 17, foldRounds := 5 }

/-- J's BASE (`DESTINATIONS[2]`): one row (`classify_joint.rs:89`). -/
def base : Rung := { width := 2 ^ 11, pads := 120, checks := 120, codeLog := 15, rows := 1, foldRounds := 0 }

/-- J's installed tower: one source, the marked source rung, W2, W3, BASE; zero draws allowed. -/
def tower : TowerGeom :=
  { sources := [layoutRows widthLog (planes * width) sites], first := sourceRung, mids := [w2, w3], base := base,
    allowZero := true }

/-! ## The census (`ClaimCensus`, `joint_boundary.rs:184-240`) -/

/-- An `Fp2` as the code holds it: the raw limbs `(c0.0, c1.0)`. -/
abbrev Word2 := ℕ × ℕ

/-- `canonical` (`:61`): both limbs below `p`. -/
def canonical (x : Word2) : Prop := x.1 < ZK60.Circuit.gP ∧ x.2 < ZK60.Circuit.gP

instance : DecidablePred canonical := fun x => inferInstanceAs (Decidable (x.1 < _ ∧ x.2 < _))

/-- One IO terminal's census record (`SiteClaim` without its site, `:184-189`; `ZPart`, `:174`). -/
structure TermClaim where
  /-- `data.slice.offset`: the column inside the plane -/
  offset : ℕ
  /-- `data.slice.log_size`: the cube log -/
  logSize : ℕ
  /-- `data.coef = coefficient·cd` -/
  coef : Word2
  /-- `data.point`: every fixed and variable coordinate -/
  point : List Word2
  /-- `mask`: the terminal's own `cm` -/
  mask : Word2
  /-- the terminal's value -/
  value : Word2
  deriving DecidableEq, Repr

/-- `StageIo::record` (`:170-176`): the terminal must claim exactly ONE data plane (one slice), and its cube log must
fit `u32`; the coefficient becomes `coefficient·cd` (`mul`, the field product, abstract here). -/
def record (mul : Word2 → Word2 → Word2) (slices : List (ℕ × Word2)) (log : ℕ) (point : List Word2)
    (cd cm value : Word2) : Option TermClaim :=
  match slices with
  | [(offset, coefficient)] =>
    if log < 2 ^ 32 then
      some { offset := offset, logSize := log, coef := mul coefficient cd, point := point, mask := cm, value := value }
    else none
  | _ => none

/-- `ClaimCensus::push`'s checks (`:209-216`) of a record at site `s` when `next` records are already in: the span
`2^log` is at most a plane (`checked_shl` then `≤ WIDTH`), the site is the next one, the column is aligned to the span
and the span fits the plane, the point has `log` coordinates, `cm` is canonical and nonzero, and the coefficient, the
value and every point coordinate are canonical. This is the predicate before the zero-data safeguard. -/
def SiteClaimGeometryAndEncodingOk (next s : ℕ) (t : TermClaim) : Prop :=
  2 ^ t.logSize ≤ width ∧ s = next ∧ t.offset % 2 ^ t.logSize = 0 ∧ t.offset ≤ width - 2 ^ t.logSize ∧
    t.point.length = t.logSize ∧ canonical t.mask ∧ t.mask ≠ (0, 0) ∧ canonical t.coef ∧ canonical t.value ∧
    ∀ x ∈ t.point, canonical x

/-- The shared census also refuses a claim whose data coefficient is zero. -/
def SiteClaimOk (next s : ℕ) (t : TermClaim) : Prop :=
  SiteClaimGeometryAndEncodingOk next s t ∧ t.coef ≠ (0, 0)

instance (next s : ℕ) (t : TermClaim) : Decidable (SiteClaimOk next s t) := by
  unfold SiteClaimOk SiteClaimGeometryAndEncodingOk; infer_instance

theorem siteClaimOk_iff_of_data_ne_zero {next s : ℕ} {t : TermClaim} (h : t.coef ≠ (0, 0)) :
    SiteClaimOk next s t ↔ SiteClaimGeometryAndEncodingOk next s t := by
  simp [SiteClaimOk, h]

/-- The census so far: `(site, record)` in push order; `next` is its length. -/
abbrev Census := List (ℕ × TermClaim)

/-- `ClaimCensus::push` (`:207-220`): the site from the stage's schedule (`Stage::site`, refused off schedule), then
the checks. -/
def censusPush (c : Census) (st : Stage) (ln : Lane) (t : TermClaim) : Option Census :=
  match st.site ln with
  | none => none
  | some s => if SiteClaimOk c.length s t then some (c ++ [(s, t)]) else none

/-- Push a stage's records in the order its slots made them. -/
def pushAll (c : Census) (st : Stage) (recs : List (Lane × TermClaim)) : Option Census :=
  recs.foldlM (fun c r => censusPush c st r.1 r.2) c

/-- `into_wide`'s first check (`:225-227`): all 54 sites are in. -/
def censusFinish (c : Census) : Option Census := if c.length = sites then some c else none

/-- **The census predicate**, on the whole sequence of pushes of a run: exactly 54, and the `i`-th is at site `i` of
its stage's schedule and passes every check. -/
def CensusOk (pushes : List (Stage × Lane × TermClaim)) : Prop :=
  pushes.length = sites ∧
    ∀ i (h : i < pushes.length), ∃ s, (pushes[i]).1.site (pushes[i]).2.1 = some s ∧ SiteClaimOk i s (pushes[i]).2.2

/-- `into_wide`'s part (`:228-233`): the wide offset of a record's data part is its plane's row times `WIDTH` plus its
column; its mask coefficient is `cm` (`:234-236`). -/
def wideOffset (s : ℕ) (t : TermClaim) : ℕ := siteRow s * width + t.offset

/-! ## Sanity checks of the installed numbers -/

theorem planes_eq : planes = 27 := rfl
theorem sites_eq : sites = 54 := rfl
theorem logicalRows_eq : logicalRows = 28 := rfl
theorem physicalRows_eq : physicalRows = 30 := rfl
theorem segments_eq : segments = 28 := rfl
theorem outIndex_eq : outIndex = 27 := rfl

/-- `Layout::new(WIDTH_LOG, PLANES·WIDTH, SITES)` has `LOGICAL_ROWS` rows (`joint_boundary.rs:55-56`). -/
theorem layoutRows_eq : layoutRows widthLog (planes * width) sites = logicalRows := by decide

/-- The tower agrees with the Rust's derivations; its fold rounds are `[FOLD_ROUNDS, 6, 5]` (`:250`). -/
theorem tower_consistent : tower.consistent = true := by decide

theorem tower_foldRounds : tower.foldRounds = [foldRounds, 6, 5] := by decide

theorem tower_padded : tower.padded = true := by decide

/-- W2, W3, BASE are `DESTINATIONS` (`:243-246`). -/
theorem tower_destinations :
    (tower.mids ++ [tower.base]).map (fun r => (r.width, r.codeLog, r.pads, r.checks)) =
      destinations.map (fun d => (2 ^ d.1, d.2.1, d.2.2.1, d.2.2.2)) := by decide

/-- The schedule in run order meets sites `0, 1, …, 53` (`joint_boundary.rs:352-364`, a test). -/
theorem siteSchedule_sites : siteSchedule.map (fun p => p.1.site p.2) = (List.range sites).map some := by decide

/-- Site `s` claims plane `⌊s/2⌋`, and its mask pair lies in row `PLANES` (row 27), the compact mask row
(`joint_boundary.rs:359`). -/
theorem maskPair_row : ∀ s < sites, (maskPair s).1 / width = planes ∧ (maskPair s).2 / width = planes := by decide

/-- The statement digest hashes 9 + 12 + 54·5 = 291 numbers. -/
theorem layoutWords_length :
    layoutConstants.length + layoutDestinations.length + layoutSiteWords.length = 291 := by decide +kernel

end ZK60.J
