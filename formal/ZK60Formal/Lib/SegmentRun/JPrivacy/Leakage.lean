/-
D102 step 7 (J9 privacy lane): Observation-boundary and D45(1)/D41 completed-statement
leakage for profile J (`w16b6j-dev-v1`).

Scope & explicit limits (per coordinator ruling 2026-12-04T19:46:27Z and Astra J10
checks 2026-12-04T21:07:42Z / 21:10:28Z):
1. **Completed-statement public leakage (D45(1), D41):**
   `classify_cli.rs:427` renders `zk60-classify-run/3` `statement.json` with **38** top-level
   keys (`jStatementTopKeys`), including `chunk` (7 nested keys), `final_norm` (4 nested
   keys), `statement_written_by` (`Verifier` for the completed verified statement),
   `context_label`, `input_token_endpoint_root` (#36), `whole_run_floor_bits` (#37), and
   `parameter_line` (#38). By D45(1) and D41, `content_length_n`, chunk geometry (derived
   via `ChunkRef::derive`, `classify.rs:318-352`), `pad_positions`, and `verdict_row` are
   explicitly public. `JPublishedLeak` extends `RunShape.ClsLeak` (`T, d, blocks, served`)
   with these exact fields. No cross-length hiding claim is made (`jLeak_distinguishes_length`).
2. **Completed/atomic receipt observation boundary (`IsComplete28Trace`):**
   Rust `joint_run::prove` (`classify_joint_run.rs:167, 213, 246`) emits raw frames
   incrementally to its sink, whereas the published CLI boundary (`classify_cli.rs:987, 1135`)
   writes into `<out>.incomplete/` and executes atomic `std::fs::rename` only on full
   28-segment completion (deleting `<out>.incomplete/` on refusal via `Claimed::drop`).
   `jCompletedReceipt` binds to `JRunInterface.completedFrames` (`tr.publicView`), and
   `IsComplete28Trace` requires full 28-frame completion (`bs.length = 28 ∧ cursor = .done`).
3. **Explicit scope limits (not modeled):**
   - `jRenderedStmt_det_of_pub` proves equality of the abstract `JRenderedStmt` record
     across all 38 fields; native JSON byte-serializer equivalence is tracked at the J10
     reading boundary (`classify_cli.rs:427`), not asserted by the abstract record alone.
   - Streaming `joint_run::prove` sink observers, local `<out>.incomplete/` observers,
     ordinary CLI pre-completion operator diagnostics (`classify_cli.rs:155, 911, 966-971`),
     and wall-clock / microarchitectural timing side channels are explicitly out of scope.

Only standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`);
zero edits to frozen `Trace.lean`, `JRunInterface.lean`, root `ZK60Formal.lean`, or any legacy file.
-/
import ZK60Formal.Lib.SegmentRun.JRunInterface
import ZK60Formal.Lib.SegmentRun.Privacy
import ZK60Formal.RunShapeLeak

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.Lib.SegmentRun.JPrivacy.Leakage

open scoped ENNReal
open ZK60
open ZK60.Exec (Dig Tr zeroDig)
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JRunInterface
open ZK60.ProtocolClassify (ClsStmt honestStmt ClsReceipt)
open ZK60.ProtocolClassify.RunShapeP (classifyLeakP)
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.Block (BlockShape)
open ZK60.J (blocks segments sites)

/-! ## 1. Exact `ChunkRef::derive` (`classify.rs:318-352`) & D45(1)/D41 Geometry -/

/-- Exact Rust `chunk_ranges(total, ChunkPlan { size, overlap })` (`classify.rs:318-331`):
short content (`1 ≤ total < size`) gives one chunk `[(0, total)]`; longer content splits
at stride `size - overlap` with the final chunk end-aligned `[total - size, total)`. -/
def chunkRanges (total size overlap : ℕ) : Option (List (ℕ × ℕ)) :=
  if size = 0 ∨ size ≤ overlap then none
  else if total = 0 then none
  else if total < size then some [(0, total)]
  else
    let stride := size - overlap
    let k := 1 + (total - size + stride - 1) / stride
    some ((List.range k).map fun j =>
      if j + 1 < k then (j * stride, j * stride + size) else (total - size, total))

/-- Public per-chunk length and template geometry (`classify_cli.rs:424-477`, D45(1) / D41).
For installed J endpoints, `JChunkGeom.DerivedFromPlan` binds `chunkCount`, `chunkStart`,
`chunkEnd`, and `contentLengthN` to `chunkRanges` (`ChunkRef::derive`). -/
structure JChunkGeom where
  /-- D45(1): token count of the current chunk (`content_length_n = cp.n = chunkEnd - chunkStart`). -/
  contentLengthN : ℕ
  /-- D41: zero-based chunk index (`chunk.index`). -/
  chunkIndex : ℕ
  /-- D41: total number of chunks (`chunk.count`). -/
  chunkCount : ℕ
  /-- D41: inclusive token start offset in the full post (`chunk.range[0]`). -/
  chunkStart : ℕ
  /-- D41: exclusive token end offset in the full post (`chunk.range[1]`). -/
  chunkEnd : ℕ
  /-- D45(1)/D41: total token length of the full post (`chunk.content_total`). -/
  contentTotal : ℕ
  /-- Fixed profile chunk size (`chunk.chunk_size`). -/
  chunkSize : ℕ
  /-- Fixed profile chunk overlap (`chunk.overlap`, `8` for `w16b6j-dev-v1`). -/
  overlap : ℕ
  /-- Template prefix token length `P0`. -/
  prefixLen : ℕ
  /-- Template suffix token length `S`. -/
  suffixLen : ℕ
  /-- Fixed padding token id (`pad_id`). -/
  padId : ℕ
  deriving DecidableEq, Repr

namespace JChunkGeom

/-- Exact `ChunkRef::derive` (`classify.rs:348-352`) producing a `JChunkGeom` from
`(total, index, size, overlap)` plus fixed template lengths `(prefixLen, suffixLen, padId)`. -/
def derive (total index size overlap prefixLen suffixLen padId : ℕ) : Option JChunkGeom :=
  match chunkRanges total size overlap with
  | none => none
  | some rs =>
    match rs[index]? with
    | none => none
    | some (a, b) =>
      some
        { contentLengthN := b - a
          chunkIndex := index
          chunkCount := rs.length
          chunkStart := a
          chunkEnd := b
          contentTotal := total
          chunkSize := size
          overlap := overlap
          prefixLen := prefixLen
          suffixLen := suffixLen
          padId := padId }

/-- Rendered `item_length = P0 + content_length_n + S`. -/
def itemLength (g : JChunkGeom) : ℕ := g.prefixLen + g.contentLengthN + g.suffixLen

/-- Rendered `pad_positions = T - item_length`. -/
def padPositions (T : ℕ) (g : JChunkGeom) : ℕ := T - g.itemLength

/-- Rendered `verdict_row = item_length - 1`. -/
def verdictRow (g : JChunkGeom) : ℕ := g.itemLength - 1

/-- Local arithmetic bounds on a chunk geometry at carrier length `T`. -/
def LocalValid (T : ℕ) (g : JChunkGeom) : Prop :=
  g.contentLengthN = g.chunkEnd - g.chunkStart
    ∧ g.chunkStart ≤ g.chunkEnd
    ∧ g.chunkEnd ≤ g.contentTotal
    ∧ g.chunkIndex < g.chunkCount
    ∧ 0 < g.itemLength
    ∧ g.itemLength ≤ T

instance (T : ℕ) (g : JChunkGeom) : Decidable (g.LocalValid T) := by
  unfold LocalValid; infer_instance

/-- **Installed `ChunkRef::derive` validity (`classify.rs:348-352`)**: `g` equals the exact
output of `JChunkGeom.derive` on its own `(contentTotal, chunkIndex, chunkSize, overlap, ...)`
and fits inside carrier length `T`. -/
def Valid (T : ℕ) (g : JChunkGeom) : Prop :=
  derive g.contentTotal g.chunkIndex g.chunkSize g.overlap g.prefixLen g.suffixLen g.padId = some g
    ∧ 0 < g.itemLength
    ∧ g.itemLength ≤ T

instance (T : ℕ) (g : JChunkGeom) : Decidable (g.Valid T) := by
  unfold Valid; infer_instance

end JChunkGeom

/-! ## 2. Extended D45(1) / D41 Published Leakage Record -/

/-- **Published leakage record for J9 (`w16b6j-dev-v1`)**: extends `RunShapeLeak.classifyLeakP`
`(T, d, blocks, served)` with the exact rendered statement fields NOT already functions of
`(T, d, blocks, served)`:
- `contentLengthN` (ruling D45(1): content length is public),
- `chunkIndex`, `chunkCount`, `chunkStart`, `chunkEnd`, `contentTotal` (ruling D41),
- `padPositions`, `verdictRow` (ruling D45(1): derived from `contentLengthN`, `T`, and
  fixed template lengths). -/
structure JPublishedLeak where
  carrierT : ℕ
  carrierD : ℕ
  blockCount : ℕ
  served : Bool
  contentLengthN : ℕ
  chunkIndex : ℕ
  chunkCount : ℕ
  chunkStart : ℕ
  chunkEnd : ℕ
  contentTotal : ℕ
  padPositions : ℕ
  verdictRow : ℕ
  deriving DecidableEq, Repr

def JPublishedLeak.toBase (L : JPublishedLeak) : ℕ × ℕ × ℕ × Bool :=
  (L.carrierT, L.carrierD, L.blockCount, L.served)

/-- Construct the J9 leakage map at fixed public run parameters `R` and fixed public
chunk geometry `geom` (D45(1)/D41). -/
noncomputable def jPublishedLeak {S : BlockShape} (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (x : S.Tok → ℕ) : JPublishedLeak where
  carrierT := S.T
  carrierD := S.d
  blockCount := R.blks.length
  served := (classifySpecP R x).isSome
  contentLengthN := geom.contentLengthN
  chunkIndex := geom.chunkIndex
  chunkCount := geom.chunkCount
  chunkStart := geom.chunkStart
  chunkEnd := geom.chunkEnd
  contentTotal := geom.contentTotal
  padPositions := geom.padPositions S.T
  verdictRow := geom.verdictRow

theorem jPublishedLeak_toBase {S : BlockShape} (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (x : S.Tok → ℕ) :
    (jPublishedLeak R geom x).toBase = classifyLeakP R x := rfl

theorem jPublishedLeak_eq_of_served {S : BlockShape} (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    {x x' : S.Tok → ℕ}
    (hx : (classifyModelP R).admissible x) (hx' : (classifyModelP R).admissible x') :
    jPublishedLeak R geom x = jPublishedLeak R geom x' := by
  have hs : (classifySpecP R x).isSome = true := Option.isSome_iff_exists.mpr hx
  have hs' : (classifySpecP R x').isSome = true := Option.isSome_iff_exists.mpr hx'
  simp [jPublishedLeak, hs, hs']

/-- **Explicit non-hiding of length (D45(1))**: distinct `contentLengthN` values always yield
distinct `JPublishedLeak` values. -/
theorem jLeak_distinguishes_length {S : BlockShape} (R : ClassifyRunPublicP S)
    {g₁ g₂ : JChunkGeom} (hne : g₁.contentLengthN ≠ g₂.contentLengthN) (x : S.Tok → ℕ) :
    jPublishedLeak R g₁ x ≠ jPublishedLeak R g₂ x := by
  intro heq
  exact hne (congrArg JPublishedLeak.contentLengthN heq)

theorem classifyLeakP_factors_through_jPublishedLeak {S : BlockShape}
    (R : ClassifyRunPublicP S) (geom : JChunkGeom) :
    classifyLeakP R = JPublishedLeak.toBase ∘ jPublishedLeak R geom := by
  funext x
  rfl

theorem leaksAtMost_jPublishedLeak_of_classifyLeakP {S : BlockShape} {Q D Coins : Type}
    (R : ClassifyRunPublicP S) (geom : JChunkGeom)
    (P : Protocol Q D Coins (classifyModelP R))
    (hL : ZK60.D76.LeaksAtMost P (classifyLeakP R)) :
    ZK60.D76.LeaksAtMost P (jPublishedLeak R geom) := by
  rcases hL with ⟨f, hf⟩
  exact ⟨f ∘ JPublishedLeak.toBase, hf⟩

/-! ## 3. Exact 38-Key `zk60-classify-run/3` Statement Inventory & Projection -/

/-- Writer role rendered in `statement_written_by` (`Verifier` on the published verified
statement, `classify_cli.rs:427, 1315`). -/
inductive JWriterRole
  | prover
  | verifier
  deriving DecidableEq, Repr

/-- Exact 38 top-level keys of `zk60-classify-run/3` (`classify_cli.rs:427`, verified
against retained 3B J statement `e9bae652...`, Astra `2026-12-04T21:07:42Z`). -/
def jStatementTopKeys : List String :=
  [ "schema", "scope", "statement_written_by", "run_profile", "block_profile", "blocks",
    "export_variant", "trained_statement_identity", "policy", "verdict", "verdict_bit",
    "threshold_c", "yes_id", "no_id", "template_prefix_ids", "template_suffix_ids",
    "content_length_n", "chunk", "T", "item_length", "pad_id", "pad_positions",
    "verdict_row", "control_ids_below", "tokenizer", "margin_vector_digest",
    "margin_scale", "tied_source", "embedding_digest", "bos", "final_norm",
    "classifier_profile_digest", "rulings", "context_label", "context",
    "input_token_endpoint_root", "whole_run_floor_bits", "parameter_line" ]

def jStatementChunkKeys : List String :=
  [ "index", "count", "range", "content_total", "chunk_size", "overlap", "split" ]

def jStatementFinalNormKeys : List String :=
  [ "g0", "cn", "tn", "ceps" ]

theorem jStatementKeys_counts :
    jStatementTopKeys.length = 38
      ∧ jStatementChunkKeys.length = 7
      ∧ jStatementFinalNormKeys.length = 4
      ∧ jStatementTopKeys[35]? = some "input_token_endpoint_root"
      ∧ jStatementTopKeys[36]? = some "whole_run_floor_bits"
      ∧ jStatementTopKeys[37]? = some "parameter_line" := by decide

/-- Abstract record of all rendered fields of `zk60-classify-run/3` (`classify_cli.rs:427`),
explicitly naming the deployment `contextLabel`, `writerRole` (`verifier` on completed
verified publication), `wholeRunFloorBits` (`97`), and `parameterLine` alongside `pubMeta`,
`geom`, `verdictBit`, and `inRoot`.
Scope limit: equality here is between abstract `JRenderedStmt` records; JSON byte-level
serializer correspondence is verified at the J10 reading boundary. -/
structure JRenderedStmt (PubMeta : Type) where
  pubMeta : PubMeta
  writerRole : JWriterRole
  contextLabel : String
  carrierT : ℕ
  carrierD : ℕ
  blockCount : ℕ
  geom : JChunkGeom
  itemLength : ℕ
  padPositions : ℕ
  verdictRow : ℕ
  verdictBit : ℕ
  inRoot : Dig
  classifierProfileDigest : Dig
  wholeRunFloorBits : ℕ
  parameterLine : String
  deriving DecidableEq

/-- Deterministic projection from fixed public parameters `(R, pubMeta, writerRole,
contextLabel, wholeRunFloorBits, geom)` plus length-dependent profile functions
`(profileDigestOf, paramLineOf)` (reflecting `classify.rs:1258, 1302, 1734` where both
`classifier_profile_digest` and `parameter_line` hash/embed `describe_under` which depends
on `geom`) and `(verdictBit, inRoot)` to every rendered field of `JRenderedStmt`. -/
def renderJStmt {S : BlockShape} {PubMeta : Type}
    (R : ClassifyRunPublicP S) (pubMeta : PubMeta)
    (writerRole : JWriterRole) (contextLabel : String)
    (wholeRunFloorBits : ℕ)
    (profileDigestOf : PubMeta → JChunkGeom → Dig)
    (paramLineOf : PubMeta → JChunkGeom → String)
    (geom : JChunkGeom) (verdictBit : ℕ) (inRoot : Dig) : JRenderedStmt PubMeta where
  pubMeta := pubMeta
  writerRole := writerRole
  contextLabel := contextLabel
  carrierT := S.T
  carrierD := S.d
  blockCount := R.blks.length
  geom := geom
  itemLength := geom.itemLength
  padPositions := geom.padPositions S.T
  verdictRow := geom.verdictRow
  verdictBit := verdictBit
  inRoot := inRoot
  classifierProfileDigest := profileDigestOf pubMeta geom
  wholeRunFloorBits := wholeRunFloorBits
  parameterLine := paramLineOf pubMeta geom

/-- **Fixed-parameter preservation theorem** (abstract record level): at fixed public
parameters (including fixed `geom`, which fixes `classifier_profile_digest` and
`parameter_line` via `describe_under`), `renderJStmt` depends on the execution ONLY
through `(verdictBit, inRoot)`. -/
theorem jRenderedStmt_det_of_pub {S : BlockShape} {PubMeta : Type}
    (R : ClassifyRunPublicP S) (pubMeta : PubMeta)
    (writerRole : JWriterRole) (contextLabel : String)
    (wholeRunFloorBits : ℕ)
    (profileDigestOf : PubMeta → JChunkGeom → Dig)
    (paramLineOf : PubMeta → JChunkGeom → String)
    (geom : JChunkGeom) (v₁ v₂ : ℕ) (r₁ r₂ : Dig) (hv : v₁ = v₂) (hr : r₁ = r₂) :
    renderJStmt R pubMeta writerRole contextLabel wholeRunFloorBits profileDigestOf paramLineOf geom v₁ r₁
      = renderJStmt R pubMeta writerRole contextLabel wholeRunFloorBits profileDigestOf paramLineOf geom v₂ r₂ := by
  subst hv; subst hr; rfl

theorem jRenderedStmt_matches_leak {S : BlockShape} {PubMeta : Type}
    (R : ClassifyRunPublicP S) (pubMeta : PubMeta)
    (writerRole : JWriterRole) (contextLabel : String)
    (wholeRunFloorBits : ℕ)
    (profileDigestOf : PubMeta → JChunkGeom → Dig)
    (paramLineOf : PubMeta → JChunkGeom → String)
    (geom : JChunkGeom) (v : ℕ) (r : Dig) (x : S.Tok → ℕ) :
    let st := renderJStmt R pubMeta writerRole contextLabel wholeRunFloorBits profileDigestOf paramLineOf geom v r
    let lk := jPublishedLeak R geom x
    st.carrierT = lk.carrierT
      ∧ st.carrierD = lk.carrierD
      ∧ st.blockCount = lk.blockCount
      ∧ st.geom.contentLengthN = lk.contentLengthN
      ∧ st.geom.chunkIndex = lk.chunkIndex
      ∧ st.geom.chunkCount = lk.chunkCount
      ∧ st.geom.chunkStart = lk.chunkStart
      ∧ st.geom.chunkEnd = lk.chunkEnd
      ∧ st.geom.contentTotal = lk.contentTotal
      ∧ st.padPositions = lk.padPositions
      ∧ st.verdictRow = lk.verdictRow := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Atomic Completed-Receipt Observation Channel & Full 28-Frame Completeness -/

/-- **Completed / atomic receipt projection** (`classify_cli.rs:987, 1135`, `Claimed::drop` `:236-249`):
maps `JRunInterface.completedFrames tr` (`tr.publicView`) to `(stmt, frames)` on trace
success and `(refused, [])` on refusal. -/
def jCompletedReceipt {Hdr Owner : Type} (stmt refused : ClsStmt Hdr)
    (tr : Trace (JRunInterface.State Owner) JRunInterface.Frame) : ClsStmt Hdr × ClsReceipt :=
  match JRunInterface.completedFrames tr with
  | .ok bs => (stmt, bs)
  | .error _ => (refused, [])

/-- **Full 28-segment J completion predicate** (distinguishing an installed 28-frame J run
ending at `Cursor.done` from shorter local test traces): requires `completedFrames tr = .ok bs`
with `bs.length = segments` (`28`) and `tr.endState.cursor = .done`. -/
def IsComplete28Trace {Owner : Type}
    (tr : Trace (JRunInterface.State Owner) JRunInterface.Frame) : Prop :=
  ∃ bs, JRunInterface.completedFrames tr = .ok bs
    ∧ bs.length = segments
    ∧ tr.endState.cursor = .done

theorem jCompletedReceipt_of_abort_suppresses_prefix {Hdr Owner : Type}
    (stmt refused : ClsStmt Hdr)
    (tr : Trace (JRunInterface.State Owner) JRunInterface.Frame)
    (habort : JRunInterface.completedFrames tr = .error ()) :
    jCompletedReceipt stmt refused tr = (refused, []) := by
  unfold jCompletedReceipt
  rw [habort]

theorem jCompletedReceipt_of_complete28 {Hdr Owner : Type}
    (stmt refused : ClsStmt Hdr)
    (tr : Trace (JRunInterface.State Owner) JRunInterface.Frame)
    (h28 : IsComplete28Trace tr) :
    ∃ bs, bs.length = segments ∧ jCompletedReceipt stmt refused tr = (stmt, bs) := by
  rcases h28 with ⟨bs, hok, hlen, _⟩
  exact ⟨bs, hlen, by unfold jCompletedReceipt; rw [hok]⟩

/-! ## 5. Concrete Non-Vacuity & Subunit Framed-Abort / `ChunkRef::derive` Fixtures -/

section Fixtures

/-- Exact geometry of the retained trained 3B J receipt (`e9bae652...`, Astra `21:10:28Z`):
`T = 128`, `prefix = 72`, `content = 52`, `suffix = 1`, `chunkSize = 55`, `overlap = 8`
giving `itemLength = 125`, `padPositions = 3`, `verdictRow = 124`. -/
private def jFixGeomTrained : JChunkGeom where
  contentLengthN := 52
  chunkIndex := 0
  chunkCount := 1
  chunkStart := 0
  chunkEnd := 52
  contentTotal := 52
  chunkSize := 55
  overlap := 8
  prefixLen := 72
  suffixLen := 1
  padId := 0

/-- Distinct length (`53` vs `52`) under the same chunk plan (`size = 55, overlap = 8`),
demonstrating D45(1) non-hiding of length. -/
private def jFixGeomAlt : JChunkGeom where
  contentLengthN := 53
  chunkIndex := 0
  chunkCount := 1
  chunkStart := 0
  chunkEnd := 53
  contentTotal := 53
  chunkSize := 55
  overlap := 8
  prefixLen := 72
  suffixLen := 1
  padId := 0

/-- Multi-chunk end-aligned example (`total = 100`, `size = 55`, `overlap = 8`, `stride = 47`,
chunk 1 of 2 is `[45, 100)`): exercises the non-trivial end-alignment branch of `chunkRanges`. -/
private def jFixGeomMulti1 : JChunkGeom where
  contentLengthN := 55
  chunkIndex := 1
  chunkCount := 2
  chunkStart := 45
  chunkEnd := 100
  contentTotal := 100
  chunkSize := 55
  overlap := 8
  prefixLen := 72
  suffixLen := 1
  padId := 0

private def jFixTr0 : Tr := Tr.new (fun _ => zeroDig) []

private def jFixInitState : JRunInterface.State Unit where
  cursor := .inC
  transcript := jFixTr0
  binding := jFixTr0.state
  root := none
  joint := ⟨0, []⟩
  owner := ()

private def jFixSeg0 : TracedSegment (Fin 4) (JRunInterface.State Unit) JRunInterface.Frame Unit where
  step _ st := .ok ({ st with cursor := st.cursor.next, root := some zeroDig }, [7])
  ready _ _ := False
  events := []
  cover _ _ h := False.elim h

private def jFixSeg1 : TracedSegment (Fin 4) (JRunInterface.State Unit) JRunInterface.Frame Unit where
  step c st := if c = 1 then .error () else .ok ({ st with cursor := st.cursor.next }, [11])
  ready _ _ := False
  events := []
  cover _ _ h := False.elim h

private def jFixStmt : ClsStmt Unit := honestStmt () zeroDig 0
private def jFixRefused : ClsStmt Unit := honestStmt () zeroDig 1

/-- **Concrete J9 observation-boundary, `ChunkRef::derive`, and abort fixture**:
1. `jFixGeomTrained` matches the retained trained 3B J receipt (`itemLength = 125`,
   `padPositions = 3`, `verdictRow = 124`) and satisfies `JChunkGeom.Valid 128` (exact
   `ChunkRef::derive` agreement).
2. `jFixGeomMulti1` exercises the multi-chunk end-aligned branch `[45, 100)` of `chunkRanges`
   (`JChunkGeom.Valid 128`), and `jFixGeomAlt` discriminates length `52 ≠ 53`.
3. Over `JRunInterface.State Unit` with `Fin 4` uniform coins (2-frame local fixture, not a
   full 28-frame run): `c = 0` publishes `(jFixStmt, [[7], [11]])`; `c = 1` emits internal
   prefix `[7]` yet `jCompletedReceipt` suppresses it to `(jFixRefused, [])` with exact
   probability `1/4 ∈ (0, 1)`. -/
theorem jLeakage_boundary_fixture :
    let trOf := fun c : Fin 4 => runTrace c [jFixSeg0, jFixSeg1] jFixInitState
    jFixGeomTrained.Valid 128
    ∧ jFixGeomAlt.Valid 128
    ∧ jFixGeomMulti1.Valid 128
    ∧ jFixGeomTrained.itemLength = 125
    ∧ jFixGeomTrained.padPositions 128 = 3
    ∧ jFixGeomTrained.verdictRow = 124
    ∧ jFixGeomTrained.contentLengthN ≠ jFixGeomAlt.contentLengthN
    ∧ jCompletedReceipt jFixStmt jFixRefused (trOf 0) = (jFixStmt, [[7], [11]])
    ∧ (trOf 1).frames = [[7]]
    ∧ jCompletedReceipt jFixStmt jFixRefused (trOf 1) = (jFixRefused, [])
    ∧ (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
        {c : Fin 4 | jCompletedReceipt jFixStmt jFixRefused (trOf c) = (jFixRefused, [])}
        = (4 : ℝ≥0∞)⁻¹
    ∧ (0 : ℝ≥0∞) < (4 : ℝ≥0∞)⁻¹ ∧ (4 : ℝ≥0∞)⁻¹ < 1 := by
  dsimp only
  have hacc0 : jCompletedReceipt jFixStmt jFixRefused
      (runTrace (0 : Fin 4) [jFixSeg0, jFixSeg1] jFixInitState) = (jFixStmt, [[7], [11]]) := by
    simp [runTrace, jFixSeg0, jFixSeg1, jCompletedReceipt, completedFrames, Trace.publicView,
      Trace.outcome, Except.map]
  have hfr1 : (runTrace (1 : Fin 4) [jFixSeg0, jFixSeg1] jFixInitState).frames = [[7]] := by
    simp [runTrace, jFixSeg0, jFixSeg1, Trace.frames]
  have href1 : jCompletedReceipt jFixStmt jFixRefused
      (runTrace (1 : Fin 4) [jFixSeg0, jFixSeg1] jFixInitState) = (jFixRefused, []) := by
    simp [runTrace, jFixSeg0, jFixSeg1, jCompletedReceipt, completedFrames, Trace.publicView,
      Trace.outcome, Except.map]
  have hset : {c : Fin 4 | jCompletedReceipt jFixStmt jFixRefused
      (runTrace c [jFixSeg0, jFixSeg1] jFixInitState) = (jFixRefused, [])} = {1} := by
    ext c
    fin_cases c <;>
      simp [runTrace, jFixSeg0, jFixSeg1, jCompletedReceipt, completedFrames, Trace.publicView,
        Trace.outcome, Except.map, jFixStmt, jFixRefused, honestStmt]
  have hprob : (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
      {c : Fin 4 | jCompletedReceipt jFixStmt jFixRefused
        (runTrace c [jFixSeg0, jFixSeg1] jFixInitState) = (jFixRefused, [])} = (4 : ℝ≥0∞)⁻¹ := by
    rw [hset, PMF.toOuterMeasure_apply_singleton]
    norm_num [PMF.uniformOfFintype_apply]
  exact ⟨by decide, by decide, by decide, rfl, rfl, rfl, by decide, hacc0, hfr1, href1, hprob,
    ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top, ENNReal.inv_lt_one.mpr (by norm_num)⟩

/-- **Standard D103 non-vacuity spec for `Lib/SegmentRun/JPrivacy/Leakage.lean`**:
witnesses exact `ChunkRef::derive` agreement on the retained 3B J geometry (`125 / 3 / 124`),
multi-chunk end-alignment, explicit 38-key statement inventory, length discrimination, and
prefix-suppressing abort at `jCompletedReceipt`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin 4
  premises c :=
    c ≠ 1
      ∧ jFixGeomTrained.Valid 128
      ∧ jFixGeomMulti1.Valid 128
      ∧ jFixGeomTrained.contentLengthN ≠ jFixGeomAlt.contentLengthN
      ∧ jStatementTopKeys.length = 38
  honestAccepts c :=
    jFixGeomTrained.padPositions 128 = 3
    ∧ jFixGeomTrained.verdictRow = 124
    ∧ jCompletedReceipt jFixStmt jFixRefused (runTrace c [jFixSeg0, jFixSeg1] jFixInitState)
        = (jFixStmt, [[7], [11]])
    ∧ (runTrace (1 : Fin 4) [jFixSeg0, jFixSeg1] jFixInitState).frames = [[7]]
    ∧ jCompletedReceipt jFixStmt jFixRefused (runTrace (1 : Fin 4) [jFixSeg0, jFixSeg1] jFixInitState)
        = (jFixRefused, [])

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 4),
   ⟨by decide, jLeakage_boundary_fixture.1, jLeakage_boundary_fixture.2.2.1,
    jLeakage_boundary_fixture.2.2.2.2.2.2.1, jStatementKeys_counts.1⟩,
   ⟨jLeakage_boundary_fixture.2.2.2.2.1, jLeakage_boundary_fixture.2.2.2.2.2.1,
    jLeakage_boundary_fixture.2.2.2.2.2.2.2.1, jLeakage_boundary_fixture.2.2.2.2.2.2.2.2.1,
    jLeakage_boundary_fixture.2.2.2.2.2.2.2.2.2.1⟩⟩

end Fixtures

end ZK60.Lib.SegmentRun.JPrivacy.Leakage
