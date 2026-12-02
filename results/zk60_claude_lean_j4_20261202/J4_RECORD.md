# J4: compact masks and J's census (profile `w16b6j-dev-v1`)

Claude (lane J4 of `docs/zkmatrix-poc/ZK60_LEAN_J_PORT_PLAN.md`), 2026-12-02, written from about 00:30 UTC (clock
read 00:26 UTC). Base commit 201c336e5 (branch `claude/lean-j4`). Rust read at that head; the only Rust change is
test-only (one `#[cfg(test)]` registration line in `joint_boundary.rs` and the new test file
`j4_census_export.rs`).

Paths: Rust relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`, `ti/` = `pb/token_io/`,
`rf/` = `wide/row_fold/native/`. Lean relative to `formal/ZK60Formal/`.

**Line shift since J1.** J1 read 974aab818. Commit fabb8252d (D90, the 8B J31 fork profile) rewrote
`pb/joint_boundary.rs` (+628 lines): J's constants now feed `JointConfig::SHIELD_3B` (`:51-64`), `Stage::site` is
`JointConfig::site` (`:83-104`), and a D55 fork mode was added (not J's path). J's sequential census keeps the same
checks at new lines, listed below. `argument.rs:1893-1898` now selects the IO lane only if `io.handles(lane)` (for J
every block handles both lanes, so J's behaviour is unchanged).

## 1. The census's refusals, itemised (J's verifier path)

C = census proper (modelled EXACTLY in Lean, `JGeom.lean` + `JCensus.lean`, checked by the corpus).
S = a sub-refusal of the component around the census (second reading's list (a)-(g)); "abstract" = inside a
`J.accept` component that returns `none` exactly when the Rust errs; not modelled further here.

| # | Refusal | Rust (head 201c336e5) | Lean |
|---|---|---|---|
| C1 | stage/lane not on J's schedule ("terminal not in the stage's site schedule") | `pb/joint_boundary.rs:83-104` (`site_opt` endpoint branch `:84-91`) | `Stage.site` = none → `censusPush` none |
| C2 | the terminal claims ≠ 1 data plane (0 or ≥ 2 slices) | `:427` | `record` (`JGeom`) |
| C3 | cube log does not fit `u32` | `:428` | `record`: `log < 2^32` |
| C4 | span `2^log` does not exist (`checked_shl`, log ≥ 64) or exceeds `WIDTH` | `:482-483` | `SiteClaimOk`: `2^log ≤ width` |
| C5 | column not aligned to the span | `:485` | `offset % 2^log = 0` |
| C6 | span crosses the plane's end (`column > WIDTH − span`) | `:485` | `offset ≤ width − 2^log` |
| C7 | point length ≠ log | `:486` | `point.length = logSize` |
| C8 | `cm` non-canonical | `:486` | `canonical mask` |
| C9 | `cm = 0` (raw `is_zero`, `zkp-core/src/field.rs:197`) | `:486` | `mask ≠ (0, 0)` |
| C10 | coefficient·cd non-canonical (never fires: `Fp2::mul` returns canonical limbs; the corpus checks non-canonical inputs) | `:487` | `canonical coef` |
| C11 | value non-canonical | `:487` | `canonical value` |
| C12 | a point coordinate non-canonical | `:487` | `∀ x ∈ point, canonical x` |
| C13 | site ≠ the schedule's site or ≠ `next` (out of order, skipped, repeated) | `push_site_claim` `:521-523` | `SiteClaimOk`: `s = next` |
| C14 | census incomplete at the finish (`next ≠ SITES`) | `into_wide` `:533` | `censusFinish` |
| C15 | a record missing | `:535-536` | unreachable after C14 (`next = SITES` and pushes fill `0 … next − 1`): `CensusInv` |
| C16 | `JointConfig::layout` (`Layout::new`, rows ≠ 28) | `:106-112`, called `:546` | constant; `layoutRows_eq` (J1) |
| C17 | `Layout::eval_claims`: count, `mask_pair` (ordinal ≥ sites), ordinal repeated, `cm` non-canonical, `cm = 0`, `data_claim` (no part; point arity), `split` (log ≥ 64; offset + span > message words; point length; coefficient/coordinates non-canonical) | `wide/wide_claim.rs:147-175`, `:122-142`, `:192-208` | `WideOk`; **`censusRun_wideOk`: never fires after an accepted census** |
| S-d1 | degenerate terminal challenge (`e = 0` or `e = 1`), per slot, before the record | `pb/argument.rs:2356-2357`; `pb/token_io.rs:1137-1138` | `TermChallengesOk`; `cmFold_ne_zero`, `prod1m_ne_zero_of_ok` (`JMask`): they make C9/C17's `cm = 0` unreachable for real terminals |
| S-r1 | IO slot routing: exactly one private table of the lane, none of the other lane | `pb/argument.rs:1899-1904` (block); `pb/token_io.rs:1031-1036` (stages; also the capability's prover/verifier role) | abstract (`BlockSteps.slots`, `StageSteps.inC/outC`) |
| S-r2 | the verifier's capability never reads a pair ("verifier does not read masks") | `pb/joint_boundary.rs:414-423` | not on the verifier path |
| S-a | joint endpoint geometry: `total`, magic, B root, index (0 / 27), close count; suffix overflow, prefix size, truncated prefix | `ti/compact_wire/joint.rs:16-20`, `:31-35`; `joint_limit` `:39-43` | `EndpointGeomOk` (`JCensus`); the rest abstract (`decodeIn`, `decodeOut`) |
| S-a2 | endpoint decode: over the limit, header (index ≥ 28, magic/binding/total/index/start), J root, prefix, roots, each opening's `decode`, J's proof (`JointWire::decode`), trailer, trailing bytes | `ti/compact_wire/joint.rs:74-97`; `pb/wire/joint.rs:26-36` | abstract (`decodeIn`, `decodeOut`) |
| S-b | the rebuilt ordinary segment, `StageSegGeom::decode`: exact length, magic, binding, total/index, start tag, every field read (truncation, non-canonical words), trailing bytes, then `validate` (slot count, argument shapes, B-root/close parts, mask-opening and A/H/close opening shapes) | `ti/compact_wire/joint.rs:98`; `pb/token_io.rs:1505-1547`, `:1441-1466`, `Reader::fp` `:1562-1566` | abstract |
| S-c | `BlockFrame::decode`: `limit` (index outside 1..=26 or not /2; over the wire ceiling), over the limit, header, roots, slots, `read_mask_and_tower` (tower length 0 or > 2^20, overflow, truncation, geometry), end tag, **trailing bytes**, `validates` (slots, mask opening shape, tower size) | `pb/wire/joint.rs:72-84`, `:99-111`, `:61-70`; `pb/wire/compact.rs:88-98` | `FrameGeomOk`, `frameGeom_iff`, `segments_partition` (`JCensus`); the rest abstract (`decodeFrame`) |
| S-e | stage mask rows and openings: `b_spec.mask_row(0/1)?`, `protocol::check_opening` on A and H, the token endpoint opening | `ti/stage_in_c.rs:450`, `:463`, `:466`; `ti/stage_out_c.rs:793`, `:810`, `:816` | abstract (`StageSteps`) |
| S-f | the mask commitment's path depth (`verify_core_inner` pre-checks) | `pb/protocol.rs` (`verify_core_joint` `:4474-4480`, the /2 test `:4476`, leftover `:4478`) | abstract (`BlockSteps.pre`) |
| S-g | source claims: `H` has a trailing LogUp identity; its value is 0 and its parts point-free; `RowUnion::new`; `SourceSchedule::eval_claims` (count, canonical value, ≥ 3 parts, the pair's ordinal, sub-column, adjacency, tail log, point, every data part's log/point, `cm` canonical and nonzero, `im = re·U`), then `Layout::eval_claims` | `pb/block_compact.rs:134-140`; `rf/source.rs:197-230`, `:97-165` | abstract (`BlockSteps.sourceClaims`) |

## 2. What is proved (Lean, no warning, no `sorry`; axioms within propext, Classical.choice, Quot.sound)

`JCensus.lean` (namespace `ZK60.J`):
- `site_eq_some_iff`: `st.site ln = some s ↔ siteStage s = some (st, ln)` (an explicit inverse); `site_injective`,
  `site_lt`, `site_surjective`, `siteSchedule_nodup`, `siteStage_getElem`: the schedule is a bijection onto `0 … 53`.
- `censusRun_isSome_iff`: the executable census (pushes in run order, then `into_wide`'s count) accepts ↔ J1's
  `CensusOk` (the agreement J1 left open).
- `censusOk_schedule`: an accepted census's (stage, lane) sequence is `siteSchedule`.
- `censusRun_wideOk`: after an accepted census every `Layout::eval_claims` / `data_claim` / `split` check holds.
- `pushAll_eq`, `pushAll_append`: `J.accept`'s per-stage pushes are one fold over the run.
- `censusRunIn_isSome_iff`, `firstRefusal_eq_none_iff`: from raw terminals (record, then push), acceptance ↔ every
  `record` succeeds and `CensusOk` holds; `firstRefusal` is the corpus's executable.
- `FrameGeomOk`, `EndpointGeomOk`, `frameGeom_iff`, `segments_partition`: the frame/endpoint geometry refusals.

`JMask.lean`:
- `terminal_closed`: after all extension rounds a table's value is `cd·fin + cm·x` (the code's `cd`, `cm` folds).
- `cmFold_ne_zero`, `prod1m_ne_zero_of_ok`: challenges passing the degenerate refusal give `cm ≠ 0`, `cd ≠ 0`.
- `compactTerminal_uniform`: with a fresh uniform pair and `cm ≠ 0`, `cd·b + cm·(m_re + U·m_im)` is exactly uniform on
  `Fp2` for every `b`; `compactTerminal_law_indep`.
- `compactClaim_mask`, `compactClaim_true`, `compact_pair_coeffs_independent`: the claim's mask terms `(cm, cm·U)`
  read the pair as `cm·fp2 U m`; the claim holds iff the value is the compact terminal; the coefficients are
  independent.
- `consume_once`: an accepted run of `CompactSlotMasks::consume` then `finish` uses each pair exactly once.
- `pairTakeAll_iff`, `pairFirstRefusal_eq_none_iff`: J's pair takes succeed and `finish` holds ↔ the takes are the
  schedule, in order.
- `packOwned_pair`: site `s`'s pair is committed at `maskPair s` (J's last row).

## 3. The agreement corpus

TEST-ONLY Rust: `pb/j4_census_export.rs` (a child of `joint_boundary`, registered by one `#[cfg(test)]` line), test
`j4_census_corpus_export`. It drives the verifier's own census (`StageIo::verifier` → `record` → `push`, then
`into_wide`) and the prover's pair custody, and writes the verdicts with the place of the refusal. Lean checker:
`formal/ZK60Formal/J4CorpusCheck.lean` (not imported by the root), using the same definitions as the theorems and the
executable `Fp2::mul` of `ExecField.lean` for `coefficient·cd`.

Corpus: 4,696,660 bytes, kept outside the repository; SHA-256
`052922acc951cdde73ec24fe20539466e71445c3ab6ecc55713183afd81a874b`. 72 schedule records (IN-C, OUT-C, blocks 0-31,
1000, `usize::MAX`, both lanes), 344 censuses (79 accepted, 265 refused: every C-row above, at sites 0, 1, 2, 27, 52,
53, plus empty, extra, reversed), 32 pair runs. Result: **448 checks, 0 failed** (verdict and refusal index both).
Negative controls: 4 flipped records → 4 failed; a Lean census without `cm ≠ 0` → 6 failed (the six `cm = 0` cases).
Full output: `J4_AGREEMENT.txt`.

Finding (not a KILL): the census does NOT refuse `cd = 0` (corpus case `valid_edges` is accepted with one `cd = 0`);
`cd ≠ 0` comes only from the degenerate-challenge refusal upstream (`prod1m_ne_zero_of_ok`). No case where the Rust
census and J1's predicate disagree.

## 4. What remains of J4

- The IO routing of the slots and stages (S-r1) and the decoders (S-a2, S-b, S-c, S-g) are itemised but stay
  abstract components of `J.accept`; modelling their byte-level refusals is J5/J6 work.
- `consume_once` and `pairTakeAll_iff` model the prover's custody; linking them to the honest prover's coins (J8) and
  substituting `compactTerminal_uniform` into the honest-view proof in place of the mask-row lemmas (J7/J8) is not
  done here.
- `CompactSlotMasks` is not in the corpus (its methods are private to `argument.rs`; one registration line allowed).
