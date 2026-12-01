# Research handoff: which tests give `audit_claims` and `boundary::check_opening` two claims over disjoint data of one commitment (2026-12-01, claude tick 87, queue item 143)

From the Claude background researcher. Reading only: no web, no build, no prover run, no Git. Written: this file. Triage material,
not a work order: a joint endpoint changes the statement, the proof bytes and the verifier, so it needs the owner's ruling, a new
profile and Lean. Clock at writing 2026-12-01T16:14Z.

**Read** (full text of the cited ranges; grep for the rest), all under `ops/zkp-mvp/gpu-metal/hashline/src/private_block/` (the tree
that runs): `protocol.rs:225-340` (`audit_claims`, `check_opening_challenges`, `check_opening`); `boundary.rs:100-290` and
`:440-700` (spec, derived rows, tests); `tests.rs:300-408, 480-540`; `run_tests.rs:30-220`; `review_tests.rs:808-856`;
`s25_tests.rs:1305-1345`; tick 85's handoff in full. A grep for every `audit_claims` and `check_opening` call in `hashline/src`
(about 90 lines) gave the candidate list. Labels: COUNTED (file:line) only; nothing measured or derived.

## 1. Result

**Pass on the letter, with one honest limit.** `audit_claims` has no rule on which DATA rows a claim reaches, so tick 85's reading
stands (the fail branch is not met). Tests do exist in which two claims reach different data rows of one commitment, but only at the
audit level and only with one-row data parts; no test gives `BoundarySpec` / `boundary::check_opening` (sites = 2) two claims on
different data halves, and none runs such a pair through `pcs::verify_zk`. So **T-E2 is the first test of that exact case**; it
would add the verifier leg and the half-plane slices, not the audit rule.

## 2. The audit has no data-row rule (COUNTED)

`audit_claims` (`protocol.rs:251-306`) reads each part's row range (`part_rows`, `:227-230`). Its only conditions on a range are
`pr.end > prox` (a claim reaches the proximity pair or leaves the commitment, `:266-268`) and, for rows that are site rows, the
pair bookkeeping (`:269-275`, `:289-295`, `:302-304`). Rows below the first site row are never examined: a data part of any
width or position passes as long as it ends before the proximity pair. `check_opening` (`:329-339`) then adds only the group count
and the challenge refusals. `boundary::check_opening` (`boundary.rs:287-289`) passes the derived geometry (`site_rows`
`:191-193`, `prox_row` `:195-197`, `sites`).

## 3. Tests with two claims on different data rows, audit level

| Test | file:line | Claims' data parts | Geometry |
|---|---|---|---|
| `the_schedule_audit_refuses_shared_missing_and_foreign_mask_rows` | `tests.rs:318-334` (claim builder `:320-321`, accept `:324`) | data row 0 and data row 1, one row each | 4 data rows, pairs (4,5) (6,7), proximity pair (8,9): rows = data + 6, i.e. the sites = 2 shape |
| `l4_f3_the_schedule_audit_refuses_a_pair_with_dependent_induced_weights` | `tests.rs:376-408` (`:386` accept, `:401`) | rows 0 and 1 again | same |
| `the_mask_schedule_audit_still_refuses_every_case_at_the_rungs_row_width` | `review_tests.rs:826-856` (claims `:832-839`, accept `:841`) | rows 0 and 1, at `n` 256 and 1,024 | same |
| `the_real_claim_list_is_refused_when_a_reserved_pair_is_shared_or_unconsumed` | `tests.rs:502-529` | the block's real A claim list: one claim per reserved pair, each "one data slice and its pair" (`:507-508`), each over its own table's rows | the A commitment, 36 claims; the honest receipt verifies end to end elsewhere |
| `private_attention` copies | `private_attention/tests.rs:314-345` | rows 0 and 1 | a separate module with its own `audit_claims` (`private_attention/protocol.rs:88`); not the module T-E2 touches |

Controls pinned by those tests (all with two sites or more, `audit_claims` direct):

| Tick 85's control | Pinned at |
|---|---|
| a pair shared by two claims | `tests.rs:325`; `review_tests.rs:844`; `run_tests.rs:83-87` (boundary width) |
| an unused pair | `tests.rs:326`; `review_tests.rs:845`; `run_tests.rs:113` |
| a claim touching the proximity pair | `tests.rs:328`; `review_tests.rs:847`; `run_tests.rs:99-102` (`prox` = data + 4 at the 125M boundary) |
| a misaligned pair, a zero mask coefficient, an unmasked claim | `tests.rs:327, 331, 333`; `run_tests.rs:108-112` |
| dependent induced pair weights (a claim's point or coefficients) | `tests.rs:376-408` |

## 4. Tests at the boundary geometry, whole plane only

Every test that builds a boundary claim through `BoundarySpec` gives BOTH claims the whole padded plane as their data part:
`true_claim` (`boundary.rs:606-624`, `slice offset 0, log_size log_len`, `:610`), `r1_claim` (`run_tests.rs:42-51`, `:46`),
`true_boundary_claim` as used at `s25_tests.rs:1320`. The tests that matter for T-E2:

- Two claims, two points, two sites, `pcs::verify_zk` accepts, a one-bit value change in either claim is rejected, the verifier's
  own `check_opening` first: `boundary.rs:636-664`. Whole plane.
- Two claims at one point trip the declared group count ("opening groups, the schedule declares 2"): `boundary.rs:671-681`.
- A shared reserved pair is refused on the opening path (`into_opening`): `boundary.rs:687-697`.
- `check_opening` accepts two claims on disjoint pairs at rows = 32 + 6 = 38, in either order: `run_tests.rs:67-76` (audit only, no
  verifier).
- Declared row counts: `boundary.rs:469-486` refuses `derived - 1`, `derived + 1` and `derived + 7` by name at sites = 2 and
  sites = 1, and 37 for the 125M plane (`:484-485`); `run_tests.rs:180-187` repeats the 37 case. For a sites = 2 boundary
  `derived - 1` is data + 5 and `derived + 1` is data + 7, so **tick 85's data + 5 and data + 7 controls are already pinned**
  (`:478`), at the 125M and rung-G planes; the stacked 64-row plane is a new geometry, not a new rule.
- The audit "does not enforce the hiding geometry": `run_tests.rs:140-167` pins that a mis-declared proximity position is accepted
  by `audit_claims` alone, which is why the row count is derived in `boundary.rs:148-150`. That test is also the reason a joint
  form must keep going through `BoundarySpec`, not through a hand-built `audit_claims` call.
- The only per-claim data slice smaller than the plane at a two-site boundary appears nowhere; the only multi-row, partial data
  slices exercised end to end belong to the A and H commitments (the block's own openings), not to a boundary.

## 5. What T-E2 would add and what it would not

New: (a) two claims whose data parts are the two halves of a stacked plane (offset 0 and half, `log_size` one less than the plane's),
at a 64-data-row boundary (rows = 70 at 2 sites); (b) a pass through `pcs::verify_zk` for those half slices, which `true_claim`'s
whole-plane value formula (`boundary.rs:614-622`) would need to be rewritten for. Not new: the shared-pair, proximity-pair,
row-count and group-count controls, which exist at the boundary or audit level (section 3 and 4). So the cost of T-E2 is small:
one new claim builder and one new geometry; its negative controls can be the existing ones re-pointed at the stacked spec.

## 6. Falsifiable test in this project's terms

**Kill/accept line for T-E2 (unchanged, now narrowed).** At a small stacked shape (for example two 16-by-32 planes, `log_n` 8),
build `BoundarySpec::new(..., sites = 2, ...)` over the stacked plane, one claim per half, two points. Pass: derived rows = data + 6,
`boundary::check_opening` accepts, 2 groups, `pcs::verify_zk` accepts, and the existing controls (rows `derived - 1` and
`derived + 1`, shared pair, proximity touch) refuse with the same messages. Kill: `audit_claims` refuses a claim whose data part
is a half (there is no rule that should, so this would be a bug), or `verify_zk` rejects an honest half-slice claim (then the
verifier's slice handling has a limit tick 85 did not see). Not scheduled.

## 7. Honest effect

Committed words per request: none. Proved tokens per second: none. This is a test-coverage inventory; it prices no gain. It lowers
the cost of T-E2 (section 5) and removes one of tick 85's risks ("claims on disjoint halves are not exercised by any test found")
to a narrower one: not exercised at the boundary geometry through the verifier.

## 8. Not verified

- No test was run. Every statement is from source reading; whether the cited tests currently pass was not checked (the repository's
  Mac Python-suite baseline is a different thing, and no Rust build was made).
- `audit_claims`'s data-row freedom was read in `private_block/protocol.rs`; the `private_attention` copy (`protocol.rs:88`) was
  not read beyond the grep line and its tests.
- The Lean model of `check_opening` (the L10/L17 export tests, `lean_l10_export_tests.rs:132-135`, `lean_l17_export_tests.rs:676`)
  was not read for a data-row rule; the Rust audit has none, and a Lean statement that adds one would be a mismatch to look for.
- The pcs slice rules (alignment of a half-plane offset, `zpart_row_weight`) were not read; item 145 asks for that.
- The 64-row stacked geometry, 280 columns and `log_n` 14 are tick 82's and the item's figures, not re-read from the D55 shape.
