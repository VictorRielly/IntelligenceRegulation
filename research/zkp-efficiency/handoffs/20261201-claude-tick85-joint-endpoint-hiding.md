# Research handoff: does the endpoint's hiding survive two planes in one commitment, and what must the rank tool include (2026-12-01, claude tick 85, queue item 126)

From the Claude background researcher. Reading plus one small toy run of an existing analysis script: no web, no build, no prover
run, no Git. Written: this file, `20261201-claude-tick85-joint-endpoint-rank-toy.py` (standard library; it loads
`scripts/zk60_fable_joint_rank.py` by path) and its output `20261201-claude-tick85-joint-endpoint-rank-toy.out.txt`. Triage material,
not a work order: a joint endpoint changes the statement, the proof bytes and the verifier, so it needs the owner's ruling, a new
profile and Lean. Clock at writing 2026-12-01T11:43Z.

**Read** (full text unless noted): tick 82's handoff (section 1 to 7); in `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`:
`endpoint_g.rs:1-260`, `boundary.rs:1-380`, `protocol.rs:205-420`; `ZK60_JOINT_VIEW_REVIEW_20260918.md` (all);
`ZK60_ENDPOINT_SIMULATION_MODEL.md` (all); `ZK60_PRIVATE_ENDPOINTS_AT_SCALE.md:105-150, 940-1120` (the rest by grep);
`scripts/zk60_fable_joint_rank.py:633-722` and its `analyze`; heads and asserts of `zk60_endpoint_view.py` and
`zk60_endpoint_fibre.py`; the remote branch's `scripts/zk60_native_joint_view.py` by grep only. Labels: COUNTED (file:line),
MEASURED (the toy, linear model only), DERIVED (arithmetic), ASSUMED.

## 1. Result

**Pass, with one correction to tick 82.** The single-endpoint argument carries over to two claims on one commitment, provided the
commitment has at least `2 * (claims + 1) = 6` free mask rows: a pair for each claim and a proximity PAIR. That is the rule the
boundary module already derives and enforces (`boundary.rs:12-26, 148-150, 186-188`: rows = data + 2 * sites + 2; the one-proximity-
row geometry has joint rank 5 of 6 and discloses one dimension). So:

- **The joint endpoint is 70 rows (64 data + 6), not "69 to 71".** 69 (the old five-row budget reused) is refused by the rule
  and by the toy (section 4). 71 (one spare row kept, as today's five rows keep one) is allowed by the argument but cannot be
  expressed through `BoundarySpec`, which refuses any declared row count other than the derived one (`boundary.rs:148-150`). Tick 82's
  plain-joint figure becomes 1,102,272 B (70 rows) to 1,104,512 B (71 rows) [DERIVED: tick 82's 2,240 B a row, 69 rows 1,100,032];
  the 1,100,032 end is withdrawn.
- **Two claims add no disclosed dimension in the linear model at 6 mask rows** (toy: 0 of 16 data unknowns), and they add 1
  dimension a column at 5 mask rows (toy: 4 of 16, n = 4 columns, so 2^14 words at n = 2^14).
- **The pads cover two claims' views.** The pad hypothesis is per row: the `d` distinct opened columns must satisfy `d <= q_pad`
  (`ZK60_PRIVATE_ENDPOINTS_AT_SCALE.md:964-988`, `pcs.rs:542-544` as cited there). A joint commitment opens one set of columns
  (280 at the 8B profile [the item's figure, not re-read from the shape]), not two, so each of the 70 rows still shows 280
  coordinates against its own 280 pads. Adding rows adds a pad block per row and nothing across rows.

## 2. What the checks do today for one endpoint (COUNTED)

| Check | Where | What it covers |
|---|---|---|
| geometry | `endpoint_geometry`, `protocol.rs:367-381`; `MASK_ROWS = 5`, `endpoint_g.rs:92` | rows = data + 5; prox row at data + 2 |
| claim shape | `check_endpoint_opening`, `protocol.rs:387-401` | exactly one claim, three parts (rows `0..data`, `data`, `data+1`), nonzero coefficients; challenge counts `&[1]`; `rho[prox]`, `rho[prox+1]` independent |
| schedule audit | `audit_claims`, `protocol.rs:251-306`: **not called for endpoints**; called through `boundary::check_opening` (`boundary.rs:287-289`) | one pair per claim, no pair shared, nothing but the proximity combination touches the proximity pair; needs `prox + 2 == rows` (`:253`) |
| joint view / rank | `zk60_native_joint_view.py` (only on `origin/zk60-native-jointview`, not in the working tree), fixed roles A, H, Input, Output; pad-rank check on the Input role only | rank of linear observations at captured challenges, one role a commitment |
| not run | `endpoint_g.rs:20-22`; `boundary.rs:35-38` | the joint-view, rank and CFS tools have not been run on a receipt carrying a generalised endpoint; the run-wide rank over A_k, the boundary and A_(k+1) "has no tool yet" |

The endpoint's five rows are a terminal pair, a proximity row at data + 2 whose neighbour is also required independent, and one
spare (`protocol.rs:383-386`; `ZK60_PRIVATE_ENDPOINTS_AT_SCALE.md:130-138`: 2 + 2 + 1, "the general minimum is `2 * claim_sites + 2`").
So today's endpoint is the one-claim case of the same rule with one spare row. Two claims need 6, plus the spare if kept.

## 3. What the joint form would reuse

`BoundarySpec::new(..., sites = 2, ...)` over the two planes stacked (rows 2 * t_pad by d_pad, log_n 14: 64 data rows) derives 70
rows, runs `audit_claims` and requires exactly 2 opening groups (`protocol.rs:329-339`: two claims at two points make two groups
unless their column weights coincide). `audit_claims` has no rule on which data rows a claim reaches, only that each claim carries
its own pair (`:262-300`); two claims over disjoint halves pass the code as read. No negative test of that case was found
[not searched beyond the files above]. The endpoint-specific parts (`IoSpec::endpoints_g`, two roles, `check_endpoint_opening`) would be
replaced, as tick 82 section 2(a) lists.

## 4. The toy (MEASURED, linear model only)

`zk60_fable_joint_rank.py`'s `commitment_with_values`, n = 4 columns, 2 data rows per plane, one `pairmask` member a claim, one
seed, exact rank over Fp2 coordinates (output file):

| Case | mask unknowns | disclosed dimension (of 8 or 16 data unknowns) |
|---|---:|---:|
| single endpoint, one claim, proximity pair | 16 | 0 |
| single endpoint, one claim, ONE proximity row | 12 | 4 |
| joint, 2 claims in 2 groups, own pair each, proximity pair (6 mask rows) | 24 | 0 |
| joint, 2 claims in 2 groups, own pair each, ONE proximity row (5 mask rows) | 20 | 4 |
| joint, 2 claims in ONE group, proximity pair | 24 (rank 18) | 0 |

The tool states its limit: a numerical rank at fixed public coefficients, "not a simulation proof". It models no pads, hash layer,
CFS channel or adaptive challenge.

## 5. What the rank tool must include for the joint form

1. A role "joint endpoint" with 70 rows, two claim groups of distinct column weights, rank(rho) = 2 * 2 + 2 = 6, and the three
   hypotheses of the at-scale document: H-pad per row with `d <= q_pad` (one set of 280 columns), H-pair for two claims (disjoint
   pairs, each an Fp-basis, neither touching the proximity pair), H-prox (`det(rho[prox], rho[prox+1]) != 0`).
2. Both claims' terminals: the A-side slots that read the endpoint's masks (the first block's input claim and the last block's output
   claim) now meet in one commitment. In today's tool they sit in two separate rank problems; in the joint form the two blocks' views
   share the proximity vector and the opened columns. The coupling should be block-diagonal apart from those two, but that is a
   claim for the tool to check, not one this tick shows.
3. The existing single-endpoint fibre and view scripts hard-code 2 vectors and 7 claim weights (`zk60_endpoint_fibre.py:114-117`), so
   they do not extend without edits; `zk60_fable_joint_rank.py` is generic and small-n.
4. The run-wide obligation (rank over all commitments holding an interior plane, `boundary.rs:35-38`) gains the joint endpoint as one
   member where it had two; the tool for it does not exist.
5. D8/D11, the caller-fixed-root and prior-public-history obligation, is unchanged in kind and applies to one root instead of two
   (`ZK60_PRIVATE_ENDPOINTS_AT_SCALE.md:1091-1105`; `ZK60_JOINT_VIEW_REVIEW_20260918.md:85-97`). The joint form puts both planes' columns
   under one salted leaf each; the leaf-salt argument is per leaf and does not change.

## 6. Falsifiable test (not scheduled)

**T-E2 (CPU, toy shape, no proof).** Build `BoundarySpec` at sites = 2 over two stacked planes at a small shape; open two claims, one on
each half, at two random points; run `check_opening` and `pcs::verify_zk`. Pass: derived rows = data + 6, the audit accepts, 2
groups, the verifier accepts; negative controls refuse with the module's own messages: a declared row count of data + 5 or data + 7
("declares ... rows"), two claims sharing one pair ("a reserved pair is unused or shared"), a claim touching the proximity pair.
Kill: the audit refuses disjoint-half claims, then the joint form needs its own audit and tick 82's byte figures stand only after
that work. A second test, T-E3 (analysis only): run the toy at n = 16, 4 data rows a plane, three seeds, with each hypothesis broken
in turn; the disclosed dimension should be 0 only when all hold.

## 7. Honest effect

Committed words per request: 70 committed rows for the endpoints against 74 today (2 * (32 + 5)), 4 rows or 65,536 base words of
2^14 columns; nothing on the 32 blocks. Proved tokens per second: none; bytes: the plain joint form 1,102,272 to 1,104,512 B against
today's 1,523,456 B (saves 0.42 MB, as tick 82, now 0.419 to 0.421 MB). On tick 82's base-receipt correction (the 8B small receipt of
about 36 to 38 MB) about 1.1%.

## 8. Risks and not verified

- The toy is one seed, n = 4, 2 data rows; a rank at fixed coefficients is not a privacy argument and does not cover pads, hashes,
  CFS, adaptive challenges or the integer range of the planes (`ZK60_PRIVATE_ENDPOINTS_AT_SCALE.md:1107-1119`).
- `BoundarySpec` reuse for stacked, distinct planes is not compiled or run here; claims on disjoint halves are not exercised by any
  test found.
- The 8B geometry (64 data rows, log_n 14, 280 columns) is taken from tick 82 and the item, not re-read from the D55 shape.
- The app's pins and Lean's `ExpectedIo` are item 127's.
- `zk60_native_joint_view.py` was seen by grep from a remote branch only; its treatment of a second endpoint role was not read.
