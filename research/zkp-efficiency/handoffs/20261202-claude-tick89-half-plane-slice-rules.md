# Research handoff: does the PCS accept a data part that is one half of the plane at a two-site boundary, and what does its value need (2026-12-02, claude tick 89, queue item 145; for T-E2)

From the Claude background researcher. Reading only: no web, no build, no prover run, no Git. Written: this file. Triage material,
not a work order: a joint or stacked endpoint changes the statement, the proof bytes and the verifier, so it needs the owner's ruling,
a new profile and Lean. Clock at writing 2026-12-02T00:14Z.

**Read** (full text of the cited ranges): `ops/zkp-mvp/gpu-metal/zkp-core/src/pcs.rs:76-91, 847-985, 1085-1227` (`Slice`, `ZPart`, `zpart_weights`,
`group_zclaims`, `zk_rhos`, `verify_zk`, the A26 sparse loop); the adapter `hashline/src/pcs.rs:34-58, 192-267` (`zpart_row_weight`, the
Metal fast path's `zpart_key_and_check`, `add_zpart_to_rho`); `hashline/src/private_block/boundary.rs:100-290, 560-664`;
`protocol.rs:222-310` (`audit_claims`); `argument.rs:748-770, 1120-1152, 1655-1781, 2617-2638`; `run.rs:813-819`; `layout.rs:1427`. Tick 87's
handoff in full. Labels: COUNTED (file:line) unless marked; nothing measured.

## 1. Result

**Pass.** A part whose slice is one half of a boundary plane is a valid slice, with no new rule in the PCS: the only conditions are
row alignment of the offset and a point of the slice's own arity. The builder change is small and sits in the test claim builder and in
`B::endpoint`, not in the PCS, the audit or the verifier. The fail branch (verifier treats a data part as the whole plane, or needs a
part per row) is not met.

## 2. The constraints on a data part (COUNTED)

For a part with `slice = {offset, log_size = ls}`, `point` of `ls` coordinates, `n = 2^log_cols`, `rows = cm.rows`:

| Constraint | Where | For a half plane (`ls = log_len - 1`, offset = data_rows/2 * n) |
|---|---|---|
| `ls >= log_cols` means a multi-row slice, and `offset % n == 0` | `pcs.rs:890-893, 906-909` (core), `hashline/src/pcs.rs:199-201, 217-219` (fast path) | holds: offset is a whole number of rows |
| No alignment of the offset to the slice size (no `offset % 2^ls`) | same lines: the only modulus is `n` | a half is aligned to its own size anyway (offset = size); a slice at any row start is legal |
| Rows used are `r0 .. r0 + 2^(ls-log_cols)`, `r0 = offset/n`; the core indexes `row_w[r0+i]` (a panic, not an `Err`, if out of range); the fast path asserts `r0 + n_rows <= rows` | `pcs.rs:893-895, 911-913`; `hashline/src/pcs.rs:203-206` | rows data_rows/2 .. data_rows: inside the data rows |
| `point.len() == ls` (arity), else the assertion "point arity != slice size" | `pcs.rs:905`; `hashline/src/pcs.rs:216` | the point has log_len - 1 coordinates, one fewer than the whole plane's |
| Row weight of row `r0 + i` is `coef * eq_table_msb(point[..lr])[i]`, `lr = ls - log_cols`; column key is `point[lr..]` (the last `log_cols` coordinates) on the whole row | `pcs.rs:908-914`; `hashline/src/pcs.rs:50-57` | `lr = log_len - 1 - log_n`; the key stays the last `log_n` coordinates, so the mask pair's tail is unchanged |
| Parts of one claim must share one column key | `pcs.rs:949` (`assert!(key2 == key ...)`) | holds: the half's tail and the mask parts' tail are the same `log_n` coordinates, as in `true_claim` |
| Claims group by key equality; the boundary requires exactly `sites` groups | `pcs.rs:954`; `protocol.rs:329-339` | two claims at two points: two groups; two claims whose last `log_n` coordinates coincide trip the group-count refusal, as today (`boundary.rs:671-681`) |

The verifier never evaluates the claim itself. `verify_zk` (`pcs.rs:1106-1119`) forms the row weights `rho_g` and column weights `cw_g` from
the parts and checks `<v_g, cw_g> = sum lambda * value`, then each opened column against `rho_g`. So how it "folds the rows into the claimed
value" is: row weights `coef * eq(point[..lr])` over the half's rows, `1` and `U` times `cm` on the pair, column weights `eq(tail)`. The claim's
`value` is an input, exactly as for a whole-plane claim.

## 3. What `true_claim` and the production builder would change

- **Test builder `true_claim`** (`boundary.rs:606-624`): the data part becomes `Slice { offset: half_rows * n (site 1) or 0 (site 0),
  log_size: log_len - 1 }` with a point of `log_len - 1` coordinates; `tail = point[(log_len - 1) - log_n ..]`; the value's row sum runs
  over `eq_table_msb(&point[..log_len - 1 - log_n])` against `fold(r0 + i)`; the mask parts and their value terms are unchanged.
  `test_point` (`:626-628`) takes `log_len - 1` coordinates. About six changed lines.
- **Production builder** `B::endpoint` (`argument.rs:2634-2638`): `slices: vec![(0, Fp2::ONE)]` becomes `vec![(offset_of_this_side, Fp2::ONE)]`.
  `build_claim` already takes the slice offsets from `p.slices` (`:1772-1776`), the table fills read `data[off + idx]` (`:881, 957, 977`), the
  fold-cache key carries `p.slices[0].0` (`:1151`), and `mask_eval_eq` addresses only the pair rows (`:1744-1763`). The same offset mechanism
  already carries the A commitment's multi-row slices at nonzero offsets (`a_off`, `argument.rs:2577`, 36 claims a block), which verify end
  to end in the block's openings. So no per-row part is needed.
- **Geometry**, not a slice rule: `boundary_spec` builds the plane from `t_pad x d_pad` (`run.rs:818`); a stacked plane doubles `rows`, so
  `data_rows`, `commitment_rows`, `io_mask_row` (`layout.rs:1427`) and the declared `endpoint_rows + 1` move together
  (`boundary.rs:148-150`). `MAX_LOG_LEN` is 24 (`boundary.rs:63`), so the stack's `log_len + 1` must stay within it.
- The `value` the sumcheck terminal supplies is the half's own MLE at its own point, so it does not change.

## 4. A side effect on the verifier loop (DERIVED)

`a26_supports` (`pcs.rs:1195-1207`) keeps the sparse column loop for a weight with at most half its rows nonzero. At a stacked 64-data-row
boundary (rows = 70 at two sites, tick 87's geometry) each group's `rho` touches 32 data rows plus 2 pair rows = 34 of 70, and 2 * 34 = 68
<= 70, so the sparse loop applies (the proximity weight stays dense). The unstacked 32-data-row boundary touches 34 of 38 and stays dense.
So a stacked boundary's column combination is 2 x 34 + 70 = 138 products a column against 3 x 70 = 210 dense (arithmetic only, no timing;
well under the 127 ms a block the sparse loop saves at the A and H commitments, and it applies to at most the two endpoint commitments).

## 5. Falsifiable test in this project's terms

T-E2 of tick 85, with tick 87's narrowing: at a small stacked shape (two 16-by-32 planes, `log_n` 8; so `log_len` 10 stacked, half arity
`9`), `BoundarySpec::new(..., sites = 2, ...)` with the stacked plane, one half-slice claim per site at two points. **Pass:** `check_opening`
accepts; `pcs::open_zk_fast` yields two group vectors; `pcs::verify_zk` accepts; a one-bit change to either value is rejected; the shared
pair, proximity touch and `derived -/+ 1` controls refuse with their existing messages; and a half-slice whose point has the whole plane's
arity trips "point arity != slice size". **Kill:** `verify_zk` rejects an honest half-slice claim, or the fast Metal path and the core
disagree on a half slice (the fast path has its own `zpart_key_and_check`, `hashline/src/pcs.rs:195-235`; it is the only place the
offset rule is written twice). Not scheduled.

## 6. Honest effect

Committed words per request: none from this reading. Proved tokens per second: none. This closes a feasibility question for T-E2: the PCS
side needs no change, so the cost of a stacked or joint endpoint is the geometry and the Lean statement, not a new opening mechanism. Tick 82
and 85 put the whole joint endpoint at 0.13% of the receipt at most and no time effect; nothing here changes that.

## 7. Risks

- The core indexes rows without a bounds `Err` (`pcs.rs:894, 912`): a builder bug panics, and the release profile of the shipped binary
  aborts on panic (per the repository's notes on `panic = abort`); the claim list is verifier-built, so no attacker-chosen slice, but a
  builder error is a crash, not a refusal.
- The slot-level plan path (`plan_plane`, `argument.rs:1564`) and the device table builds take `p.slices` offsets; whether a nonzero
  endpoint offset is covered by a test in those paths was not checked.

## 8. Not verified

- No test was run; whether the cited tests currently pass was not checked.
- No source of `Layout::io_mask_row` setup (`layout.rs:1410-1423`), `shape.endpoint_rows`, `stage_in`, or `token_io` was read for a place
  that assumes the endpoint plane sits at offset 0 (new item 146).
- The Lean model of `check_opening` and the slice rule was not read (new item 147); the Rust side has no data-row rule, and a Lean statement
  that adds one would be a mismatch.
- The device fast path was read, not run; the equality of its `ZKeyRef` with the core's `ZKey` on a half slice is reading only.
