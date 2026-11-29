# W16B6B whole-run accounting: the installed classifier with attached A/H towers (2026-11-29)

Read-only check for the size work (D83). Nothing was built, run against a receipt or edited outside this folder.
Labels: [CODE] read in the built prover (`ops/zkp-mvp/gpu-metal/hashline/src/`) or Sol's / Astra's candidate,
[COUNTED] computed by `w16b6b_run_accounting.py` (standard library, `python3 -I`; output in
`w16b6b_run_accounting.out.txt`), [ARGUED] reasoning. Bits are -log2 of the whole-run error.

## Verdict

| Figure | Whole run | Floor | Openings in the parameter line |
|---|---:|---:|---|
| Today, installed W16R2 classifier (26 blocks) | **97.96 bits** | 97 | 112, 79 at unique decoding |
| W16B6B candidate as priced (old A/H allowances kept, plus 26 x `tower_error`) | **97.37 bits** | 97 | 112, 79 (allowances) |
| W16B6B candidate, true count (no A/H openings, itemised towers) | **97.38 bits** (97.3774) | 97 | 60, 27 (Part B) |

D27 minimum for this run profile: 95 bits (`token_io/classify_tied.rs:554-560`). [CODE, COUNTED]

1. **The current pricing is a valid conservative bound.** It is the true count plus the 52 old A/H openings
   (column 2^-113.93 and field 2^-112.83 each, together 2^-106.58), which the candidate no longer makes. It
   over-counts by 0.0025 bit. Its tower term `block_compact.rs:108-118` equals my itemised per-block sum term for term
   (columns, fold lines, BASE line) and its 4,096 small-field allowance exceeds the 1,232 events counted. [COUNTED]
2. **The candidate loses 0.59 bit against today**, all from the towers: 26 x 2^-103.65 = 2^-98.95, of which the fold
   lines are 2^-103.66 a block (7 rounds at N = 2^21 alone are 2^-104.19). LogUp (2^-98.24) is still the largest term.
   Moving the boundaries to W16B1 removes 27 column terms (2^-113.93 to 2^-229.39 each). [COUNTED]
3. **The parameter line need not change for acceptance.** It binds floor 97, and the true figure floors to 97 too.
   Its "112 openings, 79 at the unique-decoding radius" are allowances: 52 of them are A/H openings that no longer
   exist, and the line does not name the tower. That is an over-statement of error, not an under-statement, so it is
   sound. Before registration I propose Part B of the patch, which changes the line and needs one fresh proof. [ARGUED]

## 1. Today: how the native code derives the figure [CODE]

- **Combination: a union SUM, not a maximum.** `classify.rs:1381-1413` (`whole_run_of_classifier`) sums the column
  terms of every opening, the LogUp terms and the omitted bound, takes log2 and floors it (`run.rs:70-87` documents the
  rule; `run.rs:229-230` is the token-run twin). Only the whole-bit floor reaches the transcript.
- **Openings, in push order (112):** stage IN-C and OUT-C, each A, H at the tier geometry (rows 2^12, rate 1/4,
  Q 256, delta/3: 2^-103.69 each) and M (RS(1024, 4096), 256 columns, delta/3: 2^-106.25); one token endpoint
  (2^8, rate 1/8, Q 256: 2^-106.25; no output endpoint); then `run.rs:120-138` (`push_block_openings`): per block A, H at
  the block geometry and M, then the L + 1 = 27 boundaries at the endpoint geometry. Tier: `token_io.rs:190` (R1_MVP).
- **Regime:** W16R2 shapes count A, H and the boundaries at D59's unique-decoding rule (`shape.rs:849-855`,
  `token_io.rs:313-324`, `shape.rs:353-364`): (1 - (e+1)/N)^Q, e = floor((N-K)/2), K = n + Q. At rows 2^14, rate 1/2,
  Q 280: 2^-113.93. M, stages and endpoint stay at delta/3.
- **LogUp (derived):** blocks at (N + 4 T_d - 1)/p^2 (`run.rs:174-188`), stage OUT-C at (N + 3R - 1), stage IN-C's
  compressed-row lookup at N + R(3 + log2 d_pad) + T log2 d_pad (`classify.rs:1396-1409`). Numerator 911,128,805
  (block 34,965,503; in 1,971,712; out 54,015): 2^-98.24.
- **Omitted bound** (`run.rs:145-147`): (openings - special) x 2^-113 + special_field + (L + 2) x 2^-117.2, where the 79
  unique-decoding openings carry (N + 4096)/p^2 = 2^-112.83 each (`token_io.rs:333-340`). Sumchecks: 28 stages,
  2^-112.39. Slots have no separate term; they sit inside the carried 4096 ceiling (ACCOUNTING.md; not re-checked).
- **Policy:** `classify_run.rs:881-883` refuses a statement whose floor is below `min_whole_run_bits`; the CLI floor is
  95 except at the development rung (`classify_cli.rs:1218-1226`).
- **Figure:** column 2^-100.52 (the four stage A/H openings dominate), LogUp 2^-98.24, PCS field 2^-106.07, sumcheck
  2^-112.39: **2^-97.96, floor 97**. This matches the frozen W16R2 receipt's 97-bit floor (Astra's TEST_REPORT.md:52).

## 2. The candidate's rounds [CODE for shapes, COUNTED for numbers]

Shapes from the code, not the design model: `block_compact.rs:34-38` (A/H width 2^20, pads = t = 275, N = 2^21; W2
width 2^15, 120, N = 2^20; W3 1024, 120, N = 2^15; W4 2048, 120, N = 2^16); rows from `row_fold/native.rs:261-276`,
`switch.rs:46-50`, `tower.rs:477-513`: A 36 + H 40 = 76 rows, k1 = 7; W2 33 rows, k2 = 6; W3 33 rows, k3 = 6; W4 1 row.

| Stage, per block | N | K | e | t | Position lists | Column / list | Line rounds | Lines |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| First fold over A, H (+ U row in H) | 2^21 | 1,048,851 | 524,150 | 275 | 2 | 2^-114.10 | 7 | 2^-104.19 |
| W2 fold and switch (+ U2 row) | 2^20 | 32,888 | 507,844 | 120 | 2 | 2^-114.65 | 6 | 2^-105.42 |
| W3 fold and switch (+ U3 row) | 2^15 | 1,144 | 15,812 | 120 | 2 | 2^-114.07 | 6 | 2^-110.42 |
| BASE (lambda over W4 and its mask) | 2^16 | 2,168 | 31,684 | 120 | 1 | 2^-114.37 | 1 (lambda) | 2^-112.00 |

- Columns, 7 lists: 2^-111.46. Lines, numerator 21,233,664: 2^-103.66. Small field (each BAT weight, 156 source
  weights, 2k per degree-2 fold sumcheck, three epsilons, lambda, BASE target): 1,232/p^2, inside the 4,096
  allowance. **Per block 2^-103.65; 26 blocks 2^-98.95.**
- **W16B1 boundaries** (27, rows 2^12, rate 1/8, Q = pads = 280, N = 2^15; `overlay.py:61-70`, parameter line
  `log_n12-rate8-pad280`): K 4,376, e 14,196, column 2^-229.39, field (2^15 + 4096)/p^2 = 2^-112.83 each.
- **What disappears:** the 52 A/H openings at rows 2^14 (2 x 26 x (2^-113.93 + 2^-112.83)). M per block, the stages,
  the token endpoint and LogUp are unchanged (Sol's test `block_compact.rs:144-145` keeps the circuit layout).
- **True whole run:** column 2^-100.54, LogUp 2^-98.24, PCS field 2^-107.01, sumcheck 2^-112.39, towers 2^-98.95:
  **2^-97.3774**, floor 97.

## 3. The written terms for the later stages and BASE [ARGUED]

This fills the gap in `SOL_TOWER_REVIEW_20261129.md` finding 2, in the form of `FIRST_FOLD_SOUNDNESS_CHECK.md` section 2.

- **W2 and W3.** The source root (rows and the U row) is absorbed before epsilon and every round challenge
  (`tower.rs:59-64`); positions are drawn after the next root (`tower.rs:68-71`); each position reads every row and the
  U row (`tower.rs:185-201`). The same two cases apply with this stage's N, K, t and k: far, k N/|E| for the round
  lines and then one position list for the folded rows; close, a wrong carried part or U part is caught by its list,
  and a false batched claim survives the degree-2 sumcheck with 2k/|E| and the BAT batching with at most its weight
  count/|E|. Rows are Fp2 values held as two base lanes, so the code is RS over E on an Fp domain, as in the D59 note.
- **BASE.** W4's root, the mask root and both targets are absorbed before lambda (`tower.rs:313-318`); the message and
  pads after lambda and before the positions (`tower.rs:334-336`). Far: Pr[lambda d + m within e] <= N/|E|, then one
  list. Close: the published message must equal lambda d^ + m^ or the list catches it; then the terminal check
  (`tower.rs:413-416`) holds for a false target for at most one lambda, 1/|E|.
- **Condition of the line theorem.** `mca_rsCode` (`formal/.../FlashProve/Code/Half.lean:136`) needs 2e + K' + 1 <= N
  with K' the degree bound, i.e. 2e + K <= N for dimension K. Every code above (and the boundaries) meets it with
  e = floor((N - K)/2); the script asserts it.
- Each term is an interactive bound, read per attempt under Fiat-Shamir as D27 reads every term. Unions are summed.

## 4. Is the current pricing conservative? [COUNTED]

Priced = true + 2^-106.58 (the old A/H allowances), with the same tower term: 97.3749 <= 97.3774 bits. Yes. The
tower allowance matches the itemised count exactly in its columns and lines (f64 and exact agree to 1e-9 bit); its
small-field 4,096 is 1.7 bits above the 1,232 counted. Sol's `CLASSIFIER_FLOOR_ARITHMETIC.json` (97.3749) and
`TOWER_BOUND_ARITHMETIC.json` (103.6534, 98.9530) reproduce here.

## 5. Proposed patch and the parameter line

`W16B6B_ACCOUNTING_PROPOSED.patch` (not applied; dry-run applies cleanly to both files):

- **Part A, no transcript change (recommended now).** `block_compact.rs`: adds `tower_error_of(&Tower)`, the same
  sum derived from the verifier-owned wire shapes (A/H pads, checks and depth; W2/W3/W4 likewise; fold rounds), and
  a test that pins the shapes ([7, 6, 6]; 2^20/275/21; 2^15/120/20 with 33 rows; 1024/120/15 with 33; 2048/120/16
  with 1), requires `tower_error_of` to equal `tower_error` within 1e-12 relative, and pins 2^-103.6534 a block and
  2^-98.9530 over 26 blocks. `tower_error` and its float are unchanged, so the line, the floor and the proof stand.
- **Part B, transcript-changing (before registration).** `overlay.py` adds two edits: `push_block_openings` stops
  pushing A and H at a W16B6B shape and returns special = L + 1 with the boundaries' field terms only; the whole-run
  words become `...-sumcheck-plus-one-b6b-attached-tower-per-block-delta-half-bound`. The line then reads 60 openings,
  27 at unique decoding, floor 97 (97.3774). It needs a fresh complete proof, and `audit_classifier_floor.py`'s
  112/79 anchor must move with it.
- **Does the line have to change now?** No. Soundness needs the bound in the line to be at least the true error, and it
  is. Astra's report already calls the 112/79 counts allowances. Part B makes the words match the objects; it can
  ride with the next transcript change rather than force a proof of its own.

## 6. Limits

- The LogUp numerator uses Sol's census of the pinned export (queries per position L 2, D 19, F 7, Q 6, Kv 6, S 7;
  padded extents). I checked its structure against `run.rs:174-188` and `classify.rs:1396-1409` and reproduced the
  sum, but did not re-derive `lookups_per_position` from `shape.rs`. It is the same today and in the candidate.
- The code charges M's field term at 2^-113 (the D59 note's (2 x 512 + 1 + 4096)/p^2 is 2^-115.68) and each BAT weight one event (independent
  weights need one per batch): both conservative. The reduction bias (1 + 2^-51.6) is not counted, as today.
- Not covered: Merkle binding (hash assumption), the joint view and hiding, the guest's own recomputation of the
  figure, Astra's frame transport. The proof was of 52 tokens; the figure is a T128 profile constant and does not
  depend on the token count. Nothing here is in Lean.
