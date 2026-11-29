# Research handoff: closed-form MLEs for the verifier's public tables, counted per class (2026-11-29, claude tick 77, queue item 114)

From the Claude background researcher. Reading and arithmetic only: no build, no run of the prover, no web search, no Git. Written: this file,
`20261129-claude-tick77-pubtable-closed-forms.py` (standard library; run as `python3 -I`; under a second) and its output `...closed-forms.out.txt` (32 checks, all pass).
Clock at writing 2026-11-29T12:18Z. Triage material, not a work order: a verifier change needs the owner's ruling and the security reading; no proof byte moves.

**Question.** Of the 8.05 M public entries a W16R2_8B verifier block builds (tick 70), say per class whether the multilinear extension at the slot's end point
`rho` is a product of per-axis factors or needs a sum over public words, and the Fp2 products each costs. Pass line: a per-class cost with the entries it removes;
fail line: a class that needs the full sum (rope with public cos/sin words) keeps its table.

**Read** (full text of the lines named; code under `ops/zkp-mvp/gpu-metal/`): `hashline/src/private_block/argument.rs:80-266` (`PubGen`), `2262-2268` (the verifier's evaluation),
`2379-2487`, `2579-2612` (`supp`), `2813-2875`; `argument_accuracy.rs:461-535, 537-568, 738-790`; `accuracy_act.rs:15-41`; `pad.rs:109-196` (`BitForm`, `closed_form_indicator`);
`range16.rs:198-242`; `zkp-core/src/mle.rs:80-116`. Records: `results/zk60_verify_1t_installed_20261127/` (README and `reading_t1a.txt`, the measured slot rows) and the tick 70 and 71 handoffs.
The 26 `silu_group_ids.bin` of the installed profile's retained verifier export (public data) were read for structure. Labels: COUNTED (file:line), MEASURED (record), DERIVED (script).

## 1. Result

**Pass on the letter for about half the entries, and a reduced sum, not a full table, for the rest.** Nothing in a block needs the cube-sized table. Every class falls in one of two forms (formulas checked against
the brute-force MLE over the prime 2^61-1 at small shapes; the algebra does not depend on the field):

| class | where | entries today (8B / installed) | form | Fp2 products after |
|---|---|---:|---|---:|
| causal mask | slots 4, 17 | 1,048,576 | closed form: the head axis sums to 1; `[j <= t]` is one recursion over the 7 position-bit pairs (2 products a pair) | about 28 |
| support of D | installed only, slots 0, 1, 14 | 0 / 1,572,864 | `BitForm::NotAllOne` (3,072 of 4,096: gap 1,024): `1 - x x` | 3 |
| support of F | slot 18 | 2,097,152 | 8B: `NotAllOne` (gap 2,048), `1 - x x x`, 2 products. **Installed: 9,216 of 16,384 is neither form** (`closed_form_indicator` returns `None`); the threshold `[j < c]` still has a recursion, here `(1-x1) + x1(1-x2)(1-x3)(1-x4)`, 4 products | 2 / 4 |
| byte table, 13 range columns | slot 19 | 14 of 25 tables x 16,384 | linear in the index bits, `sum 2^b x_b + const`: no extension product | 0 |
| range supports, activation support | slot 19 | 9 tables | `AllZero` or prefix (`NotAllOne`) forms | about 50 |
| gamma_a, gamma_m | slot 14 | 1,048,576 | **sum over the 4,096 source words** (period `d_pad` is a power of two; leading axis sums to 1) | 8,192 |
| rope cos, sin | slots 15 (Q), 16 (Kv) | 1,310,720 | **sum over the 8,192 words `tokens x half`**; head axis and the top bit of `i` drop out; sin is the same sum times `(2x - 1)` for that bit | 32,768 |
| group column | slot 18 | 2,097,152 (8B) | **sum over `hidden` source words**: 14,336 at 8B, 9,216 installed; row axis all live. The 26 layers' ids are interleaved (1,943 to 5,824 runs, 3 or 4 distinct ids a layer): no run-length shortcut | 14,336 / 9,216 |
| exp, activation tables | slot 19 | 2 tables | 256 words (exp); activation: the gate and group parts are prefix-restricted linear, the SiLU words are data: 12,288 words at three groups, at most 32,768 if the gate and group parts are not done in closed form (not checked) | 12,544 to 33,024 |
| folded public weights | slots 5-7, 10-13 | 40,960 | data per block: stays a table | 40,960 |

Totals (COUNTED, script part 2): 8B **8,052,736 entries to 108,879 to 129,359 products** (x62 to x74 fewer); installed **9,625,600 to 103,764 to 124,244** (x77 to x93). Of the installed entries 49.0% fall to a
closed form, 46.3% to a reduced sum over source words, 4.3% (slot 19) are mixed, 0.4% stay. The "fail" arm applies to rope, gamma and the group column only in this sense: they need a sum over public words, but over the
unpadded, unrepeated source (4,096 to 14,336 words), never the 2^19 to 2^21 cube, because the cube is a tiling or a gated copy of that source. The activation-table words are the only block-sized remainder in slot 19.

Two code facts that matter. (a) The prover side already has the structure: `PubGen` (`argument.rs:97-116`) describes masks, periodic words, rope, group column and support boxes by formula, and `pad.rs:149-196`
has the closed forms with a test that they equal the tables; the comment at `pad.rs:347-353` says the verifier still holds a materialised vector and that making it table-free is finding S9-F4's open request.
The verifier refuses descriptors on purpose (`argument.rs:1861-1863`) because they would come from the proof; a verifier that evaluates its own formula from its own shape and public data is a different thing.
(b) `BitForm` has two shapes only, and its docstring says a predicate that is neither has no cheap closed form (`pad.rs:109-113`); the installed support of F (9,216) is such a case, and a threshold recursion of at most 14 products covers it.

## 2. What it is worth (MEASURED rows, DERIVED saving)

The installed checker's rows for the nine slots that hold the public tables, one thread, one run, pinned binary (MEASURED, `reading_t1a.txt`): slots 0, 1, 4, 14 to 19 = 3.43, 3.41, 2.92, 8.40, 6.11, 1.66, 2.97, 21.36,
2.55 ms, median sum **52.5 ms a block**; that is 5.1 to 6.5 ns an entry (script part 3), so tick 70's replay (85 to 197 ms) was too high and the ceiling of any closed form is these rows. The seven slots without a public
table cost 1.6 ms together, 0.23 ms each, as a proxy for what stays in a row (rounds, claims, functionals). Saving a block = 52.5 minus nine such rows (2.1 ms; or three times that, 6.2 ms) minus the leftover products at
an upper 5.5 ns (0.6 ms): **45.6 to 49.9 ms a block** (DERIVED). Against the measured 338.9 ms block proof check: 13.5 to 14.7%; against a table's 740.0 ms wall: 6.2 to 6.7%; over 26 blocks 1.19 to 1.30 s of the
9.62 s of proof checks, 1.6 to 1.8% of the 73.8 s one-thread cold command (which is 82% three passes over the export, ticks 74 and 76). Verifier memory for the tables: 154 MB a block at 16 B to about 2 MB of source
words. The app's check lanes run four threads (the README's limits): the wall gain is that CPU figure divided by up to four, not a measured number.

## 3. Falsifiable tests (none scheduled)

- **T-C1 (equality, no timing; this tick's script is the model).** For each class at its real shape (8B and installed), evaluate the old path (table, `SplitEq::eval_ext`) and the new formula at 100 random Fp2 points
  from the transcript's own hash; edge shapes: `tokens < t_pad`, `per > group` (padded head slots), a support with a gap that is not a power of two. Pass: identical Fp2 elements on every point for every class, and the
  tamper tests (`tamper.rs`, the A26 negative controls) refuse the same proofs. Fail: any class differs; then that class keeps its table. The reference must be the table builder's definition, not the prover's code
  (finding F-1: a wrong table built the same on both sides still verifies).
- **T-C2 (timing).** The 27 November one-thread run with the new evaluator. Pass: the nine rows sum to 2 to 8 ms (predicted 2.7); kill: over 20 ms (the rows' cost is not in the tables, and the proxy for the table-free part is wrong).

## 4. Honest effect

Committed words per request: 0. Proof bytes: 0 (verifier-only; every table evaluates to the same field element). Proved tokens a second: 0 (checking happens after the clock). What it buys: about 46 to 50 ms of
one-thread verifier CPU a block and 150 MB less table memory; a candidate for the owner's list of verifier levers beside tick 73's live-only weight fold (33 to 67 ms assumed) and tick 74's per-request passes.
It does not touch the 37.9 s export pass. Needs the owner's ruling and the security reading. A verifier closed form that differs from the intended table does not just fail completeness: it changes the public predicate
the proof is checked against (the mask, the support, the rope words), a soundness matter, so the equality is to be stated against the definition and Lean's verifier model of the public tables (`ExecWeightFoldPubs` and
its neighbours) would need one equation per class. No new profile version is needed unless the owner counts a verifier change as one.

## 5. Risks and not verified

- The 52.5 ms is an upper bound on the table work: the rows hold more (the proxy of 0.23 ms a row is from the seven slots with no table; slot 18's row carries 38 tabs and its own `define`, not read for fixed costs).
- One run, one receipt, pinned binary older than the head, one thread; tables 10 to 17 ran 30% slower (cause unknown). Slot 0 and 1 rows are 6.5 ns an entry, higher than the rest: not explained.
- The 8B tick 70 counts were not re-derived; the installed counts are tick 71's. The slot 19 table list (25) and its mix were taken from tick 70; the activation words' count (3 or 4 groups: the export shows layers with 3 and with 4 distinct ids) was not tied to the table's `entries`.
- Closed forms were checked at small shapes by brute force, not at the real shapes; `slot_is_true_head` was assumed all-true at both profiles (`h_pad = q_heads = 32`); the multiplicity of `gamma_a` padded to `d_pad` (the code slices `..d_pad`, the export holds 3,072 words) was not traced.
- The sum over source words with base-field words could use `mul_base` (2 base products, not 5): not counted as a gain here.
- `CfsMask::eval_weights`, `finish_claims`, the lookup-table builders `lk_tables` were not read.
