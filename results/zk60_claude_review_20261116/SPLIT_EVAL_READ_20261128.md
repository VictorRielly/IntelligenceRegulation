# Second reading of ExecMleSplit.lean (the [A26] split evaluation) against the Rust, 2026-11-28

File read: scratchpad `lean_split/ExecMleSplit.lean`, 337 lines, SHA-256 c709ba62aec5b7bd6fdee276397bd1fe122e1f928ebc126bf48ffd27eddd7f5e.
Findings only; nothing was repaired. One Lean compile of four allowed (guard label claude-split-read-1, exit 0, 18 s).

## Verdicts

1. Model against the Rust, line for line: **stands with a limit** (the tree sum of rayon's reduce is argued, not proved; panics are modelled as refusals).
2. The main theorem as stated: **stands** (exact `Option` equality, refusals included; one hypothesis, met at the call site).
3. Content on chosen inputs: **stands** (ten points and two table lists, word for word; no refusal on well-formed inputs).
4. The twin of `tabVal`: **stands** (identical except the public arm; refusal for refusal; the mapped-away text hides nothing).
5. What the file does not do: **stands with a limit** (the verifier model `slotStep` still uses the full form; no theorem uses the twin).
6. Axiom check: **stands** (every theorem: a subset of propext, Classical.choice, Quot.sound; no sorry or escape hatch).

## Item 1: mle.rs 94-116 against ExecMleSplit.lean

| mle.rs | Rust | Lean (line) | Same? |
|---|---|---|---|
| 94-97 | `struct SplitEq { hi, lo }`, fields private | 54-56, fields public | same data; Lean can apply `evalExt` to any pair, the theorem (249) is only about `SplitEq.new` |
| 101 | `fn new(r: &[Fp2])` | 59 | same |
| 102 | `n = r.len()` | 60 | same |
| 103 | `lo_log = n / 2` (usize, floor) | 61 `n / 2` (Nat, floor) | same |
| 104 | `hi = eq_table_msb(&r[..n - lo_log])` | 62 `eqTableMsb (r.take (n - loLog))` | same: hi gets the first n - floor(n/2) words, msb form |
| 104 | `lo = eq_table_msb(&r[n - lo_log..])` | 62 `eqTableMsb (r.drop (n - loLog))` | same: lo gets the last floor(n/2) words, msb form |
| 108 | `fn eval_ext(&self, v) -> Fp2` | 73 `-> Option Fp2` | different by convention: a panic is `none`, as `evalMleExt` (ExecMle.lean 639-640) |
| 109 | `w = self.lo.len()` | 70, 74 `lo.length` inlined | same |
| 110 | `assert_eq!(v.len(), hi.len() * w)` | 74 first conjunct, else `none` | same under the convention |
| 112 | `par_chunks(w)` panics at w = 0 | 74 second conjunct `0 < lo.length` | extra refusal, never reached from `new` (lo has 2^floor(n/2) >= 1 entries) |
| 111-112 | `v.par_chunks(w)` | 70 `chunks lo.length v` (42-51) | same: consecutive slices of w, last shorter; chunk length is lo's length |
| 113 | `.zip(self.hi.par_iter())` | 70 `.zip hi` | same: chunk i with hi[i]; both zips stop at the shorter; under 110 equal (`chunks_spec`, 78-80) |
| 114 | `row.iter().zip(lo.iter())` | 65 `row.zip lo` | same: entry j of a chunk with lo[j] |
| 114 | `.fold(ZERO, \|a,(x,e)\| a.add(x.mul(*e)))` | 65 `foldl (fun a p => a.add (p.1.mul p.2)) Fp2.zero` | same: start ZERO, v-entry on the left of mul, accumulator on the left of add |
| 114 | `.mul(*h)` | 70 `(splitRow lo p.1).mul p.2` | same: inner value on the left, h on the right |
| 115 | `.reduce(\|\| ZERO, \|a,b\| a.add(b))` | 70 `foldl (fun a p => a.add term) Fp2.zero` | different association: rayon adds in a tree with any number of ZERO identities; Lean adds left to right |

Length cases: n = 0 gives hi = lo = `eqTableMsb []` (one entry, ONE), w = 1, both in Rust (`r[..0]`, `r[0..]`) and Lean (`take 0`, `drop 0`). n = 1 gives lo_log = 0, hi of two entries, lo = [ONE], w = 1; Lean `take 1`, `drop 1`, same.

Parallel reduce: the file treats it as ExecMle.lean does for `eval_mle_ext` (ExecMle.lean header 17-20, `mleSumExt` 636): a comment argument (file 15-18, 67-68), not a Lean theorem. The argument holds: every term is canonical (`canon_mul`, ExecField.lean 595, any inputs), `add` gives canonical words for any inputs (`canon_add`, ExecMle.lean 89), `toK_add` (ExecField.lean 570) is exact on canonical words, and `toK_injective` (ExecMle.lean 141) turns equal values into equal words; so any bracketing and any ZERO padding give one word. Checked numerically only: my Python ran five random trees with ZERO padding per input, all equal to the left fold.

## Findings, most serious first

1. **The verifier model does not use the twin.** `slotStep` calls `tabVals` (full form) at ExecBlockVerify.lean 350; no file of formal/ZK60Formal mentions `tabValSplit`, `SplitEq` or `HL_A26` (search, zero matches), and ExecMleSplit.lean is not in the tree. Thirty files of the tree mention `tabVal`/`tabVals`; none is restated for the twin. There is no twin of `slotStep` and no lemma that `slotStep` is unchanged when `tabVals` is replaced by `tabValsSplit` (the file says so: REPORT "Not done: a twin of slotStep"). The default branch is closed for one table list, not yet for the verifier.
2. **The hypothesis on rho is not discharged at `slotStep`.** The theorems need `∀ a ∈ rho, a.Canon` (file 285, 295). In the Rust, rho is `rho_full[..n]` of sumcheck challenges (argument.rs 2256-2257), words reduced by `reduce128`, so canonical. In Lean the fact is available by composing `scVerify_fin_eq` (HonestClassifyBlock.lean 80, premise `1 ≤ d`), `scCheck` passing the pair unchanged (ExecBlockVerify.lean 322-323), `scChal_canon` (ExecSumcheck.lean 172) and `List.mem_of_mem_take`; existing proofs do this (RunStgAlgPoly.lean 351-353). No lemma states it at `slotStep`; for d = 0 not determined (`scVerify_fin_eq` needs d >= 1).
3. **The tree sum is argued, not proved** (file 15-18, 67-68; mle.rs 115). Same standing as the existing `eval_mle_ext` model; sound as argued above.
4. **Panics are modelled as refusals.** mle.rs 110 (`assert_eq!`), rayon's chunk-size assertion and argument.rs 2267's slice are panics in the Rust, not `Err`; the model gives `none` / `.error` (file 74, 265-270), as `tabVal` already does (ExecBlockVerify.lean 248-253). Consistent with the tree's convention; whether a panic ends the verifier process was not re-checked here.
5. **Other full-form users, not covered and not affected by value:** `stageVals` (StageCheckDefs.lean 156; the stage slots, which per the earlier check also use the full form in Rust, token_io.rs) and the record checker program CheckR13Slots.lean 312 (`evalMleExt`, an executable checker with `main`, line 492). SplitEq is called in exactly one Rust place (argument.rs 2262; hashline's `mle` re-exports zkp-core's, hashline/src/mle.rs 2, Cargo.toml 33).
6. **The switch is not modelled, and need not be for values.** `a26_mle_on()` (argument.rs 1840-1843): on unless `HL_A26_MLE` is exactly "0". Off gives `eval_mle_ext`, which is `tabVal` itself; on gives the split, which the file proves equal; the split is built only when a public table exists (2262), and is used only in the public arm, so building it per table (file 257-259, 268) gives the same value. Only the refusal text depends on the switch.
7. Minor: the refusal text "panic: eval_mle_ext length" occurs in proofs at RunStgShieldToK.lean 748-752, 821, inside a statement of the form "there is a message"; a twin of those proofs would need the other text, but no statement depends on the text.

## Item 2 in plain words

`splitEq_evalExt` (file 249): for every list r of canonical words, of any length, and every list v (no premise on v, which may hold non-canonical words), building the half tables of r and evaluating v gives exactly the same `Option Fp2` as `evalMleExt v r`: both `none` (v of the wrong length) or both `some` of the same word. The hypothesis is not the conclusion, is satisfiable (item 3), and holds for all lengths; n = 0 and n = 1 need no side condition (the proof goes through `evalExt_halves`, 230-245, with `take`/`drop` and `List.take_append_drop`). The word equality is obtained in K = GF[u]/(u² − 7) (232-234) and `toK_injective`, not as a field reading only.

## Item 4

`tabValSplit` (260-271) against `tabVal` (ExecBlockVerify.lean 243-254): the eq arm (261-266 / 244-249) and the private arm (271 / 254) are the same text; the public arm differs only in `(SplitEq.new rho).evalExt v` for `evalMleExt v rho` and in the refusal text. `sel.mul x`, sel on the left, matches argument.rs 2268. The point is the same `rho` parameter `tabVal` receives (`rhoFull.take n`, ExecBlockVerify.lean 348), which is the rho the Rust passes to `SplitEq::new` at 2262. `tabValsSplit` (273-281) is `tabVals` (256-264) with the twin. `tabValSplit_mapError` / `tabValsSplit_mapError` (285, 295): on canonical rho, after replacing every refusal text by `()`, the two results are equal; so one refuses exactly when the other does and accepted values are equal (the proof's `subst` at 313, 327-328). Nothing but the text is mapped away.

## Item 3: inputs and values

My Python (scratchpad `split_read/gen.py`) transliterates field.rs 27-61, 103-116, 157-168 (word level, with the code's wrapping and EPSILON steps) and mle.rs 17-116 (eq_table, eq_table_msb, eq_point, eval_mle_ext, SplitEq); words drawn with seed 20261128 in [2, p), plus edge words. Lean values come from `#eval` in the compiled scratch file (`split_read/Read1.lean`, the file's text followed by my lines); `#eval` reduced every case. Each value is (c0, c1); split = full in Python and in Lean, and Lean = Python in every case:

| case | r length, v length | value (split and full, Python and Lean) |
|---|---|---|
| n0 | 0, 1 | some 2112831462993544511 16330638188616468087 |
| n1 | 1, 2 | some 15493619342031883383 10327567698393091989 |
| n2 | 2, 4; r = (p-1, 2^32), (2, p-2) | some 14221023801678851878 4744105957247892308 |
| n3 | 3, 8 | some 17537008927977209437 16132879442733427566 |
| n4 | 4, 16 | some 4435057621547051681 14048076116816276055 |
| n5 | 5, 32; v holds non-canonical words (2^64-1, p) and (p+3, 5) | some 7555577861863367166 8897338142587339764 |
| bad3x7 | 3, 7 | none (both) |
| bad2x8 | 2, 8 | none (both) |
| bad1x0 | 1, 0 | none (both) |
| ncr4 (outside the theorem) | 4, 16; r holds (p+5, 9) and (3, 2^64-2) | some 15408935975767000178 6291372364743007458 (still equal) |
| tabsA | rho of 3; [eq of 2 words at 1, pub of 8] | ok 9108879031386888349,16777873707789230679 3915206870860464236,1022962621875274001 (twin and tabVals) |
| tabsB | same with pub of 7 | error (both) |

Exact Fp2 arithmetic over integers mod p (a third computation, the MLE with variable j at bit n-1-j) gives the same words for n1, n2, n3.

## Item 6: axioms and text search

`#print axioms`, as printed: splitEq_evalExt, tabValSplit_mapError, tabValsSplit_mapError, chunks_spec, sum_range_mul_split, toK_eqTable_append, toK_eqTableMsb_append, toK_splitRow, toK_splitSum, evalExt_halves: [propext, Classical.choice, Quot.sound]; bit_add_low, idx_add_lt, canon_splitSum, canon_mleSumExt, SplitEq.evalExt, chunks: [propext, Quot.sound]; getD_take_drop, bit_add_high: [propext]. Text counts: sorry 0, axiom 3 (only the `#print axioms` lines 334-336), native_decide 0, unsafe 0, opaque 0, implemented_by 0, set_option 0, admit 0, partial 0, noncomputable 0. Hypothesis names: hU, hc, hi, hj, hk, hp, hq, hr, hrh, hrl, hs, ht, hv, hw; none is named like a conclusion and none restates one.

## The author's report, compared

It claims nothing beyond what I found. It says "not checked: that scCheck passes rs through unchanged"; it does (ExecBlockVerify.lean 322-323). It does not mention the two full-form users of finding 5. I did not check its list of honest-side callers of `tabVals` line by line.

## Not covered

The honest-side callers (HonestShield*, HonestClassifyBlock, BlockInstRead and others), one by one; whether d = 0 can occur for a block slot; `HL_A26_PCS_SPARSE` and the other switches; how a panic ends the Rust verifier process; Lean's Fp/Fp2 word operations against field.rs (taken from the tree; item 3 agreed on every input tried).
