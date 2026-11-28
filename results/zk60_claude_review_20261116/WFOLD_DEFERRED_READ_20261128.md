# Independent read: ExecWeightFoldDeferred.lean (2026-11-28)

File under read: the scratch file ExecWeightFoldDeferred.lean, SHA-256 905ff30a7cb5501e8bae2b7c72477194eb4d6efa536cec64d4c15da8280d332a, 452 lines, 25,611 bytes (both checked before reading). Second reader; findings only, nothing repaired. One compile used (exit 0, 3 s, peak 3.71 GiB).

## Verdicts
1. Model against the Rust: **stands with a limit** (every Rust line has a matching Lean line; the chunked walk, the rayon order and the i128-to-integer step are argued in docstrings, not proved).
2. Integer gap: **stands with a limit** (range bounds proved in the integers for every product and every prefix, any 64-bit word, |v| <= 128, at most wfBound terms; the i128 type itself is not modelled).
3. Core, matrix-level and bridge theorems as stated: **stands**.
4. Content: **stands** (36 of 36 values equal to an independent Python transliteration of the Rust).
5. What the file does not do: **stands with a limit** (it claims only the first half and does that; the remaining steps to foldTab are listed below).
6. Axiom and name check: **stands**.

## Item 1: Rust lines against the model
| Rust (zkp-core/src/mle.rs) | Lean (scratch file) | Same / different |
|---|---|---|
| 229-232 deferred_rows, 284-287 deferred_cols: on unless the variable is "0" (an unset or non-Unicode variable is on), read once per process (OnceLock) | Bool argument `on`, 89-93, 120-124 | Same; the model takes a value per call, which is more general than once per process |
| 250 / 300 bound test `n as u128 > i128::MAX as u128 / (u64::MAX as u128 * 128)` gives None | 69 wfBound, 90 and 121 `on = true ∧ n ≤ wfBound` | Same: compares rows (row fold) or cols (column fold), not strict on the Some side; on failure the model takes the field form, as the fall-through of lines 161/186 does. wfBound = 2^56 = 72057594037927936 in Lean (#eval) and in Python for the Rust expression |
| 271-272, 314-315 `wi.c0.0 as i128 * v` | 39 `(p.2.c0.v.toNat : ℤ) * p.1` | Same: u64 to i128 zero-extends, which is `.v.toNat` of the raw word (no reduction) |
| 269 / 312 `value(v) as i128` with `\|v\| v as i64` (161/186) | p.1 : ℤ with hypothesis -128 ≤ v ≤ 128 | Same for every i8 (sign extension is the integer); the hypothesis also admits 128 |
| 270 / 313 and 174 / 195 zero skip | 39 and 60 `if p.1 = 0` | Same in both forms |
| 253-259 / 303-307 reduce | 48-52 wfReduce | Same: s == 0 gives Fp::ZERO; unsigned_abs is natAbs; from_u128 is reduce128 (ExecField.lean 142, 148); negation is Fp.zero.sub |
| 276 / 317 Fp2::new (field.rs 149, plain constructor) | 55 | Same |
| 175 / 196 `acc.add(cw.mul_base(Fp::from_i64(v)))` | 60 `a.add (p.2.mulBase (Fp.fromI64 p.1))` | Same operand order; Fp.fromI64 (ExecMle.lean 53-54) matches field.rs 32-34 including `P - (x % P)` |
| 182-200 fold_cols: row `m[i*cols..(i+1)*cols]` zipped with c, rows in order | 73 `((m.drop (i*cols)).take cols).zip c`, 91/93 map over range rows | Same when the asserts 183-184 hold; total (shorter lists) where Rust would panic |
| 157-180 / 245-280 fold_rows: column j gets `m[i*cols+j]` with `w[i]`, i increasing; deferred walks `w.iter().enumerate()`, field walks `0..rows` | 97-98 wfRowsCol with getD; 122 uses w.length, 124 uses rows | Same when w.len() == rows (assert 159); the matrix theorem takes hw for this |
| 165-167 / 260-262 chunks of min(256, cols), per-task `sums` of 256, zip stops at oc.len() (268, 275) | not modelled; argued at 105-114 | The argument is correct, including the last short chunk and cols < 256: column c0+t reads index i*cols+c0+t for each i in order and only sums[t]/oc[t]. Confirmed by evaluation at 3x300 (last chunk 44), 2x512 and 4x5. Prose, not a theorem |
| 190 / 308 into_par_iter().map().collect(), 167 / 262 par_chunks_mut().enumerate() | List.map over List.range | Same order (indexed rayon iterators); prose, not a theorem |

## Findings, most serious first
1. The bridge ends short of foldTab and nothing in the tree uses the new definitions yet. No file under formal/ uses any wf name or the module (grep). `wf_fieldOut_wsumF` (438-441) gives `wsumF` of `weighted_j.mul (wordGF v)` for an arbitrary pair list; foldTab (BlockHostPub.lean 113-116) has `(eqTableMsb r).getD j.mul (wordGF (W idx j))`. Missing: (a) the multiplier. The verifier folds against `weighted_j = eq_j.mul_base(from_i64(m_j))` (accuracy_fold.rs 1076-1079), while natF (BlockR13HostExportCheck.lean 520-530) puts the multiplier inside each W value as `zw ... * zint (coefOf ...) k`, indexed by W's second argument (Wq/Wk/Wv: row; Wo/Wd: ix ld y; Wg/Wu: ix lf f). So a word lemma `(eq.mulBase m).mul (wordGF v) = eq.mul (wordGF (v*m))` is needed (true by canonicity and the reading, not in the file). (b) The Rust's eq is `eqTableMsb r`. (c) The index maps: foldTab reads `W (msbBits m idx) (msbBits n j)`, natF reads `ix ...` with strides dPad, qPad, fPad, and the Rust reads `m[i*cols+j]`; equality of these indices is not shown. (d) The row axis needs a transposed W and sums over i, not j; the summation order differs from foldTab's for one axis. That is harmless for canonical words, but it still needs a lemma. (e) There is no lemma that reads entry j of wfFoldRows/wfFoldCols with getD.
2. No-wrap rests on prose for the i128 type. `wf_term_bound` (165-176) and `wf_partial_bound` (203-224) prove that every product and every prefix state `(L.take k).foldl wfDefStep (0,0)`, for every k and both components, lies in [-2^127, 2^127) for ANY UInt64 words, |v| <= 128 and length <= wfBound. `wf_reduce_arg_bound` (234-238) gives natAbs < 2^128. The conclusion that the Rust's `+=` and `*` then do not wrap, so the i128 values are these integers, is only stated in docstrings (33-37, 198-202). The u128 arithmetic of the bound test is also only commented (66-68). I recomputed it: (2^64-1)*128 < 2^128; wfBound*(2^64-1)*128 <= 2^127-1; (wfBound+1)*(2^64-1)*128 > 2^127-1 (tight).
3. The model is total where the Rust panics: out-of-range slices, and cols = 0 in the row fold. rayon-1.12.0 slice/mod.rs line 289 asserts chunk_size != 0 in both forms, while the model returns []. This is unreachable from fold_with_mode: powers of two at 1053-1054, lengths at 1055-1057. The model-to-Rust link then rests on the asserts (158-159, 183-184) and the docstrings (82-88, 116-119). The theorems themselves need no matrix-length hypothesis because both sides read the same model lists.
4. The verifier does read these two switches. accuracy_fold.rs 1147-1148 says the verifier side "NEVER read[s] speed switches", but its call at 1150 reaches mle.rs 160/185, which read HL_FSP_ROW_FOLD / HL_FSP_COL_FOLD. The file's matrix theorems (346-361, 366-388) are what make this harmless, under findings 2 and 3.
5. The i32 folds are not covered. wfBound fixes max_abs = 128. fold_rows_i32 (mle.rs 202-224, deferred with max_abs 2^31) is called at hashline/src/zk.rs 2119 and 3995 and at layer.rs 718 and 1685, on activation planes h8/h16. fold_cols_i32 (321-333) has no deferred form. Neither is on accuracy_fold's path. Whether those call sites are on the installed profile's verifier path: not determined (settled by tracing the installed profile's verifier entry).
6. -128 is not a gap. fold_with_mode refuses it (line 1073, has_i8_min at 45), while the file allows [-128, 128], a superset. The Legacy-stack calls (private_block/argument.rs 3244, 3385) fold directly against eq_table_msb with no multiplier and no -128 refusal. The file's theorems also cover them (any words, -128 allowed).
7. Minor citation: the docstring at 85 cites fold_with_mode "lines 1052-1059" for the refusal; the test spans 1053-1061.

## Item 3 in plain words
- `wf_out_eq` (319): if every value is in [-128, 128] (true of every i8: the type, not an assumption the caller must establish) and the list has at most wfBound pairs (from the bound test), then the deferred word equals the field word, as Fp2 structures (word equality, the strongest form). There is no hypothesis on coefficient words, so non-canonical words are included. It is not a restatement and is satisfiable (item 4).
- `wf_foldCols_eq` (346): for every shape and every c, a matrix with entries in [-128, 128]: switch on equals switch off, as lists of words. The off side (93) is lines 190-199. The on side covers both the Some and the None branch.
- `wf_foldRows_eq` (366): the same, plus `w.length = rows`. That is the assert at 159, which the caller supplies at 1057 (`outputs != eq.len()` with outputs = rows). The case w.len() != rows is excluded, but the Rust aborts there. Empty matrices, rows = 0 and cols = 0 are all included (trivially).
- `wf_fieldOut_wsumF` (438): for values in (-2^64, 2^64) and any words, the field form equals `wsumF` of `c.mul (wordGF v)` (word equality; the zero skip is absorbed because the accumulator is canonical).

## Item 4: inputs and values
I transliterated mle.rs 157-200 and 245-319 and field.rs 27-116, 149-171 into Python, with a wrapping i128 that counts wraps (0 wraps seen). Both Python forms agree on every case. All 36 Lean values (#eval of wfFoldRows/wfFoldCols with on = true and on = false, and wfDeferredOut/wfFieldOut directly) equal the Python words:
- all-zero 2x4 (row and column fold);
- 1x1 [127] with word (P-1, 2^64-1): (18446744069414584194, 545460846338);
- 1x1 [-128] column fold with word (P, 2^32): (0, 18446743519658770433); 1x1 [-128] row fold with (2^64-1, P);
- 2x7 with entries 127/-128/±1/0 against the words 0, 1, 2^32-1, 2^32, P-1, P, 2^64-1 in both components (both axes);
- sums negative before reduction: 1x4 column fold (18446744069414584273, 4294967151) and a 2x2 row fold;
- row folds 3x300 (last chunk 44), 2x512 and 4x5, generated by formula;
- column folds 5x4 and 3x300;
- pair lists: mixed (values 0, 128, -128, 127, -1 with non-canonical words) (545460846591, 1095216660225); empty; a cancelling pair (0, 0); (-1, (P, 0)) giving (0, 0).
All cases ran at full size; none was reduced. Scripts: the scratch directory's gen.py and cmp.py.

## Item 6
#print axioms for all 26 theorems. The eight headline theorems print [propext, Classical.choice, Quot.sound]. The helpers print subsets of that set. No axioms: wf_if_pos, wf_if_neg, wf_fp_zero_canon, wf_fp2_ext. [propext]: wf_defStep_foldl, wf_defSums_eq, wf_fromI64_zero. [propext, Quot.sound]: wf_fromI64_canon, wf_skip_foldl. All others: the full three. Keyword counts: sorry 0, axiom 0, native_decide 0, unsafe 0, opaque 0, implemented_by 0, set_option 1 (21, autoImplicit false), decide 2 (242: Fp.zero.Canon, i.e. 0 < gP; 401: Fp.fromI64 0 = Fp.zero). No hypothesis is named like a conclusion. Names: the file introduces 37 declarations in ZK60.Exec. None of their full names is declared in formal/ZK60Formal/, and none of their short names occurs there under another namespace.

## Not covered
I evaluated no input above wfBound: 2^56 rows cannot be built, so the None branch was read but not run. I compiled no lemma for the foldTab steps of finding 1 (out of scope). I did not trace whether the i32 call sites are on the installed verifier path. The rayon behaviour was read in rayon-1.12.0; I did not check which version Cargo.lock pins.
