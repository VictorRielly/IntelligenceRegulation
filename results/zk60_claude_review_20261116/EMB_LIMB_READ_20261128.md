# Second reading: the embedding fold in integer limbs (2026-11-28)

The scratch file `ExecEmbFoldLimb.lean` (SHA-256 a2056e99...48cb, 449 lines, 24,902 bytes, checked). "rs" is
`ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify.rs`. One guarded compile: exit 0, 9 s, 3.82 GiB.

## Verdicts
1. Model against the Rust: **stands with a limit** (d is the constant 3072 and the switch a `Bool` argument).
2. Integer gap: **stands with a limit** (bounds proved for every prefix and the i128 step; "bounded, so i64 = Z" is
   prose, and the prefix bound is used by no other theorem).
3. Main and table theorems as stated: **stands**.
4. Content (evaluations): **stands** (11 inputs, Lean and Python agree word for word, no i64 wrap).
5. What the file does not do: **stands** (the header's "not done" paragraph is accurate).
6. Axioms and names: **stands**.

## Item 1: Rust line by line (Lean line numbers are those of the scratch file)
| rs | Rust | Lean | same? |
|---|---|---|---|
| 898 | `e = eq_table_msb(r)` | 403 `eqTableMsb r` | same |
| 905 | `a26_emb_on() && self.d < 1<<16 && e.len() >= self.d` | 404-405 `on = true ∧ d < 2^16 ∧ d ≤ e.length`, `d := 3072` | different: `self.d` is fixed at 3072 (rs 1067 checks `tables.d == sh.width`; shieldS0 is width 3072), so `d < 2^16` is constant true; the switch is a free `Bool` (the env read, OnceLock and the test-only override rs 480-489 are not modelled). Failure gives the other form, 408, as in rs 930 |
| 906 | `split`: `(x>>32) as u32`, `x as u32` | 48 `(x >>> 32).toNat`, 51 `x.toNat % 2^32` | same (hi first; `x>>>32 < 2^32` so no u32 cast needed) |
| 907, 910 | `e[..self.d]...collect()` | 80 `(e.take d).map` | same under the guard (Rust would panic if `e.len() < d`; Lean truncates) |
| 908-909 | `[h0, l0, h1, l1]` of `c.c0.0`, `c.c1.0` | 54 `embLimbsOf`: (hi c0, lo c0, hi c1, lo c1) of the raw words | same, no canonicalisation on either side |
| 911-912 | `(i128::from(hi) << 32) + i128::from(lo)` | 72 `hi * 2^32 + lo` in Z | same value by 189-198 |
| 913 | `Fp::from_u128(s.unsigned_abs())` | 73 `Fp.fromU128 s.natAbs` (= `reduce128`, ExecField 148) | same |
| 914 | `if s < 0 { Fp::ZERO.sub(m) } else { m }` | 74 | same (`Fp.sub`, ExecField 118-120, matches field.rs 51-54) |
| 916-917 | `(0..self.v).into_par_iter()` | 406 `List.ofFn` over `Fin P.V` | same order (rayon `collect` keeps order: a comment-level claim, header 19-20, 400-401) |
| 918-919 | `map(|v|`, `s = [0i64; 4]` | 67 `(0,0,0,0)` in Z | different type, see item 2 |
| 920-921 | `emb_row(v).iter().zip(limbs.iter())`, `i64::from(*w)` | 67 `row.zip limbs`, row = 386-387 `embRowZ` (3072 words `P.emb v j`, in Z) | same indexing: word j against eq entry j |
| 922-925 | `*a += w * b`, four accumulators in order | 58-59 `embLimbStep`, 67 `foldl` | same order; i64 vs Z (item 2) |
| 926 | `Fp2::new(reduce(s[0],s[1]), reduce(s[2],s[3]))` | 81 | same (`Fp2::new` is the plain constructor, field.rs 149); s0,s1 feed c0, s2,s3 feed c1 |
| 927-929 | `collect`, return | 406 | same |
| 930-933 | fallback: `zip(e.iter())` (all of e), `if *w == 0 { a } else { a.add(c.mul_base(Fp::from_i64(w))) }`, `collect` | 408 `List.ofFn`, 86-87 `embSkipFold` (zip with all of e, skip `p.1 = 0`) | same |

## Findings, most serious first
1. (item 2, limit) The equality of the Z model and the Rust's i64 accumulators is argued only in prose: header 12-13,
   63-65 and 69-70 say that because no partial sum leaves [-2^63, 2^63) "the two are the same". The file has no model
   of i64 wrapping addition, so this step is not a theorem. The bound it rests on, `embLimbSums_partial_bound`
   (153-185), is correct and is about every prefix `take k` of the pairs (each accumulator separately, which covers
   the states inside one pair, as 151-152 says in prose), but no other theorem uses it: `embLimbRow_eq` (285-287) uses
   the final-sum bound `embLimb_sum_i64` only, and `embFoldLimb_eq` does not mention the bound. A reader of
   `embFoldLimb_eq` alone gets "the Z model equals `embFoldL`"; faithfulness to the Rust needs 153 beside it.
2. (item 1, limit) `d` is the literal 3072 (404), so the model's `d < 2^16` is decided by `norm_num` (425), not taken
   from the Rust test at rs 905; widths other than 3072 are outside the model. The Rust binds `self.d` to the block
   width at rs 1067. The correspondence of `ClassifierTables` (rs 840-842: `v`, `d`, `emb: Vec<i16>`) with
   `InPublic shieldS0` is assumed, as it already was for `embFoldL`; this file adds no new assumption there.
3. (item 2) Ranges are exactly the Rust's: words in `i16` = [-2^15, 2^15-1] (CircuitBlock 227), which includes
   -32768, from `P.Valid.emb` (CircuitTokenRun 65), the Lean image of the type fact `emb: Vec<i16>` (rs 842, 891);
   limbs below 2^32 for ANY 64-bit word (100-110), no canonicity; fewer than 2^16 terms from `d < 2^16` (161-168).
   Products: 121-127 (|w l| <= 2^47). i128: 189-198 (|hi 2^32 + lo| < 2^127, `natAbs` < 2^128). Python: the bound is
   loose by one term only at the extreme (65,536 worst-case terms fit, 65,537 wrap).
4. (item 3) `embLimbRow_eq` (272-273): for every `d`, `e`, `row` with all words `i16`, `d < 2^16` and
   `row.length <= d`, the limb value equals `mleSumBase (row.map Fp.fromI64) e` as `Fp2` words (raw `UInt64`
   equality, not only readings). Hypotheses: word range from rs 842/891; `d < 2^16` from rs 905; length from rs 891
   (the row slice has exactly `d` words). None restates the conclusion; all are satisfiable (the evaluations below meet
   them). Not excluded: -32768, an empty row (d = 0), non-canonical eq words, fewer eq entries than `d` (both sides
   truncate the zip). `d >= 2^16` is excluded, which the Rust never sends to the limb form.
   `embFoldLimb_eq` (417-418): for both switch values and every `r`, from `P.Valid` alone, the list equals
   `embFoldL P r`. Both branches are shown equal to `embFoldL` (426-431) and the `if` is closed by `ite_self` (437);
   this is legitimate, not an agreement of two refusals.
5. (item 5) No file of the repository tree names `embFoldLimb`, `embLimbRow` or any new declaration. The private build
   holds an identical copy (same SHA-256) and its root `ZK60Formal.lean` imports it; the repository's root does not.
   The run-level theorem instantiates `embFold := embFoldL Rp.inp` and `hEmb := embFoldL_hEmb ...`
   (`RunStgShieldClTopEF.lean` 207, 210); to use the new definition one would instantiate
   `embFold := embFoldLimb on Rp.inp` and rewrite by `funext (embFoldLimb_eq on Rp.inp O.inPub)`. Not done.
6. (header) Every claim of header 1-33 holds. Minor: the file prints axioms for only 8 of its 25 theorems (442-449).

## Item 6
`#print axioms` for all 25 theorems, as printed: [propext, Classical.choice, Quot.sound] for 13 (`embLimbHi_bound`,
`embLimbLo_bound`, `embLimb_term_bound`, `embLimb_sum_bound`, `embLimb_sum_i64`, `embLimbSums_partial_bound`,
`embLimbReduce_arg_bound`, `embLimb_zip_take`, `embLimb_sum_split`, `embLimb_fold_comp`, `embLimbReduce_spec`,
`embLimbRow_eq`, `embFoldLimb_eq`); [propext, Quot.sound] for 8 (`embLimbHi_limbLo`, `embLimb_skip_zero`,
`embSkipFold_aux`, `embSkipFold_eq`, `embLimb_foldl_zeros`, `embLimb_foldl_pad`, `embLimb_pad`, `embRowL_split`);
[propext] for 3 (`embLimbStep_foldl`, `embLimb_fromI64_zero`, `embRowZ_i16`); none for `embLimb_fp2_ext`. Text counts: sorry 0, axiom 0 (only "axioms" in the 8 `#print` lines), native_decide 0, unsafe 0,
opaque 0, implemented_by 0, set_option 1 (line 38, `autoImplicit false`). Hypotheses named like a conclusion: 0
(binders h, h0, h1, hP, hadd, hd, hh, hl, hlen, hmul, hn, hrow, hw; `hadd`/`hmul` at 225-226 are discharged by `rfl`
at 308-309). Names: 35 declarations, all in `ZK60.ProtocolClassify`; no full name (and no short name) is declared in
any other file of `formal/ZK60Formal/` (706 files, 15,309 declarations; the checker reports 7 of 7 on a control file);
in the private build the only matches are its identical copy of this file.

## Item 4 (Lean at full length; Python transliteration of rs 905-933 and field.rs, real i64 wrapping; p = 2^64-2^32+1)
Every input: Lean `embLimbRow` = `mleSumBase` = `embSkipFold` = Python limb = Python skip = Python (sum w c mod p);
the four Lean sums equal the Python i64 sums; 0 wraps.
| test | d | row | eq words | result (c0, c1) |
|---|---|---|---|---|
| T1 | 8 | all zero | mixed, incl. p-1, 2^32 | (0, 0) |
| T2 | 1 | [-7] | (p-1, 2^32) | (7, 18446744039349813249) |
| T3 | 6 | 32767, -32768, 32767, -32768, 1, -1 | p-1, p-2, p-2^32, 2^32-1, 2^32, 2^32+1 / 0..3, 2^32-2, p-1 | (18446462598732906497, 4294901757) |
| T4 | 4 | 3, -5, 100, -32768 | (0,0), (1,0), (0,1), (2,1) | (18446744069414518780, 18446744069414551653) |
| T5 | 3 | -1, -32768, -2 (all four sums negative) | (2^32+5, 7), (3, p-1), (1, 2^33) | (18446744065119518714, 18446744052234747898) |
| T6 | 5 | 32767, -32768, 5, -1, 0 | non-canonical: 2^64-1, p, p+1 (outside what eq_table_msb gives) | (140728898322436, 32768) |
| T7 | 256 | mixed signs (formula), 300 eq entries (longer than d) | canonical formula | (3373609024449609813, 927983303678085684) |
| T8 | 3072 | all -32768 | all (p-1, p-1); sums -432345564126904320, 0, same, 0 | (100663296, 100663296) |
| T9 | 3072 | all 32767 | all (2^64-1, 2^64-1) | (432332369886713856, same) |
| T10 | 3072 | mixed signs (formula) | 4096 canonical entries | (15005163754041801528, 7884515012880593019) |
| TAB | 3072 | `P` with V = 3, formula rows | `eqTableMsb` of a 12-word point (4096 entries, canonical) | `embFoldLimb true` = `embFoldLimb false` = `embFoldL` in Lean; the three Lean rows equal the Python limb and skip forms on Lean's eq table |

## Not covered
`eq_table_msb` was not transliterated (the table test used Lean's `eqTableMsb` output as eq words); that rayon's
`collect` keeps order is taken from its documentation; the binding of `ClassifierTables` to `InPublic shieldS0`
beyond rs 1067 (width) was not re-read (the tree's existing assumption for `embFoldL`). One compile of four was used.
