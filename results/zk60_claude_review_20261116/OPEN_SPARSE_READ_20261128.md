# Independent read: ExecOpeningSparse.lean (the [A26] sparse column combination), 2026-11-28

File read: scratchpad `lean_open/ExecOpeningSparse.lean`, SHA-256 dd9b8a69...57f27cc (matches the brief); 305 lines as the
Read tool numbers them (wc -l gives 304: no newline after the last `#print`). Read against `pcs.rs` 1167-1336, `field.rs`
1-200, `transcript.rs` 150-152, `ExecOpening.lean` 86, 127, 440-603, 941-952, `ExecField.lean` 99-145, 501-543. One
Lean compile used (claude-open-read-1, exit 0, 3 s, peak 3.61 GiB). Findings only; nothing repaired.

## Verdicts
1. Model against the Rust: **stands with a limit** (the `i as u32` cast and the environment parse are not modelled; the
   full loop's `rows` bound matches `dotB`'s zip only through call-site lengths, which hold).
2. Main theorem as stated: **stands** (no hypothesis; word equality; covers the half-rule refusal and the empty weight).
3. The twins: **stands** (each differs only in the A26 lines; plain equality, refusals and their positions included).
4. Content: **stands** (12 combination inputs and 8+8+8 firstBad cases agree word for word with a Python transliteration).
5. What the file does not do: **stands with a limit** (no theorem in the tree uses the twins yet; listed below).
6. Axiom and name check: **stands** (sets within propext, Classical.choice, Quot.sound; no name clash).

## Item 1: Rust line against Lean line
| Rust (pcs.rs) | Lean (ExecOpeningSparse.lean) | Same? |
|---|---|---|
| 1183-1184 switch off: `vec![None; rhos.len()]` | 154 `List.replicate rhos.length none` | same |
| 1186 `rhos.par_iter().map(..).collect()` | 154 `rhos.map a26Support` | same: rayon's indexed collect keeps order; each entry reads only its own weight |
| 1188 `enumerate().filter(!x.is_zero())` | 46 `(List.range rho.length).filter (!(rho.getD i Fp2.zero).isZero)` | same: increasing positions; `getD` default never used (i < length) |
| 1188 `is_zero` | ExecField 535 `c0.v == 0 && c1.v == 0` | same: both test the WORDS (field.rs 97-99, 197: `self.0 == 0`); a non-canonical zero such as (p, 0) is kept in both |
| 1188 `.map(\|(i,_)\| i as u32)` | 46 positions in ℕ | different: cast not modelled; identity for rows < 2^32 (file says so, 14-15) |
| 1189 `(2 * nz.len() <= rho.len()).then_some(nz)` | 47 `if 2 * nz.length ≤ rho.length then some nz else none` | same: non-strict, on the weight's length |
| 1198 `acc = Fp2::ZERO` | 59 fold from `Fp2.zero` | same |
| 1200-1203 `for &i in ix { acc = acc.add(rho[i].mul_base(col[i])) }` | 59 `ix.foldl (acc.add ((rho.getD i ..).mulBase (col.getD i ..)))` | same operands and order; out of range Rust panics, Lean reads zero (unreachable at the call site: 1314 and 957/970) |
| 1205-1208 `for i in 0..rows { acc.add(rho[i].mul_base(col[i])) }` | 60 `dotB rho col` (ExecOpening 86, zip fold) | same at the call site: `col.len() == rows` (1314), `rho.len() == rows` (957 `vec![ZERO; rows]`, 970 + transcript.rs 151); zip and `0..rows` then visit the same pairs. Off the call site they differ (Rust panics, zip truncates) |
| 1175-1178 env `HL_A26_PCS_SPARSE`, `v != "0"`, unset or non-UTF-8 = on, OnceLock | 153, 233 `sparse : Bool` argument | different in form: the parse is not modelled; harmless because every theorem holds for both values |
| 1305 `let supports = a26_supports(&rhos)` once, before the column loop | 256 `let supports := a26Supports sparse r.1` once, passed to every column (257) | same: computed from `rhos` incl. the proximity weight (r.1 includes it, ExecOpening 476); placement after the encodings (1292) does not matter, both pure |
| 1306-1310 columns `par_iter().zip(idx.par_iter())`, collected, first `Err` in column order (1332-1334) | 208-217 `colsCheckA26`, sequential, first failure | same verdict and same refusal: the collect keeps column order; no later column can panic (1314 precedes every index) |
| 1321-1327 `for (g, rho) ... a26_combine(rho, col, rows, supports[g].as_deref())`, first bad g | 178-181 `firstBadA26`, `sup.getD g none` at absolute g from 0 (214) | same |

## Item 2: the main theorem in plain words
`a26Combine_support` (139): for every weight list `rho` and every column `col`, of any lengths, the combination over the
support computed from `rho` (or the full form if the half rule refuses it) is the same Fp2 word as `dotB rho col`. No
hypothesis. Equality of words (stronger than the Rust comment's "same field element", pcs.rs 1172-1174). The refused case
is `rfl` (149); the empty weight gives `some []` and both sides are `Fp2.zero` (checked in item 4). The proof's only real
side condition, a canonical accumulator for `a + 0 = a` (72, 106), is discharged from `Fp2.canon_zero` and `canon_add`; it
is needed because `Fp.add` of a non-canonical word and zero is not that word. `a26Combine_supports_getD` (156): the same at
every position of `a26Supports`, switch on or off, out-of-range positions included (both sides `dotB [] col`).

## Item 3: the twins (script diff plus reading)
- `firstBadA26` 178-181 vs `firstBad` 550-552: only the signature (`sup` argument) and `dotB rho col` -> `a26Combine rho
  col (sup.getD g none)`, recursion name. `firstBadA26_eq` (199): plain equality with the supports of the same weights,
  any switch, any `es` length; same first g.
- `colsCheckA26` 208-217 vs `colsCheck` 558-567: signature (`sup`), 214 (`firstBadA26 col sup`), 216 (recursion); 210-213
  identical (index, length, Merkle order). `colsCheckA26_eq` (220): plain equality, no hypothesis besides the supports
  being `a26Supports sparse rhos`; same refusal and same j, g.
- `pcsVerifyA26` 233-260 vs `pcsVerify` 578-603: signature (`sparse`), 255-257 (the `let supports` and `colsCheckA26`);
  235-254 and 258-260 identical. `pcsVerifyA26_eq` (263): plain equality of `Except PcsErr Tr`, transcript included.
- `w16r2/w16r3OpenCheckA26` 275-282 vs ExecOpening 947-952: only `sparse` and the call; `_eq` (284, 289) plain function
  equality. None maps refusal text or holds because both refuse: equalities for all inputs.

## Findings, most serious first
1. (Limit, not an error) No theorem in the tree uses the twins: 56 theorems in 30 files name `pcsVerify`, `colsCheck` or
   `firstBad`, e.g. ExecOpening.lean 754 `pcsVerify_ok_iff`, HonestOpenPcs.lean 633 `pcsVerify_of_prove`,
   LinkW16GlueW16T.lean 56 `block_knowledge_open_w16r2`, LinkW16Trace.lean 545 `blockVerify_ok`, HonestShieldStages.lean
   648 `incVAt_pcsVerify_a`. They transfer by one rewrite with `w16r2OpenCheckA26_eq` / `pcsVerifyA26_eq`, not yet done;
   the file is also not in the tree's root imports (it is outside the private build).
2. (Limit) The `none` branch is modelled by `dotB` (60), a zip, whereas the Rust loops `0..rows` (1206). They agree only
   because `col.len() == rows` (1314; Lean 212) and `rho.len() == rows` (957, 970). That the Lean model's own `r.1` weights
   have length `rows` (ExecOpening `groupComb`/`rhoAdd` 463-469, a `zipWith` that truncates) is not determined by me; it
   does not affect any theorem of this file (no length hypothesis), only the reading of `dotB` as the Rust full loop, which
   predates this file.
3. (Limit) `i as u32` (1188; stated in the file, 14-15) and the env parse (1177; both switch values proved equal) unmodelled.
4. (Observation) Out-of-range reads: Lean's sparse fold reads a missing column entry as `Fp.zero` (53-57) where Rust panics.
   Item 4's `short_col` input confirms the Lean value equals `dotB`; at the call site the case cannot arise.
5. (Observation) With a wrong support list `[some [], some [], some []]` `firstBadA26` reports g = 0 on correct openings;
   every agreement theorem fixes `sup := a26Supports sparse rhos`, which `pcsVerifyA26` builds (256). Header line refs
   (3, 12, 18) checked correct.

## Item 4: inputs and values (Lean #eval against Python from field.rs/pcs.rs; P = 2^64 - 2^32 + 1)
Format: rho / col -> support; sparse word = dotB word (both Lean, both equal to the Python Rust value).
- all-zero [0,0,0,0]/[5,6,7,8] -> some [], (0,0); one nonzero [0,(3,4),0,0]/[5,6,7,8] -> some [1], (18,24)
- dense [(1,2),(3,0),(0,5),0]/[P-1,2,3,9] -> none (full loop), (5,13); empty []/[1] -> some [], (0,0)
- exactly half [(P-1,1),0,(2^63,7),0]/[2^63,11,P-2,4] -> some [0,2], (9223372028264841218, 9223372036854775794)
- non-canonical [(P,0),0,0,(P+5,1)]/[3,4,5,6] -> some [0,3] ((P,0) kept), (30,6); [(P,P)]/[9] -> none, (0,0)
- column shorter [(1,0),0,0,(2,3)]/[10,20] -> some [0,3], (10,0) (Rust sparse would panic); longer [0,(1,1),0]/[1,2,3,4]
  -> some [1], (2,2); large [(P-1,P-1),0,0,0,0]/[P-1,1,2,3,4] -> some [0], (1,1); non-canonical column [(2,0),0]/[P+3,0]
  -> some [0], (6,0); cancelling [(P-1,0),(1,0),0,0,0,0]/[1,1,0,0,0,0] -> some [0,1], (0,0)
firstBad twins, weights [[0,(3,4),0,0],[(1,0),0,0,0],[(1,2),(3,0),(0,5),(1,1)]] (supports some [1], some [0], none),
column [5,6,7,8], eight `es` lists (all good, bad at 0, 1, 2, at 1 and 2, short, empty, long): `firstBad`,
`firstBadA26` with switch on and with switch off give none, 0, 1, 2, 1, none, none, none, identical in every case.

## Item 6: axioms and words
Printed sets: `a26_isZero_eq` [propext]; `a26_reduce128_zero`, `a26_fp_mul_zero`, `a26_fp_zero_mul`, `a26_fp_add_zero`,
`a26_add_zero`, `a26_mulBase_zero`, `a26_zero_mulBase`, `a26_foldl_filter`, `a26_foldl_zip_range`, `a26Combine_support`,
`a26Combine_supports_getD` [propext, Quot.sound]; `firstBadA26_eq_aux`, `firstBadA26_eq`, `colsCheckA26_eq`,
`pcsVerifyA26_eq`, `w16r2OpenCheckA26_eq`, `w16r3OpenCheckA26_eq` [propext, Classical.choice, Quot.sound].
Counts: sorry 0, axiom 0, native_decide 0, unsafe 0, opaque 0, implemented_by 0, set_option 1 (32, `autoImplicit
false`); `decide` 2 (62, 74, closed UInt64 terms); conclusion-named hypotheses 0. Names: 26 declarations in `ZK60.Exec`;
no full name, nor last component, is declared in another file of formal/ZK60Formal/.

## Not covered
- `colsCheckA26` / `pcsVerifyA26` not evaluated (need hash and transcript instances); proved equal for all inputs.
- Whether the model's `r.1` weights always have length `rows` (finding 2): settled by a lemma on `groupComb`/`rhoAdd`
  under the claim weights' lengths, or by reading `claimWeights`.
- Other default-on fast paths outside pcs.rs 1160-1336: not searched. In the lines read, the only other skip is zk_rhos'
  `if !rw[i].is_zero()` (961), which ExecOpening already models (463-464); the [A8] device fold (981) is prover-side.
