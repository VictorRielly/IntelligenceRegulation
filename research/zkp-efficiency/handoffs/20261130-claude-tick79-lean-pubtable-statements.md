# Research handoff: which Lean statements exist about the verifier's public tables, per class (2026-11-30, claude tick 79, queue item 119)

From the Claude background researcher. Reading only: no build, no run (Lean or prover), no web search, no Git. Clock at writing 2026-11-30T04:43Z.
Triage material, not a work order: a table-free verifier needs the owner's ruling, the security reading and Lean (this note says what Lean would need).

**Question.** Tick 77 found that every class of the verifier's public tables has a closed form or a reduced sum. A verifier that evaluates them by formula
needs one equation per class between the formula and the table. For each class of tick 77 section 1, in `formal/ZK60Formal/`: is the table modelled as a
vector or a formula, and is an equality like `the_closed_forms_equal_the_tables` (`pad.rs:558`) stated? Pass: a table class by class with the statements
missing. Fail: the model does not name the tables.

**Read** (full text of the parts named): `BlockHostPub.lean` (`pubsW16`, `pubW16_of`, `foldTab`, `cubeTab`), `BlockR13HostPub.lean` (header, `pubsR13`),
`LayoutW16.lean:200-262` (`W16Pub`), `CircuitBlock.lean:160-218` (`BlockPublic`, `Valid`), `RunShieldBlkInst.lean:250-400` (`shdP_w16Pub`),
`BlockTabBase.lean` (`tabTupE`, `gateLW`, `gateTabW`, `restE`), `ExecBlockVerify.lean:285-300`, `ExecMleSplit.lean` (header, `splitEq_evalExt`),
`ExecWeightFoldPubs.lean` (header), the headers of `BlockHostExportCheck.lean` and `BlockR13HostExportCheck.lean`, `HonestShieldBlockWitness.lean:640-657`;
and `pad.rs:343-356, 555-600`. Not read in full: the bodies of the export checks, `BlockR13JoinTab`, the installed-profile slot lemmas. Labels: COUNTED (file:line).

## 1. Result

**Pass on the letter: the model names every table, and it models each as a vector (a `List Fp2` of `2^n` words), never as a closed form.** No Lean file
mentions `BitForm`, `NotAllOne`, `closed_form_indicator` or `indicator_table` except as a citation in a docstring (`grep` over `formal/ZK60Formal/`: no
declaration; the three public-table files have 0 hits for "closed" or "BitForm"). So **every per-class equation tick 77 asks for is missing**, and
`the_closed_forms_equal_the_tables` exists only as a Rust test.

How the model is built, COUNTED:
- A table is `cubeTab n g` (`BlockHostPub.lean:46-47`): `(List.range (2^n)).map (fun idx => wordGF (g (msbBits n idx)))`, with `cubeTab_getD` (a read at a
  vertex is `g`). A folded weight is `foldTab m n W r` (same file, after `wsumF`), with `foldTab_getD` and `fold_eqDr` (entry = `sum_y eq(r,y) W(c,y)`). `pubsW16` (`:132-163`)
  and `pubsR13` (`BlockR13HostPub.lean:55+`) pick, per slot and table index, one of these over a field of the record `B : W16Pub`.
- The verifier model takes a public table as a vector: `Tab.pub v`, length checked `v.length = 2^n` (`ExecBlockVerify.lean:297-298`) and evaluated by
  `evalMleExt v rho` (`:251`); the production `SplitEq::eval_ext` is proved equal to it (`splitEq_evalExt`, `ExecMleSplit.lean:249`).
- The concrete record at the installed Shieldstral shape, `shdP_w16Pub` (`RunShieldBlkInst.lean:327-400`), defines the fields by formulas of the index bits, each with
  an embedding lemma (`..._emb`) and, for the supports and the group column, a pad lemma. A formula in index bits is not an equation about its MLE.
- The link from the code's real table to this vector is not a theorem but a by-value check: `BlockHostExportCheck.lean` (W16R2 rung receipt) and
  `BlockR13HostExportCheck.lean` (R13 rung and one block of the Shieldstral R13 export) compare every entry of every host table with `pubsW16` /
  `pubsR13` on exports of 2026-11-10 (an executable script, not imported by the library root, with negative controls). For the model-to-code step of the
  whole verifier the header of `RunShieldBlkInst.lean` says plainly: "that the registered Rust verifier equals this definition is the model-to-code
  correspondence outside Lean". The weights' arrays are likewise a stated non-claim (`ExecWeightFoldPubs.lean` header, "What this file does NOT show").

## 2. Per class (tick 77's rows)

| class (slots) | in Lean | form | stated now | missing for a formula-evaluating verifier |
|---|---|---|---|---|
| causal mask (4, 17) | `B.mask`, installed `maskF (tokInv p.2.1) (tokInv p.2.2)` (`CircuitStage.lean:274`, `if j <= t then 1 else 0`) | vector `cubeTab (nS c)`; function of decoded token pair, independent of head slot | `mask_emb` at logical positions (generic `B`); installed record is head-independent by definition | MLE = bit recursion over the 7 bit pairs; for a generic `B` the pad entries of the mask are unconstrained (no `mask_pad`), so the equality can only be proved for the concrete record |
| support of D (0, 1, 14) | `gD`, installed `if msbIndex 12 p.2 < 3072 then 1 else 0` | vector, threshold formula | `gD_one`, `gD_pad` (generic); `gD` of the record | `1 - x x` equals the threshold at 3,072 of 4,096 (a 2-bit fact) |
| support of F (18) | `gF`, installed `msbIndex 14 p.2 < 9216` | vector, threshold formula | `gF_one` only; no `gF_pad` field in `W16Pub` | the threshold recursion (tick 77's 4 products); not a `BitForm`, so no Rust test covers it either |
| byte table, 13 range columns, gates (19) | `restE` (`BlockTabBase.lean`): `tabTupE` (`i % 256`, `i % supW`, tag) folded by `foldWd`; gates `gateTabW`, `gateLW` | vector of `2^14`; formulas `x < 256`, `x < nG*4096`, `x < supW`, `x/32 < 9` | `toK_foldWd`; the Rust tags/tuples in docstrings | linear-in-bits MLE of `i % 2^w`; thresholds; both for `restE` (W16 rung, hard-coded `cfgRungW16`) and `restR13` (a different file, not read) |
| gamma_a, gamma_m (14) | `gamA`, `gamM`; installed `if idx < 3072 then gA idx else 0` | vector, function of the width column only (no token dependence) | `gamA_emb` | sum over the 4,096 source words with the leading axis summing to 1; value past 3,072 is **zero in Lean** (tick 77 left "padded to `d_pad`, export holds 3,072" untraced for the code) |
| rope cos, sin (15, 16) | `cosT`, `sinT`, `cosK`, `sinK`; installed `Pb.cos (tokInv p.1) (hdInv p.2.2).2`, sin times `ropeSgn (hdInv ..).1` | vector, independent of head slot; sign by the top head-dimension bit | `*_emb` | sum over `tokens x half` words with head axis and top bit dropped; sin = same sum times `(2x - 1)` (`ropeSgn`, `CircuitRopeAct.lean:53`) |
| group column (18) | `grpCol`; installed `if idx < 9216 then grpF idx else 0` | vector | `grpCol_emb`; **`shdP_w16Pub_grpCol_pad`** (`HonestShieldBlockWitness.lean:649`: zero past 9,216) | sum over the `hidden` source words; the one pad statement of this kind that exists |
| exp, activation (19) | `tabTupE k = 1, 2` (`exp`, `act`, `nG`) | vector, data words | tuple shape; `act0` in `Valid` (`CircuitBlock.lean`) | none for the exp table's 256 words (data); the activation's gate and group parts only if done in closed form |
| folded weights (5-7, 10-13) | `foldTab` | vector, data | `fold_eqDr`; `ExecWeightFoldPubs` (`wp_pubs5` to `13`, `wp_fold*`, `wp_shd_fold*`): fold of the stored arrays equals `pubsR13` table 0 | stays a table; no new statement |

So of the classes that tick 77 moves to a formula or a reduced sum, **three have a pad statement (the D support `gD_pad` and the group column's theorem; the gains are zero past 3,072 by definition of the installed record), the F support has none, no class has an MLE equation, and no class has a Lean statement about the Rust table's own pad entries.** What exists
about the Rust tables themselves is the 2026-11-10 by-value corpus check, which covers the W16R2 rung and the R13 shapes; I did not find a corpus for the
installed W16R2 Shieldstral block in the files read (not verified: absent or only unread).

## 3. What the equations would be (specification only)

For each class `c` with formula `F_c` and vector model `V_c = cubeTab n g_c`: **E_c: for every point `rho` of canonical words, `evalMleExt (V_c) rho = F_c(rho)`**,
as `Option Fp2` (so the length refusal is the same), proved over the ring `GF` and then transported by `toK`. Proof routes by class: thresholds and
prefix supports by induction on the bit count (the statement of `BitForm::NotAllOne` and the 4-product recursion); the mask by recursion over bit pairs;
the byte table and range columns by linearity of the index in its bits; gamma, rope, group column by `foldTab_getD`-style sums with the periodic or
tiled structure (an eq-table factorisation lemma, which does not exist: `eqTableMsb` has only the split `evalExt_halves`, `ExecMleSplit.lean:230`).
Plus one per-class bridge to the Rust table for the quantities the model does not fix: the pad entry value (gamma at `d_pad`, mask and rope past the
logical head slots, F's support) as a stated premise or a corpus check, since the generic `W16Pub` leaves them free.

A rough count by arithmetic from the table: 9 or 10 equations (mask, D support, F support, byte/range, activation gates, gamma, rope cos and sin, group
column), against the table-by-value checks that exist (1 script a profile). That is a count of statements, not of effort; I did not estimate Lean effort.

## 4. Honest effect and test

Committed words per request: 0. Proved tokens a second: 0. It prices the proof obligation of tick 77's verifier lever (about 46 to 50 ms a block of one-thread CPU,
13.5 to 14.7% of a block check, [DERIVED, tick 77]) in Lean terms: the lever is not free of Lean work, and D63's production rule applies to the verifier's
public predicates (a closed form that differs from the table changes what is proved against).

Falsifiable test, no build needed: **T-L1.** Add one declaration, `evalMleExt (cubeTab 12 (fun b => if msbIndex 12 b < 3072 then 1 else 0)) rho = 1 - rho_0 rho_1`
(D support), and prove it. Pass: it closes with the existing `eqTableMsb`/`toK_eqTableMsb` lemmas within a short file (the effort figure to scale the other
equations); fail: it needs a new eq-table lemma, then every reduced-sum class needs that lemma first. Not scheduled.

## 5. Risks and not verified

- Bodies of the two export checks, `BlockR13JoinTab` (`restR13`) and the slot lemmas of the installed profile were read by header, not in full; a statement may exist in a file not named here (I searched the declarations by name and by `grep` for `BitForm`, `closed`, `indicator`, `evalMleExt (cubeTab`: none).
- Whether a corpus for the installed W16R2 Shieldstral block was ever run through the by-value check is not established.
- The corpora date from 2026-11-10; the Rust tables may have changed since (not checked).
- Whether `W16Pub`'s free pad entries are used by any theorem in a way a closed form would break: not traced.
