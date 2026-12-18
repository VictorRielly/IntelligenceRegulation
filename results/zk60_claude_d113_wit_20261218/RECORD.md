# D113 (3): a production-shaped witness for the combined seal, and the seal at every run of the class

Date: 2026-12-18 (UTC). Branch `claude/d113-wit`, base `claude/seal-batch` @ `2dce40f3b`. Rulings: D107, D112, D113
(`docs/zkmatrix-poc/ZK60_DECISIONS.md`).

**What was missing.** The seal `jDeployedSUV_productionReadyL15` (`sealSUV15`) holds for every run `R` meeting public
premises, but those premises were shown jointly satisfiable only at `admRunS`: content length 0, row 0, OUT-C scalars
(1, 1, 1, 0), one admissible input, one header. Zero knowledge over one input says nothing.

**What is proved now.** The premises follow from five class facts of any run; they hold at a run of the production shape
with more than one admissible input, and at configurations holding more than one header (the pin reads word lengths only;
the second header exhibited is synthetic, section 4).

## 1. Theorems

Paths: `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/`. All are new declarations; no existing statement or proof changed.

`ProdShapeS.lean` (the shape, the premises, the configurations, the run)

| theorem | in words |
|---|---|
| `ProdShape p n R` (structure) | `R` has policy `p`'s template around `n` content positions, `n` in the policy's range (1 to 55; hate 1 to 49), the request's verdict row, the production threshold, final norm and limbs, and the `shieldExportU1` calibrations. Nothing about the weights |
| `prodScalars`, `verdictRowS_max`, `verdictRowS_exported` | the generated constants used above are 0, 127, 1024, 2439, 10, 5, 55 and 127; the row is 127 at each policy's largest `n` |
| `PubSatS Lq R cfg` (structure) | every public premise of the seal at one run and one configuration, a field each |
| `pubSat_of_class` | for EVERY run with the installed calibrations, valid blocks, valid IN-C and OUT-C data and V = 131072, and every `2^20 ≤ Lq < 2^64`, all public premises hold at `jDeployedConfigS R` |
| `pubSat_of_shape` | the same from `ProdShape`, valid blocks, an int16 embedding and a margin vector in [-32767, 32767] |
| `pubSat_hdr`, `pubSat_allHdr` | the same at any header map into the production header family; at the map whose headers are all the words with a member's lengths. The family (`HdrFamS.InHdrFam`) is a condition on word lengths only |
| `pubSat_twoHdr`, `twoHdr_ne` | the same (with `JHdrPinS`) at `HdrFamS.fxTwoHdr`, whose two headers differ (parameter lines of 2,469 and 2,465 bytes). `true` is the exported moderate-sexual n = 55 header; `false` is a SYNTHETIC header: zero bytes with a moderate-hate n = 1 request's word lengths, not a serialized request. Both are paired with the same run |
| `prodRunS_shape`, `prodRunS_pubSat` | the concrete run of section 2 has the production shape and meets every public premise |
| `badG0RunS_outInvalid`, `badG0RunS_noShape` | failure control: with g0 = 128 the OUT-C class and the shape refuse it |

`ProdWitS.lean` (the admissible inputs)

| theorem | in words |
|---|---|
| `outCSpec_prod` | stage OUT-C at (c 0, g0 127, cn 1024, ceps 2439, tn 10, limbs 5) on the zero row accepts with verdict 0 (isqrt 49) |
| `prodTokS_admissible` | every content of ids in [1000, 131072) is admissible at the run, verdict 0 |
| `prodTok_two` | `prodTokA` and `prodTokB` are admissible and different |
| `prodTok_sameView` | the two have the same public output and the same published leak, for every chunk geometry |
| `ctlContent_refused` | failure control: the control id 999 in the content is refused |

`ProdSealS.lean` (applications of `sealSUV15`; the only file that imports or names the seal's module, in one import line
and one `open` line)

| theorem | in words |
|---|---|
| `seal_of_pubSat` | the sealed statement from `PubSatS`; the binders absent from the conclusion are filled in |
| `sealSUV15_atClass` | the seal at `jDeployedConfigS R` for every run meeting the class facts |
| `sealSUV15_atShape` | the same from `ProdShape` and the three weight classes: what the external certificate must supply |
| `sealSUV15_atHdr` | the seal at any header map into the production header family (word lengths only; that real requests have these lengths is the config export's claim) |
| `sealSUV15_atProd` | the seal at the concrete run |

Binders left in these theorems: the run and its class facts, the bound on `Lq`, and `dBase`, `rJ tJ rB tB`, `geom` (the
replaced draws, the tower rungs, the chunk geometry), which nothing constrains.

## 2. The witness `prodRunS`

| field | value | generated twin |
|---|---|---|
| template, content length | moderate-sexual, n = 55 (55 content positions) | `jClsN` |
| verdict row | 127 | `jClsVerdictRow` |
| c, g0, cn, ceps, tn, limbs | 0, 127, 1024, 2439, 10, 5 | `jClsC`, `jClsFinalNorm{G0,Cn,Ceps,Tn}`, `jClsLimbs` |
| calibrations | the 26 of `shieldExportU1` | |
| weights | SYNTHETIC: zero matrices and gains, exp = 1 everywhere, embedding 0, margin vector 0 | none |

The two admissible inputs hold the template's ids at the 73 template positions. At the 55 content positions `prodTokA`
holds id 1000 and `prodTokB` id 1001. They are two members of a family: any ids in [1000, 131072), position by position,
are admissible.

Admissibility at n = 55 needed no reduction: the embedding is zero, so the blocks see the zero plane whatever the content,
and the existing zero-plane lemma applies.

## 3. Deviation from the brief: the verdict row

The brief fixed `R.row = 127` in `ProdShape`. The Rust row is `P0 + n + S - 1` (`ClassifierProfile::verdict_row`), which is
127 only at a policy's largest `n`; a shorter request has an earlier row and public pads after it (n = 1, moderate-sexual:
row 73). With a fixed 127, `ProdShape` would have excluded every short production request. `ProdShape.row` therefore uses the
formula, and `verdictRowS_max` gives 127 at the largest `n`. The witness has row 127.

## 4. Not shown

- **The production weights.** That they meet the class facts is the external certificate's claim
  (`scripts/zk60_check_j_prod_cert.py`, `results/zk60_claude_d113_cert_20261217/`), not a Lean theorem.
- **An honest run in Lean.** Nothing here runs the prover on `prodRunS`. The seal module's own `nonVacuity` exhibits an accepted
  receipt at `admRunS` only; the end-to-end Rust evidence is `results/zk60_claude_d113_e2e_20261218/`.
- **An admissible input at the production weights.** The two inputs are admissible for the synthetic weights.
- **A second real request.** No second real request encoding is exhibited, and no run matching one: the two-header fixture's
  second header is a synthetic, length-only representative, and both headers are used with the same moderate-sexual n = 55 run.
- **The header and the run are not tied to each other.** The seal has no premise relating `cfg.hw` to `R`, so
  `pubSat_hdr` pairs any family header with any run of the class.

## 5. Corrections to existing files (text only)

| file | change |
|---|---|
| `scripts/zk60_gen_j_consts.py:522` | emitted docstring `22 + domain_len` is now `12 + domain_len` (`"hashline-v1/"`, then the domain) |
| `JPrivacy/JDeployedConstsJ.lean` | regenerated by the generator; that docstring is the only changed line, no value changed; `scripts/zk60_check_j_consts.py` PASS |
| `JPrivacy/JConstsLinkJ.lean` | module docstring and `lnk_longest_le`: "the longest of the exporter's listed candidates", not a census; the start-length sentence moved out of "Not linked" |
| `JPrivacy/ZkSDBClm.lean` | the header described a row 3 control; the theorem (`nonVacuity_discriminates`) is about row 4 |
| `JPrivacy/ZkSDBSel.lean` | the header and `jAccepts_blk`'s docstring claimed the run's claims equal the reader's up to values; the statement gives `BlkSelOk` only (the claims part is `jBlkGen_cl`'s second conclusion) |
| `JRunSoundClosure/{SBXo,SBLwP,SWVdE}.lean` | line 2: wall-clock times removed |
| `results/zk60_claude_d113_lean_20261218/RECORD.md` | section 8 appended (commit `3986f14b0`, gate `startlen-g1`, the hashes) |

Left alone, as outside the authorised edits: `lnk_longest_absorb`'s docstring still opens "The longest input is".

## 6. Gates and checks

| check | result |
|---|---|
| gate `d113-wit-g1` (first text of the three files, and every correction of section 5) | PASSED; full rebuild 617 s, peak 40.45 GiB; log SHA-256 `fa41748405d592d05405abd0926bc50d5e9bd316b570033e13e652538a24697d` |
| gate `d113-wit-g2` (the committed bytes: after g1 only docstrings of the three new files changed, the header wording of sections 1 and 4) | PASSED; build 30 s, peak 6.62 GiB; 2607 source modules, 79,949 exported names, 1790 non-vacuity witnesses, axioms OK over 2523 modules and 75,759 declarations, standard three only; log SHA-256 `a03790e1ba672fe2e3da98824e5a719b2e0d7ae2c64b9acd190ea50fe4b79c9e` |
| J10 audit, `2dce40f3b..8b201a4e3` | no FAIL (PASS_WITH_SPOTLIGHTS); the three new modules and the four `JPrivacy` ones STRONG. Five spotlights, all on existing code of files changed here in text only: `ZkSDBClm.coins_of` (unused hypothesis), `SBXo.hLaterJ_ASLZn` (no below-one bound in its module), and toy fixtures in `SBLwP`, `SBXo`, `SWVdE` |
| name scan | 54 distinct new names (58 declarations) against 2,604 other files: no clash; only the conventional `nonVacuitySpec` / `nonVacuity` repeat |
| `scripts/zk60_check_j_consts.py` | PASS, 69,918 B |

Both gates skip the corpus check `CoverW16MCheck` (its data is not on this machine), as every earlier gate here does. The
commits hold exactly the bytes of `d113-wit-g2` (hashes compared before and after committing).

## 7. Commits and SHA-256

| commit | content |
|---|---|
| `3d83ae64d` | the three new files |
| `f9b3c321e` | the corrections of section 5 |
| `8b201a4e3` | root imports |

| file | SHA-256 |
|---|---|
| `formal/ZK60Formal.lean` | `3882727a51f271c69ca8633d5ff2385d54469cd8311503e63ec53caf0cd83a12` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JConstsLinkJ.lean` | `e0652eee5224ed0d16ae077cc5a1d3be22e1cbd30af658c4b087772f106fc098` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/JDeployedConstsJ.lean` | `daa1387e30f471aef6d2e3befcba0b8dd4db4cd505cb3cc7246051e981077351` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ProdSealS.lean` | `9b2ec83a98d478c3bba4ef8972f07db47a442bb5a0bd9e22ac1a68ce243fbd89` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ProdShapeS.lean` | `f7788ef55dcca0c3839e4b739a1a8e0b7d74ab822a6b6c3d552bb282b3490223` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ProdWitS.lean` | `6c0f3b29153ea8d248ef0fd156c68a26595d44173ed799d4955a7eba0a0552c1` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkSDBClm.lean` | `e68db1c60f966a79e0559ef28d633718874771d148087d4148415df6eeb1345a` |
| `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkSDBSel.lean` | `ffdb8465cb268e7c3cb05918b85f892aefd9e4b8f07bd17f529bbebe66d00b40` |
| `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SBLwP.lean` | `8c824871dddfb989931e727c882fe729ae061114bda700638defd66bf684d490` |
| `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SBXo.lean` | `93454caa5679e0ddddad8d376c9fff984c337a9f71e33ea90567b2a845941d86` |
| `formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/SWVdE.lean` | `3e71393800ce2d40f6fa98ab9d855dfd174febfbd154de9ca84315223b897356` |
| `scripts/zk60_gen_j_consts.py` | `6c9706429c3cb3287a9d91b301f2b883ce22a0b7f9672119cf0dbd5bf7f3d525` |
