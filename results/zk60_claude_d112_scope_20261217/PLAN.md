# D112 scoping plan: production satisfiability (check 1) and Lean-vs-Rust configuration (check 2)

> **Note added 2026-12-18, on publication.** This is a read-only scoping report from 2026-12-17, kept as written except that machine paths are
> shortened. It describes the tree BEFORE the D113 work: what it lists as missing was done afterwards or is a limit recorded in D114
> (`docs/zkmatrix-poc/ZK60_DECISIONS.md`). Line numbers refer to that earlier tree. Lean modules named here were renamed on 2026-12-18
> (`SolB1D*` is now `ZkDec*`, `SolPos*` is `OpnPos*`, `SolSealB1J` is `CmbSealB1J`); the full map is in
> `results/zk60_claude_neutral_rename_20261218/RECORD.md`.

Read-only scope of the batch worktree (trial merge), 2026-12-17. Nothing was built or run. Paths
below are relative to that worktree. "SolB1DSeal" = `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/SolB1DSeal.lean`.

## 0. Bottom line (read this first)

1. **Every premise except five ignores R.** In `pubSatAdm` (`JRunSoundClosure/FinSl10.lean:104-124`), every
   configuration fact is proved for every R (`jDeployedConfigS_*`, `SWSdP.hpS_deployed`, `SBIc.ioSatS`,
   `RedFx.kSatS`). Only these depend on R: `ShieldU1Run R`, `R.Valid`, the block class facts (`hWeights`), `R.inp.Valid`,
   `R.out.Valid` and `R.inp.V = 131072`. So check (1) comes down, in Lean, to five class facts about the production R.
2. **The premises never compare R with the pinned header or digests.** `JConfigPinsS` (`JHonest/SampleSJ.lean:225-236`)
   mentions R only in `hV` and `hEmbFold`. The configuration carries the production weights digest, embedding digest,
   26 block digests and header (n = 55, verdict row 127, final norm 127/1024/10/2439) as constants
   (`JPrivacy/DeployedV2Inst.lean:156-184`). The witness `admRunS` has n = 0, row 0, zero weights and OUT-C
   (g0, cn, ceps, tn) = (1, 1, 1, 0), and it still meets every premise. Showing satisfiability at the production weights
   therefore adds little. What matters is a link from R to the digests the verifier actually sees.
3. **The privacy conclusion is vacuous at the witness.** With n = 0 every one of the 128 positions is a template position
   (`isTOf`, `StageCheckValid.lean`), so `admRunS` has exactly one admissible input (`admTokS`). Zero knowledge and semantic
   hiding over one input say nothing. A non-vacuity witness needs n > 0 and at least two admissible inputs.
4. **The seal covers only one request header (confirmed).** `JHdrPinS` (`JRunSoundClosure/FarDepSJ.lean:187-188`) pins the
   header to the one exported header: moderate-sexual policy, n = 55, chunk 0 of 1, total length 55. Production requests
   have three policies, n from 1 to 55 (1 to 49 for hate), and several chunks per long post, and each of these has
   different header bytes.
5. **The pinned profile is a Rust development profile.** The pinned profile is `...-w16b6j-dev-only/2`, reached through
   the switch `--dev-w16b6j-v2-public-content-only`. Its scope string says "Not production or a privacy acceptance"
   (`hashline/src/private_block/token_io/classify_w16r2.rs:40-41`, `run.rs:193`). Victor must name the production profile.

## A. Binder table for `sealSUV15` (SolB1DSeal:112-136; order as in `@sealSUV15`)

Legend. adm = the value in `FinSl10.pubSatAdm` / `SolB1DSeal.nonVacuitySpec`. prod = the intended production value.
Checked = what already compares the value with the Rust.

| Binder | Lean type | What it fixes | adm | prod and its source | Checked against the Rust | Missing |
|---|---|---|---|---|---|---|
| `Hdr PB Θ` (implicit) | `Type` | statement header, run-data payload, phase label | `Unit, Dig, Unit` | `Unit` covers one header; covering all requests needs Hdr = (policy, n, chunk) | no | choose Hdr for the family (C.2) |
| `Lq`, `hL20`, `hL64`, `h64` | `ℕ`; `2^20 ≤ Lq`; `Lq < 2^64`; `64 ≤ Lq` | length bound of every oracle query (`QB L`, `ExecMerkle.lean:185`) | `2^20` | at least the longest single BLAKE3 input of a J v2 run; not exported. The IN-C wire limit is 1,415,208 B, above `2^20` (`jDecoderJointInWireLimitBytes`) | no | export the longest query (2-B); pick Lq at or above it |
| `R` | `ClassifyRunPublicP shieldS0` | the whole public model and statement: `inp` (V, bos, emb, template), 26 `(cal, pub)` blocks, `out` (wΔ, c, g0, cn, ceps, tn, limbs), `row` | `admRunS` (`JHonest/AdmTokSJ.lean:52-56`): n = 0, zero weights, exp ≡ 1, emb ≡ 0, wΔ ≡ 0, out (0, 1, 1, 1, 0, 5), row 0 | `⟨shieldIn shieldS0 q n emb, blks, ⟨wΔ,0,127,1024,2439,10,5⟩, 127⟩`; the data comes from the a29 export (profile.json SHA-256 `9464388…`), the token_io tables, and the scalars in `j_v2_config.json` p0 | calibrations only (`verify_export_u1.py`) | everything else, and the link from R to the digests |
| `cfg` | `JDeployedConfigS Hdr PB Θ R` (`DeployedV2.lean:125-164`) | `P₀` (digests, rows, tags, keys, `checkOpening`), `R₀`, domain, run key, header words `hw`, local readiness, `hkeys` | `jDeployedConfigS admRunS` (`DeployedV2Inst.lean:199-211`) | `jDeployedConfigS R_prod` | 40/40 keys by `decide` (`jV2Keys_match_export`); byte-for-byte `zk60_check_j_consts.py` | digests and header are not tied to R; `checkOpening := fun _ _ _ _ => .ok ()` (`:176`) is a free field |
| `hp` | `JHdrPinS cfg.hw` | header shape (88 B), parameter line (2,469 B), chunk (56 B) = the exported bytes | `SWSdP.hpS_deployed` (any R) | true only for policy moderate-sexual, n = 55, one chunk | exporter + checker | coverage (D2) |
| `K`, 4 instances, `U`, `hU`, `hbij`, `hK` | field K with `U² = 7`, `Fintype.card K = p²` | the extension field | `RedFx.kSatS` (`shdP_K`) | the same | Rust `Fp2 = F_p[u]/(u²−7)` (`zkp-core/src/field.rs:136`); p is shared with `jDecoderCanonModulusP` | none |
| `sJ0 b0 o0 s0 nI` | `ClsStmt Hdr`, `BlockSrc`, `JOut`, `ClsStmt Hdr`, `ℕ` | fixed inputs used only inside the reduction proofs; absent from the conclusion | `o0 = (([],none),c)`, `nI = 0` | any value | not applicable | none |
| `hR` | `ShieldU1Run R` (`RunShapeShieldU1.lean:187`) | the 26 block calibrations equal `shieldExportU1.map shieldCal` | `admRunS_shieldU1` | holds by construction of `R_prod` | `verify_export_u1.py` (profile SHA plus 26 manifest SHAs); the Rust refuses B6b shapes that change the integer relation (`classify_w16r2.rs:158-170`) | re-run the script on the export now on the Mac |
| `geom` | `JChunkGeom` (`Leakage.lean:73`) | constants inside the declared leak `jPublishedLeak` | any | `JChunkGeom.derive total idx 55 8 72 1 11` | not tied | loose but harmless: the constants carry no information about the input |
| `hdom` | `cfg.domain = jRunDomainBytes` | run profile domain (74 B) | `rfl` | the same, unless a production profile is registered | exporter + checker | Rust calls it a development profile (D1) |
| `hWeights` | `∀ b ∈ R.blks, b.pub.Valid` (`CircuitBlock.lean:200-229`) | 22 class clauses per block | trivial (zero data) | 26 blocks; see B | Rust doors only (D13-D17) | an independent recomputation (C.1) |
| `hIn` | `R.inp.Valid` (`CircuitTokenRun.lean:60-66`) | `2 ≤ V ≤ 2^17`, bos < V, emb int16, template ids < V, ns < V | `shield_in_valid` | `shield_in_valid q n emb` for any int16 emb (`StageCheckValid.lean:108`) | template ids checked by `decide` | the embedding as int16; nothing else |
| `hOut` | `R.out.Valid` (`CircuitOut.lean:748-760`) | 11 clauses | as `R` | `(wΔ, 0, 127, 1024, 2439, 10, 5)`; g0 = 127 is at the class edge | Rust refuses −32768 (`token_io/classify.rs:1083-1085`); measured range −32767..31800 (`:173`) | final norm, c and limbs are not generated into Lean |
| `dBase` | `ShieldSample.Draws` (`JHonest/ShieldSample.lean:62-70`) | draws the coins do not overwrite | any | the Rust's per-proof draws in the fields that survive | no | list the surviving fields (`FullSaltedCoinsCountBridge.lean:477-481`, `DeployedV2.lean:68-91`) |
| `rJ tJ rB tB` | `RungAt`/`ChainAt` (`Level1View.lean:140-156`) | tower layouts that depend on the challenges; their types fix the rung shapes (`JGeom.lean:120-140`, `B6bTowerGeom.lean:158-181`) | any | whatever the Fiat-Shamir challenges give | shapes match the parameter line, checked by reading (D10, D11) | rows and fold rounds are not exported |
| `hPV hVV hEF hPv` | `P₀.statement.inp.Valid`, `.V = 131072`, `embeddingFold = embFoldL`, `.out.Valid` | copies of `hIn`, `hPins.hV`, `rfl` and `hOut` through `hStmt₀` | as listed | the same | V = `jRInpV`; `embRowL` 4096/12 = d_pad / r_emb_bits | none |
| `hnI h0 hio` | `nI ≤ 32`; `o0.1.1 = []`; `32 ≤ ioIn ∧ 32 ≤ ioOut` | proof-internal; row bound | 0; []; 130/128 | the same; rows 130/128 exported | exporter | none |
| `hRValid` | `R.Valid` | follows from hR, hIn, hOut, hWeights (`shieldU1Run_valid`) | `admRunS_valid` | the same | none needed | none |
| `hPins` | `SampleSJ.JConfigPinsS R cfg` | 11 fields: entry flags, key, layouts, loads, `hV`, rows 128/130/128/130, `hEmbFold` | `CompleteSVJ.jConfigPinsS_adm` (generic apart from `hV`) | the same proof | exporter (rows, flags, layouts) | none |

Parameters fixed by definitions rather than binders:
- `jDeployedShieldProtocolSUV` (`DeployedV2V.lean:173`): leaf rule `lrV2` (salted column); salted input plane (`shdP_cin`,
  6 rows); `Salt := EpxSalt 6`; coins `JFullSaltedCoins` (5 endpoint PCS tables, 27 towers, fillers: 524,180 J mask
  words and 392,994 A + 720,808 H words per block, `Level1View.lean:128-160`); the radius-768 opening and the
  verdict ≤ 1 check (D109 note).
- The tower geometry `JGeom.lean:30-140` (blocks 26, planes 27, sites 54, widthLog 19, sourcePads 275, codeLog 20,
  foldRounds 5, destinations) and `B6bTowerGeom.lean:158-181` (/2 block tower), plus the IN-C/OUT-C geometry
  `RunShieldInstP.lean:127-192`.
- The query counts `QCntS.lean:360-384`: IN-C decoder 14,080, IN-C part 2 + 602, per block 2 + 3,328 + 47,742,
  OUT-C 2 + 11,008.
- `jPublishedLeak R geom` (`Leakage.lean:185-198`) = (T, d, block count, served) plus the `geom` constants.
- Targets (`Statements.lean:286-289`, `FinD111.lean:62`): εc = 2^-40; εs = `εJ_d111 q` = q·2^-100 + 2^-95;
  εb = `εsTarget` = q·2^-100 + 2^-100; εzk = q·2^-128 + R·2^-120.
- The model: `classifyModelP R` has `Weights := Unit` (`RunShape.lean:284-293`), so the weights sit in R as public data.

## B. What "production weights" means here

- **Model.** `R` is the Shieldstral-1.0-3B T128 classifier: 26 layers, d = 3072, f = 9216, 32 query heads and 8 KV
  heads of dimension 128, V = 131,072 (tekken tokenizer). The data comes from the uniform-calibration export
  `shieldstral-s2-uniform-cal-a29-low-h24-t128-dev1` (profile.json SHA-256 `9464388091d8…`, also `jExportProfileSha256Bytes`).
  The block profile is `…-lh24-w16b6b/3` (W16B6B rev 3, the same integer relation as W16R2). The embedding and margin
  vector are re-derived from the pinned checkpoint tensor (`embed_tokens.weight`, SHA-256 `67a138c1…`, given in the
  parameter line). The policy is moderate-sexual, the threshold c = 0, the verdict row 127.
- **Public under P1.** `ZK60_PRIVACY_REQUIREMENTS.md:14` allows the weights to be public in P1. `classifyModelP` uses
  `Weights := Unit`, with the weights inside the public R; this is fine for P1 and would not be for P3. The repository
  rule forbids committing them: pin them, fetch them, and commit only hashes and verdicts.
- **Sizes (logical, in Lean's field shapes).** int8 matrices: 116,391,936 per block, 3,026,190,336 in all (about 3.03
  GB). Small tables: about 2.0 M integers in all (gains 159,744; multipliers 798,720; RoPE 425,984; exp 6,656; groups
  239,616; ACT 92 tables × 4096 = 376,832). Embedding: 402,653,184 int16 (805 MB). Margin vector: 3,072 int16. The
  Rust arrays are larger because they are padded to `d_pad = 4096` (`private_block.rs:637-645`).
- **What each premise asks of the data.**
  - `hWeights`: every int8 weight and gain in [−127, 127]; the 7 multiplier vectors ≤ 2^14; |cos|, |sin| ≤ 2^7;
    0 ≤ exp ≤ 2^9 on all of ℤ (so the 256-entry table needs an extension); |act| ≤ 2^31; group < nG; `act 0 2048 = 0`.
  - `hIn`: holds for any int16 embedding, at fixed V, bos, ns and template.
  - `hOut`: |wΔ| ≤ 32767 plus the scalar classes.
  - `hR`: the calibrations only.
  - `hPins`, `hdom`, `hp`, `hp…`: configuration only; they hold for every R with V = 131,072, and n = 55 is needed for `hp`.
  None of these bounds is in danger at production. Each mirrors a Rust refusal, and the exporter loaded all 26 blocks
  and passed `stage_block_is_the_statements` (`r0.all_blocks_stage_ok = true`). They are satisfiable for a reason that
  has nothing to do with production: they are per-field class bounds that never compare R with the pinned digests.

## C. Plans

### C.1 Check (1): the public premises are jointly satisfiable at the production configuration and weights

**1-A. A literal Lean term for `R_prod`. Rejected for the weights.** That means 3.43e9 numbers (about 3.8 GB of
data), many times that as Lean source, and kernel `decide` over 3.4e9 bounds. `native_decide` would break the
three-axiom rule. Only the small parts (about 2.0 M integers, the OUT-C scalars and the template) could be literal,
and even that is untested at this scale: `JDeployedConstsJ` holds about 3 k literals, and a 77 k-entry list per block
risks the memory blow-ups recorded before.

**1-B. A generic Lean theorem plus an external class-and-digest certificate. Recommended.**
- Lean: 1-2 new files, 6-8 declarations, about 150-250 lines.
  1. `ProdShape q n R`: R.inp = `shieldIn shieldS0 q n R.inp.emb` with q one of the three policies and 1 ≤ n ≤ 55
     (49 for hate); `R.row = 127`; R.out scalars = (0, 127, 1024, 2439, 10, 5); calibrations = `shieldExportU1`.
  2. `pubSat_of_class`: from hR, hW, hIn, hOut and V, the 14-conjunct statement of `pubSatAdm` at
     `jDeployedConfigS R` and any `2^20 ≤ Lq < 2^64`. It is `FinSl10.pubSatAdm` with its 6 lemmas specific to
     `admRunS` replaced by hypotheses; every other lemma is already generic in R.
  3. `sealSUV15_atClass`: the seal at `jDeployedConfigS R`, `shdP_K`, `o0 = (([],none),c)`, `nI = 0`, leaving only R
     and its four class facts plus the binders that do not constrain (dBase, rJ…tB, geom).
  4. A production-shaped synthetic run: n = 55, row 127, production OUT-C scalars, zero weights, exp ≡ 1. Prove all
     the classes, and prove **at least two admissible inputs** (emb ≡ 0, so every content id ≥ 1000 is admitted). This
     fixes the privacy vacuity of A.0.3. Failure control: g0 = 128 fails `OutCPublic.Valid`.
- External, a new script in the style of `zk60_check_j_consts.py`: about 400-600 lines of Python, or a `--check-classes`
  mode in `zk60_export_j_config`.
  1. Re-hash `profile.json` and the 26 manifests, as `verify_export_u1.py` does.
  2. Recompute the Rust digests and compare them with the Lean bytes: `emb_digest` (BLAKE3 over
     "hashline/classify/embedding-int16/v1" ‖ V ‖ d ‖ emb, `token_io/classify.rs:860-878`), `w_digest` (`:880-898`) and
     the 26 `BlockPublic::digest` values (`private_block.rs:975-1022`: framed weights, RoPE/exp as i64, FFN, act as
     i16, "R13-accuracy" ‖ encoded accuracy). These are 28 comparisons against `jP0EmbeddingDigestBytes`,
     `jP0WeightsDigestBytes` and `jP0BlockDigestsBytes`.
  3. Check the 22 × 26 + 6 + 11 class clauses on about 3.8 GB streamed.
  4. Emit a certificate JSON whose SHA-256 is recorded.
  The bounds do not depend on index order within a field, so the decoder's layout matters only for `act0` and the
  extension of exp.
- Risks:
  - Reproducing `accuracy.encode()`, which holds the multipliers, groups and ACT registry, outside Rust.
  - BLAKE3 must be available to Python.
  - The certificate is evidence, not a kernel proof.
  - The read is heavy: run it under the resource guard (`--class cpu`) and outside timing windows.
- Reuses: `pubSatAdm`, `jConfigPinsS_adm`, `shield_in_valid`, `shield_outc_valid`, `shieldU1Run_valid`,
  `AdmTokSJ`'s zero-plane admissibility, `verify_export_u1.py`, and the exporter's loader.

**1-C. A map from each class clause to its Rust door.** Cheap, and needed as documentation anyway. One table of the 39
data-class clauses, each with its Rust refusal (`file:line`), plus the exporter's evidence that all 26 blocks load. The
Lean docstrings already cite most of the lines (`CircuitBlock.lean:186-199`, `CircuitTokenRun.lean:56-59`,
`CircuitOut.lean:743-747`). Work: 39 rows and about 10 Rust functions to read. Risk: it trusts the same Rust code that
is under test, and recomputes nothing.

**1-D. A Lean-executable checker with a proved specification. The strongest option short of a kernel proof; deferred.**
Decoders from bytes to `BlockPublic`, a Boolean checker, and `check = true → Valid`, run as a compiled `lake exe` on the
files. Work: 3-4 files, 25-35 declarations, about 600-1,000 lines. SHA-256 or BLAKE3 must also be written in Lean, about
200-300 lines. Risk: the compiled run is not a kernel proof; the cost.

**1-E. An admissible production input.** This is not a premise, but without it completeness, knowledge soundness and
zero knowledge are empty at production. Lean cannot evaluate `classifySpecP R_prod` (about 3e9 integer
multiply-accumulates per token, ×128 tokens). The evidence has to be external: one honest Rust J v2 prove and verify on
a production item, plus the integer-model golden comparison that `ZK60_LEAN_PRODUCTION_STATEMENTS.md` (verifier table)
already calls "testing, not proof; unavoidable".

**Recommendation for (1):** 1-B together with 1-C, plus the 1-E evidence, labelled honestly. Decide 1-D later.

### C.2 Check (2): the Lean configuration against the Rust

Facts. `JDeployedConstsJ.lean` has 169 definitions. 78 are used elsewhere: the keys, domain, header, digests, rows,
entry flags and R₀. 91 are not used anywhere. Lean constants with exported twins that are typed by hand and never
linked to the generated file include: the shape words; V, bos, yes, no, pad, ns and the prefix/suffix lengths; the
verdict row; the J layout constants, destinations and sites (`JGeom.lean`); the gate shifts; the input endpoint
geometry; the IN-C part length 602; decoder 14,080.

**2-A. Extend the existing pipeline. Recommended now.**
- Rust exporter (`token_io/classify_j_config_export.rs`), about 30-40 new fields:
  - final norm and c (already in the JSON but not generated into Lean), limbs = 5, n;
  - rows and fold rounds of the J rungs (8);
  - the /2 block tower (about 16) with the A/H mask bases 2280/2516 and sites 111/44;
  - the block decoder counts 3,328 and 47,742, and OUT-C 11,008;
  - the IN-C/OUT-C boundary geometry (6);
  - the template id lists (58 + 7/7/13 + 7 + 1 ids);
  - the longest single hash input.
- Generator: about 100 more lines.
- One new Lean link file, downstream of `JGeom`, `StageCheckValid` and `RunShieldInstP` to avoid import cycles. It holds
  about 70 equalities, all by `rfl` or `decide` on small lists:
  - shape words 11;
  - IN-C policy 8, plus the template lists 4;
  - J geometry 30;
  - block tower about 10;
  - counts 6;
  - gate shifts 1;
  - input endpoint 6.
  It also links the fields of `ProdShape` (n, row, final norm, c, limbs, V) to the exported values.
- Reuses: the exporter, generator, byte-for-byte checker and `RECORD.md` format.
- Risks: model edits that a link cannot fix (D4, D2); regenerating changes the hash of `JDeployedConstsJ`, so re-run the
  checker.

**2-B. Measured transcript counts.** A test-only counting hook on the BLAKE3/transcript wrapper, and one honest J v2
proof under the guard. It compares the measured counts per phase, and the longest query (for Lq), with `QCntS.lean`.
`RECORD.md` §4 notes that today's counts come from formulas, not from a transcript. Work: one hook plus one heavy run.
Risk: the hook must cover every hash call site; the `hash_domain_tests.rs` census helps.

**2-C. The Lean verifier on Rust receipts.** Run `verifyReceiptHR lrV2` with a concrete keyed BLAKE3 on golden and
tampered Rust receipts. This is the "production acceptance by the Lean verifier" row that
`ZK60_LEAN_PRODUCTION_STATEMENTS.md` marks "proposed; needs your ruling". Thousands of lines. Defer, and ask Victor.

**Recommendation for (2):** 2-A now, 2-B next, 2-C only on a ruling.

### C.3 Header coverage and the production profile (both checks need these)

- **Header coverage.** The three places that take `JHdrPinS` apart use lengths only (`NoTrP.lean:86`,
  `FarDepSJ.lean:197`, `ZkSAsm.lean:155`). 71 files mention it, mostly passing it along.
  - Option (i): weaken it to a length predicate (88 / 56 / params ≤ bound), re-gate, and cover every policy, n and chunk.
    Work: about 3-5 proofs plus the audit of those 71 files.
  - Option (ii): one exported header per variant. There are 159 single-chunk (policy, n) variants, and multi-chunk posts
    have no bound.
  Recommend (i).
- **Production profile.** If Victor registers a non-development J v2 profile, the domain (74 B) and the parameter line
  change, so the constants must be regenerated. The length lemmas (`startLenDomS` = 86, `hdrLensS` = 2,469) and the 13
  files that use them, or `jDeployedConfigS_hdr`, need re-proof.

**Rulings Victor needs:**
- which profile string is "production";
- whether the seal must cover every (policy, n, chunk) request;
- that an external certificate is acceptable for the 3.4e9 production numbers (a kernel proof is not feasible).

## D. Places where the Lean model and the Rust may disagree

| # | Item | Lean | Rust | Status |
|---|---|---|---|---|
| D1 | Production profile | `jRunDomainBytes` = `…w16b6j-dev-only/2` (`JDeployedConstsJ.lean:55-62`) | `run.rs:193`; scope "Not production or a privacy acceptance" (`classify_w16r2.rs:40-41`) | **confirmed gap**: byte-equal, but the matched profile is a development profile |
| D2 | Header per request | `JHdrPinS` pins n = 55, chunk 0/1, sexual (`JDeployedConstsJ.lean:81, 98-258, 275-282`) | header varies with `--content-len`, `--whole-len`, `--chunk`, `--policy` (`classify_j_config_export.rs:100-130`); 3 policies (`token_io/classify.rs:224-232`) | **confirmed mismatch (coverage)** |
| D3 | R against the pinned header and digests | `admRunS` n = 0, row 0, out (1, 1, 1, 0), zero weights (`AdmTokSJ.lean:52-56`); nothing relates R to `cfg` (`SampleSJ.lean:225-236`) | header n = 55, verdict row 127, final norm 127/1024/10/2439 (`j_v2_config.json`) | **confirmed at the witness** (harmless to the theorem; it decides what check (1) means). At production: to check through the link of C.1 |
| D4 | IN-C/OUT-C boundary geometry | `shdP_incGeo = ⟨14, 38, bInRow, 1, 6⟩`, `shdP_outcGeo = ⟨14, 38, 32, 2, bOutRow⟩` (`RunShieldInstP.lean:149, 192`), with bInRow = 128 ≥ bRows = 38 | W16B6B boundary: log_n 12, 128 data rows, 134 rows (`RECORD.md` FINDING-CFG-1; `boundary.rs:202-207`) | **possible mismatch, to check**: `bRows`/`bLogN` are read in J closure files (InstalledCover28InC 52 uses, InCSat 46, SWSatA 37) |
| D5 | Digests used by the verifier | `embeddingDigest`, `weightsDigest`, `blockDigest` are constants and free fields of `P₀` (`DeployedV2Inst.lean:168-184`) | `emb_digest`/`w_digest` (`token_io/classify.rs:860-898`), `BlockPublic::digest` (`private_block.rs:975-1022`) | **possible mismatch, to check**: nothing ties them to R |
| D6 | `checkOpening` | `fun _ _ _ _ => .ok ()` (`DeployedV2Inst.lean:176`), not pinned, used in 291 files | real opening checks | **to check**: the seal holds for every value, so it carries no weight there; confirm the Rust checks are modelled elsewhere |
| D7 | Oracle query length | Lq = 2^20 at the witness | IN-C wire limit 1,415,208 B (`JDeployedConstsJ.lean:991`) | **possible mismatch, to check** (export the longest query) |
| D8 | IN-C decoder queries | 14,080 (`QCntS.lean:369`, `FarDepSJ.lean:10`); `FarDepJ.jInNd_J` = 15,104 is the v1 value | export 14,080 v2 / 15,104 v1 (`JDeployedConstsJ.lean:994-999`) | **matches** (by reading; typed by hand, not linked) |
| D9 | Block and OUT-C decoder counts | 3,328, 47,742, 11,008 (`QCntS.lean:360-384`) | not exported | **possible mismatch, to check** |
| D10 | J tower | `JGeom.lean:120-140`: W2 2^14/120/18/33/6; W3 2^10/120/14/17/5; BASE 2^11/120/15/1 | parameter line: W2 widthlog14 depth18 pad120 rows33; W3 10/14/120/17; W4 11/15/120/1; geometry [26,27,54,19,28,30,275,20,5] | **matches** (by reading; fold rounds not exported) |
| D11 | Block tower at revision 3 | `blockTowerV2` written for /2 (`B6bTowerGeom.lean:158-181`) | `revision2()` includes `W16B6B_SHIELD_T128_H24_V3` (`block_compact.rs:54-61`) | **matches** (by reading) |
| D12 | Calibration against W16B6B/3 | `ShieldU1Run` from the W16R2 `export_u1` (`RunShapeShieldU1.lean:1-5`) | B6b refuses any change of the integer relation (`classify_w16r2.rs:158-170`); same profile SHA 9464… | **matches** (by reading plus SHA) |
| D13 | Symmetric int8 | \|w\| ≤ 127 (`CircuitBlock.lean:201-209`) | refuses `i8::MIN` (`private_block.rs:936-940`) | **matches** |
| D14 | exp table | `exp : ℤ → ℤ`, 0..2^fe at every integer (`CircuitBlock.lean:219-220`) | 256 entries, exp[0] = 2^fe, monotone (`private_block.rs:646-655`) | **bounds match**; Lean is looser. The extension convention is to check (decoder) |
| D15 | RoPE | \|cos\|, \|sin\| ≤ 2^7 | `-one_ro..=one_ro`, `F_RO = 7` (`tables_attn.rs:43`), row 0 pinned | **matches** (Lean looser) |
| D16 | Multipliers | ≤ 2^14 | `m > 1 << 14` refused (`accuracy_fold.rs:1058`) | **matches** |
| D17 | ACT | \|act\| ≤ 2^31; `act 0 2048 = 0` | `scaled_abs` (`accuracy_aligned.rs:44-45`, value not re-read); `words[2048] != 0` refused (`accuracy_act.rs:21`) | **act0 matches**; the \|act\| bound is to check (`scaled_abs` value) |
| D18 | Margin vector | \|wΔ\| ≤ 32767 | −32768 refused (`token_io/classify.rs:1083-1085`) | **matches** |
| D19 | OUT-C scalars | class bounds (`CircuitOut.lean:748-760`) | g0 127, cn 1024, tn 10, ceps 2439, c 0, 5 limbs (parameter line) | **matches** (by hand; not exported into Lean) |
| D20 | Field | `U² = 7`; `gP` (`CircuitField.lean:39`) | `F_p[u]/(u²−7)` (`field.rs:136`); P exported | **matches** |
| D21 | V, rows, keys, flags | `shieldV` = 131,072; 128/130/128/130; 40 keys | export | **matches** (decide; checker) |
| D22 | Block shape `ceps` comment | "ceps = 1 at every registered shape" (`CircuitBlock.lean:131`) | `norm_ceps` 2439 (`verify_export_u1.py`) | **matches** (the clause 1 ≤ ceps ≤ 2^24 holds; the comment is stale) |
| D23 | dBase fields | fields of `Draws` that the coins leave | per-proof draws | **to check** |

## E. Not done in this lane

- Not read: the export files and manifests, which are outside the worktree, so I do not know whether the manifests list
  SHA-256 values for each array.
- Not read: the format of `AccuracyPublic::encode` and the value of `scaled_abs`.
- Not done: an audit of all 71 users of `JHdrPinS`.
- Not done: a trace of which `dBase` fields survive.
- Not checked: whether `AdmTokSJ`'s admissibility proof generalises to n = 55 without new kernel cost.
