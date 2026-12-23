# D113 (3): external certificate for the J v2 production export (2026-12-17)

Lane `claude/d113-cert`, base `claude/seal-batch` @ d92f04d51. Nothing here is a proof of privacy or
soundness. The certificate ties the production files to the Lean constants and to the Lean class rules;
the Lean seal supplies the rest. Read-only on the export; no data file written; no Lean file edited.

**Re-issued 2026-12-18** against the final production constants. The first issue (certificate `286853c3...`,
script `432b0b33...`) read the development profile's config JSON and the constants file before it was regenerated
from the production export. That issue read `results/zk60_claude_d113_prof_20261217/j_v2prod_config.json`
(`6d4680b6...`) and `JDeployedConstsJ.lean` (`daa1387e...`), producing `j_prod_cert.json` (`cc2f7355...`)
and `selftest.json` (`f0bb4348...`) with script `c040fa65...`.

**Re-issued 2026-12-23** with the updated `scripts/zk60_check_j_prod_cert.py` (`45f366d1...`), which adds:
(1) static Rust source-text parsing and checking of all three D113 category policies
(`shieldstral-1.0-3b-moderate-sexual/1`, `shieldstral-1.0-3b-moderate-violence/1`,
`shieldstral-1.0-3b-moderate-hate/1`, including `margin_scale_bits` and strict structural checks on
`policy_shieldstral_category` and `shieldstral_category_policies()`, cross-checked against
`formal/ZK60Formal/StageCheckValid.lean` and `j_v2prod_config.json`; note this statically parses the Rust
source text rather than compiling and executing the built Rust `Policy` constructors), and (2) the 26-layer
`ShieldU1Run` export check folded in from `verify_export_u1.py` against `formal/ZK60Formal/RunShapeShieldU1.lean`.
Guarded runs: build (`45 s`, `1.90 GiB`), `--self-test` (`17 of 17`, `4 s`, `1.71 GiB`), full run (`7 s`, `0.93 GiB`),
repeat full run (`7 s`, `0.93 GiB`, byte-identical), and a full-run control with `QUERY_HATE[0] = 131072`
(exit 1, failing `InPublic.Valid.kap.hate`, `StageCheckValid.policy_match.hate`, and `InPublic.Valid.kap`).

## Result

**PASS.** 28 of 28 digests match the Lean constants byte for byte. Every clause holds on the data
(86 clause keys, 609 input files, 4,249,132,083 bytes hashed; all 3 D113 policies checked; all 26
`ShieldU1Run` layers match `RunShapeShieldU1.lean`). `--self-test`: 17 of 17 negative controls behave
as expected. The certificate JSON is byte-identical on repeated runs.

| artifact | SHA-256 |
|---|---|
| `j_prod_cert.json` (107,750 bytes) | `89c99993d6ff853e5e7c98660a45bc6c0d17fd25aad4386d2d04cb1187ced536` |
| `selftest.json` (3,399 bytes) | `29255fca427927424d7297cbfe16423a590c04f1273c5bd43ff67011a32f4bfc` |
| `scripts/zk60_check_j_prod_cert.py` | `45f366d1d3bd9198fe7db2cfe833d10408bf771cbf5201a8334c6e696765b141` |
| `.../hashline/examples/zk60_b3sum.rs` | `4b07311b484f432038dc3fb5aeb8f0b549f201d0cdd7163b6830e56b7b1bc0c2` |

The certificate holds the script's own hash, the Lean file's hash, the config JSON's hash, the classify.rs
hash (policy ids), the built example's hash, the SHA-256 and byte count of all 609 input files, the 28
digests (recomputed, expected, framed byte count, and the config JSON's value, which agrees too), and
every clause with count, min, max, per-layer min/max and failing layers. It carries no weight, table or
embedding value beyond min/max. `profile.json` = `9464388091d8...ce20a` (pinned).

## Exact commands

```
# BLAKE3 primitive: one example, only the blake3 crate (Cargo.lock unchanged; git status shows no change to it)
CARGO_TARGET_DIR=<build-dir> \
python3 scripts/zk60_resource_guard.py run --class build --label claude-d113-cert-build --need-gib 8 --cap-gib 16 \
  --max-secs 3000 --wait-secs 3600 --result-json build.guard.json --log build.log -- \
  /opt/homebrew/bin/cargo build --release --offline --locked -j 8 \
  --manifest-path ops/zkp-mvp/gpu-metal/hashline/Cargo.toml --example zk60_b3sum
# negative controls (in memory only)
python3 scripts/zk60_resource_guard.py run --class cpu --label claude-d113-cert-selftest2 --need-gib 8 --cap-gib 24 \
  --max-secs 1800 --wait-secs 3600 --result-json selftest.guard.json --log selftest.log -- \
  python3 scripts/zk60_check_j_prod_cert.py --self-test --json-out results/zk60_claude_d113_cert_20261217/selftest.json
# full run over the production export
python3 scripts/zk60_resource_guard.py run --class cpu --label claude-d113-cert-full2 --need-gib 12 --cap-gib 32 \
  --max-secs 3000 --wait-secs 3600 --result-json full.guard.json --log full.log -- \
  python3 scripts/zk60_check_j_prod_cert.py --json-out results/zk60_claude_d113_cert_20261217/j_prod_cert.json
```
Defaults: export `~/zk60-artifacts/astra-merged-w16r2-slget05j/verifier-export-w16r2-94643880`, Lean file
`JDeployedConstsJ.lean`, config `j_v2prod_config.json`, example in cargo's default target folder (else `--b3`).

## Guard receipts (watchdog-only guard; peak RSS is the sum sampled at 0.5 s)

| step | exit | wall | peak RSS | min available RAM |
|---|---|---|---|---|
| build (cargo, example) | 0 | 45 s | 1.90 GiB | 226.25 GiB |
| self-test (17 controls) | 0 | 4 s | 1.71 GiB | 226.81 GiB |
| full run | 0 | 7 s | 0.93 GiB | 227.61 GiB |
| full run, repeat (identical certificate) | 0 | 7 s | 0.93 GiB | 227.60 GiB |

The full run reads files already in the page cache (a cold read of 4.2 GB takes longer). The 0.5 s sampling
can under-read a short peak: the embedding (805 MB) is held in memory once.

## What the digests are (read from the Rust; the framing is restated in the script)

- `emb_digest`: BLAKE3(`hashline/classify/embedding-int16/v1` || u64 V || u64 d || embedding words, int16 LE),
  V = 131072, d = 3072 (`classify.rs:860-878`, A30 tree form is the same hash). The embedding is READ from
  `token_io/embedding_int16.bin` (`classify_cli.rs:385-386`); the loader refuses it unless its SHA-256 equals the
  one re-derived from the pinned tied tensor (`classify_tied.rs:362-365`). So "derivation=native-R12b-recompute_tied_tables"
  is a check on the file, not a different source of bytes. The digest of the file matches the Lean constant.
- `w_digest`: BLAKE3(`hashline/classify/margin-vector-int16/v1` || u64 d || margin words, int16 LE). The Rust uses
  the re-derived row `tied.w` (`classify_tied.rs:527`), refused unless equal to `margin_int16.bin` (`:366-368`).
  The file's digest matches the Lean constant.
- `BlockPublic::digest` (`private_block.rs:975-1022`, a21 form the same bytes): domain `hashline/private-block-public/1`;
  `wq, wk, wv, wo, gamma_a` as int8 bytes, each preceded by u64 length; `rope_cos, rope_sin, exp` as i64 LE, each
  preceded by u64 length; `gamma_m, wg_t, wu_t, wd_t` as int8, each with u64 length; the typed FFN `act` field
  (u64 256, then 256 int16 LE); then `R13-accuracy`, u64 length, `AccuracyPublic::encode()` (domain
  `zk60-low-public/v2\0`, registry `shieldstral-int12-v1`, stack `low-h24-v1`, geometry, nine base shifts as u32,
  silu member, seven multiplier vectors as u16, groups, group ids as u64, raw act tables as int16).
  Two facts the file layout hides, both reproduced in the script and confirmed by the digests:
  1. **The int8 matrices are hashed padded**, with zeros: model axis 3072 to 4096, hidden axis 9216 to 16384
     (`trained_block.rs:1401-1406`, `pad_matrix`; head slot map is the identity at 32 query heads over 8 key-value
     heads). Framed length of block 0: 243,571,608 bytes.
  2. **The FFN `act` field is not in the export**: for a non-legacy stack it is the frozen int16-out SiLU member
     (-3, -11), generated (`trained_block.rs:1361-1362`, `zkp-core/src/tables.rs:int16out_generate`). The script
     regenerates it in Python (float64, same formula); a mismatch would have shown in all 26 digests.
  Base shifts come from the manifest constants (`norm_tn, sh_qkv, sh_s, sh_o, sh_ao, sh_g, 0, sh_h, sh_z`,
  `Shape::accuracy_base`, `shape.rs:940`).

## Lean field to export file and array

Files are under `layer_NN/` (26 layers) and `token_io/`. Lean's `S.Wid` = 3072, `S.QC` = 4096, `S.KC` = 1024,
`S.Hid` = 9216, `S.Tok` = 128, `S.half` = 64. The files hold the transposed index order for some matrices
(`wq` is [QC, Wid]); every clause is elementwise, so the orientation does not matter.

| Lean field (clause) | file and array | checked as |
|---|---|---|
| `BlockPublic.Valid.gA` / `gM` | `gamma_a.bin`, `gamma_m.bin` (int8 [3072]) | -127 <= v <= 127 |
| `wq wk wv wo wg wu wd` | `wq.bin [4096,3072]`, `wk.bin [1024,3072]`, `wv.bin [1024,3072]`, `wo.bin [3072,4096]`, `wg_t.bin [3072,9216]`, `wu_t.bin [3072,9216]`, `wd_t.bin [9216,3072]` (int8) | -127 <= v <= 127 |
| `mq mK mv mo mg mu md` | `m_q m_k m_v m_o m_g m_u m_d .bin` (int64 [4096,1024,1024,3072,9216,9216,3072]) | 0 <= v <= 2^14 (and the Rust narrow window 1..2^bits) |
| `mg` (folded, see the Lean doc) | `m_g.bin` with `silu_group_ids.bin`, `silu_groups.bin`, manifest `sh_g`, `sh_h`, `silu_member` | folded gate multiplier `m_g << (gate_shift - gate_shifts[ch])` <= 2^14, derived in the script as `group_folds_for` does |
| `cos`, `sin` | `rope_cos.bin`, `rope_sin.bin` (int64 [128,64]) | abs <= 2^7 |
| `exp0`, `exp1` | `exp.bin` (int64 [256]) | 0 <= v <= 2^fe, fe = manifest `f_e` = 9. Lean's `exp : Z -> Z` is the table inside [0,256) and 0 outside (`BlockW16U1ExportCheck.lean:743`), so the clauses reduce to the 256 entries; 0 lies in [0, 2^fe]. Checked: exactly 256 entries, min 0, max 512 |
| `act` (scaled) | `act.bin` (int16 [nG,4096]) times `2^(24 - sh_h + e_out - base_e_out)` per group | abs <= 2^31 (Rust: <= 32767 * 2^16). Not a file array: Lean's `act` is the verifier-derived scaled table (`accuracy_aligned.rs:35-45`). Also checked: rows equal the generated Shieldstral member |
| `grpF` | `silu_group_ids.bin` (int64 [9216]) | 0 <= id < nG, nG = rows of `act.bin` (3 or 4); every group used |
| `act0` | `act.bin` column 2048 for every group, raw and scaled | = 0 |
| `S.fe`, `S.nG` | manifest `constants.f_e`, `tables.act.group_members` | 9; 3 or 4 (<= 4) |
| `InPublic.Valid.V1, V2` | `token_io.json` `embedding_table.shape[0]` | 2 <= V = 131072 <= 2^17 |
| `bos` | `token_io.json` `bos`, equal in `classifier.json` and `profile.json` | 1 < V |
| `emb` | `embedding_int16.bin` (int16 [131072,3072]) | int16 range (by dtype); min -16, max 16 |
| `kap`, `ns`, `margin_scale_bits` | **no file**: Rust constants of all three D113 category policies (`shieldstral-1.0-3b-moderate-{sexual,violence,hate}/1`, `classify.rs` `CATEGORY_TEMPLATE_HEAD`, `QUERY_{SEXUAL,VIOLENCE,HATE}`, `CATEGORY_TEMPLATE_TAIL`, `policy_shieldstral_category`, `shieldstral_category_policies()`). The script statically parses the Rust source text (enforcing exact template chaining and pure constructor bodies, not compiling/executing Rust) and cross-checks against `StageCheckValid.lean` and `j_v2prod_config.json` | every id < V (max 84083 in `QUERY_HATE`; lengths 72/72/78 + 1, `n_max` 55/55/49); `ns = 1000 < V`; `margin_scale_bits = 0x3ed11ff597db2fb6` |
| `isT` (a Bool per position) | no data counterpart; it is the template layout | not checked (carries no bound clause) |
| `OutCPublic.Valid.w` | `margin_int16.bin` (int16 [3072]) | -32767 <= w <= 32767 (min -32767, max 31800) |
| `c`, `g0a/b`, `cna/b`, `cepsa/b`, `tn` | `classifier.json` `threshold_c`, `final_norm.{g0,cn,ceps,tn}`; equal to `j_v2_config.json` `p0.embedding_fold` (127, 1024, 2439, 10, c = 0) | the Lean bounds |
| `limbs`, `win`, `nowrap` | `byte-limbs=5` in the parameter line of `j_v2_config.json` (`params_ascii`) | 3072*127*32767 + 2^33 + 1 <= 2^40; 2^40 + that < gP |

Fields with no clear counterpart, reported and not guessed: `kap` and `ns` (policy constants in Rust, no file),
`isT`, and `OutCPublic.limbs` (only in the config's parameter line, not in the export). The rest of
`BlockShape.Valid` (shifts `sq..sdown`, `window`, `wrho`) is derived from the Rust `Shape`, not from files; the
script checks only the manifest-visible part (`cnA, cnM <= 2^24`, `1 <= ceps <= 2^24`, `tn <= 16`, `fp <= 12`,
`sgate <= 24`, `nG <= 4`). The Rust also enforces facts that are not Lean clauses and are not re-checked here
(`exp[0] = 2^fe`, `exp` non-increasing, RoPE row 0 structure, padding zero, `tn >= 1`, window 32 bits).

Extreme values (all 26 layers): int8 weights and gains within [-127, 127]; raw multipliers mq 1..14, mK 1..18,
mv 5..64, mo 11..256, mg 4..64, mu 1..14, md 4..64; folded mg 6..144; cos/sin exactly +-128 (= 2^7, tight);
exp 0..512 (= 2^9, tight); scaled act -1,171,456..268,304,384 (< 2^31); act at index 2048 = 0 in every group.

## Lean clause to Rust refusal (plan item 1-C)

Paths under `ops/zkp-mvp/gpu-metal/hashline/src/`, lines at this commit. The Lean file's own line citations
(for example `private_block.rs:631-643`, `classify.rs:552-647`) have drifted; these are the current ones.

| Lean clause | Rust refusal (file:line) |
|---|---|
| `gA gM wq wk wv wo wg wu wd` (symmetric int8) | `private_block.rs:936-939` (`c.contains(&i8::MIN)`, "symmetric int8", in `check_accuracy_for_shape` :921); `private_block/witness_accuracy.rs:510-515` (same check in the witness) |
| `mq mK mv mo mu md` (and `mg` raw) | `private_block/accuracy_public.rs:138-139` (`m == 0 \|\| m > 1 << bits`, bits [5,5,6,8,6,4,6]); `private_block/trained_accuracy.rs:74-77` (u16 narrowing); `accuracy_groups.rs:44-46` (gate multiplier in 1..=64) |
| `mg` folded <= 2^14 | `private_block/accuracy_groups.rs:60-66` (`g > 1 << 14 \|\| h > 1 << 8`); window `:52-56` |
| `cos sin` (abs <= 2^7) | `private_block.rs:648-652` ("rope table structure", `-(1<<F_RO)..=1<<F_RO`) |
| `exp0 exp1` (0 <= exp <= 2^fe) | `private_block.rs:654-655` ("exp table structure"); length 256 checked just above, in the "public table shape" refusal |
| `act` (abs <= 2^31) | `private_block/accuracy_aligned.rs:38-39` (scaled exponent window), `:44-45` (`checked_mul` and `abs <= scaled_abs()`, 32767 * 2^16) |
| `grpF` (id < nG, nG <= 4) | `private_block/accuracy_groups.rs:34` (1 to 4 groups), `:44-46` (id < groups, every group used); `accuracy_public.rs:142-143` (group-id and table lengths) |
| `act0` (act 0 2048 = 0) | `private_block/accuracy_act.rs:22` (`words.len() != 4096 \|\| words[2048] != 0`); `accuracy_public.rs:157-163` (table equals the generated member) |
| `InPublic.Valid.V1, V2` | `private_block/token_io.rs:480-481`; `private_block/token_io/classify.rs:1080-1081` |
| `bos` < V | `private_block/token_io.rs:483-484`; `classify.rs:1087-1089` |
| `emb` int16 | by type: `ClassifierTables.emb: Vec<i16>` (`classify.rs:854`), read at `classify_cli.rs:385-386` |
| `kap` (template ids < V), `ns` < V | `classify.rs:1098-1099` (every prefix, suffix, yes, no id < V), `:1101-1102` (0 < num_special < V) |
| `OutCPublic.Valid.w` | `classify.rs:1084-1085` (word -32768 refused) |
| `c` abs <= 2^33 | `classify.rs:1105` |
| `g0 cn ceps tn` | `classify.rs:1112-1114` (g0 1..=127, cn 1..=2^20, ceps 1..=2^40, tn 1..=16) |
| `win`, `nowrap` | `classify.rs:1125-1130` (limbs from `d*127*32767 + C_MAX + 1`, "wrap the field") |

## Negative controls (`--self-test`, in memory only; 17 controls, full output in `selftest.json`)

Full machine-readable output is recorded in [`selftest.json`](selftest.json) (`schema: zk60-j-prod-cert-selftest/2`, `17/17` `as_expected: true`).

| # | control | clause check | digest vs Lean |
|---|---|---|---|
| 1 | `baseline (layer 0 unmutated)` | passes | matches |
| 2 | `one int8 weight (wq[0,0]) = -128` | **fails** (`BlockPublic.Valid.wq`) | **differs** |
| 3 | `one multiplier (m_q[0]) = 2^14 + 1` | **fails** (`BlockPublic.Valid.mq`, `Rust.narrow.m_q`) | **differs** |
| 4 | `one in-range data byte (wd_t[5,7]) changed by 1` | passes | **differs** |
| 5 | `baseline token_io` | passes | both match |
| 6 | `margin[0] = -32768` | **fails** (`OutCPublic.Valid.w`) | `w_digest` **differs** |
| 7 | `one embedding word changed` | unaffected | `emb_digest` **differs** |
| 8 | `baseline policies (sexual, violence, hate)` | passes | n/a (Rust policy check) |
| 9 | `policy sexual (QUERY_SEXUAL[0] = 131072 >= V)` | **fails** (`InPublic.Valid.kap.sexual`, `StageCheckValid.policy_match.sexual`, `InPublic.Valid.kap`) | n/a |
| 10 | `policy violence (QUERY_VIOLENCE[0] = 131072 >= V)` | **fails** (`InPublic.Valid.kap.violence`, `StageCheckValid.policy_match.violence`, `InPublic.Valid.kap`) | n/a |
| 11 | `policy hate (QUERY_HATE[0] = 131072 >= V)` | **fails** (`InPublic.Valid.kap.hate`, `StageCheckValid.policy_match.hate`, `InPublic.Valid.kap`) | n/a |
| 12 | `drop QUERY_HATE from shieldstral_category_policies()` | **fails** (`InPublic.Valid.policies_complete`, `InPublic.Valid.kap.hate`, `InPublic.Valid.ns.hate`, `InPublic.Valid.margin_scale_bits.hate`, `InPublic.Valid.kap`, `InPublic.Valid.ns`) | n/a |
| 13 | `margin_scale_bits tampered by 1 ULP` | **fails** (`InPublic.Valid.margin_scale_bits.{sexual,violence,hate}`, `InPublic.Valid.kap.{sexual,violence,hate}`, `InPublic.Valid.kap`) | n/a |
| 14 | `baseline ShieldU1Run (26 layers)` | passes | n/a (export calibration check) |
| 15 | `ShieldU1Run layer 0 norm_cn_a + 1` | **fails** (`ShieldU1Run.layer_tuple_match`, `ShieldU1Run.all_26_layers_match`) | n/a |
| 16 | `ShieldU1Run layer 25 sh_ao + 1` | **fails** (`ShieldU1Run.layer_tuple_match`, `ShieldU1Run.all_26_layers_match`) | n/a |
| 17 | `ShieldU1Run layer 12 fixed norm_tn = 10 (!= 9)` | **fails** (`ShieldU1Run.fixed_constants`) | n/a |

The mutations live in memory (numpy copies, in-memory Rust source text, and in-memory calibration lists); no file is written or opened for writing.

## Notes for the coordinator

- The certificate shows that the production bytes hash to the constants in `JDeployedConstsJ.lean` and satisfy the
  class clauses. That the Lean `R` for the production run is one whose public data hash to those constants is the
  seal's collision-resistance step, not this script's. The digests bind padded matrices and the generated FFN
  `act`, not the Lean `BlockPublic` objects directly.
- The checker reads `kap`/`ns` from the Rust source text and `limbs` from the config JSON, because the export
  holds neither. If D113 wants those two tied to a file, the policy needs to be exported.
- Reproduce: build the example (above), run the full command; the certificate is deterministic (no clock or path
  inside), so two runs give identical bytes while the script, Lean file, config and Rust text are unchanged.
