# ZK60 Post-Quantum Security Review (Draft)

**Status:** Draft for co-coordinator review (2026-12-04; not yet sent to console).  
**Question addressed:** *"Are our ZKPs quantum-safe, or do we need additional work?"*  
**Authors:** Antigravity (source-cited cryptographic inventory across all shipped, dormant, and planned paths) + Claude co-coordinator (post-quantum security-level arithmetic and QROM analysis, merged from `RECOVERY_COORDINATION.md` 2026-12-04T02:36:53Z).

---

## Executive Summary

**Short answer:** **Our installed ZKP (`hashline`) contains zero Shor-vulnerable primitives, and published receipts are already resistant to harvest-now-decrypt-later (HNDL) attacks on privacy (~128-bit quantum hiding). However, we DO need additional work in three specific areas before claiming full post-quantum security:**

1. **ZKP Soundness parameter margin (Grover halves Fiat–Shamir soundness: ~97.8 classical bits → ~49 quantum bits):**
   - `hashline` uses only symmetric hashing (`BLAKE3-256`), finite-field arithmetic (`Fp`/`Fp2`), Reed–Solomon coset codes, Merkle trees, and masked sumcheck/LogUp/zero-check. Shor's algorithm does not break it.
   - Under the quantum random-oracle model (QROM) bound for the BCS transform (Chiesa–Manohar–Spooner, TCC 2019, ePrint 2019/834), a quantum prover making $t$ oracle queries succeeds with probability $O(t^2 \cdot \varepsilon + t^3 / 2^\lambda)$. With our current interactive soundness error $\varepsilon \approx 2^{-97.78}$ (8B T128, W16R2 $Q = 280$; J classifier floor = 97 bits) and no Fiat–Shamir proof-of-work grinding, $t^2 \cdot 2^{-97.78}$ reaches a constant at $t \approx 2^{48.9}$ — **roughly 49 bits of quantum soundness** (half the classical bits). Reaching **64 quantum bits** requires lifting classical per-query soundness to $\lambda_1 \approx 128$; reaching **100 quantum bits** requires $\lambda_1 \approx 200$ and outgrows `Fp2` ($|F| \approx 2^{128}$), requiring a larger extension field.
2. **D63 Lean formal proofs cover only the classical ROM (not QROM):**
   - `formal/ZK60Formal/Statements.lean` models adversaries as classical deterministic query trees (`OC`) over a classical random oracle and ideal uniform coins. A post-quantum formal claim requires a QROM lifting theorem (for which the round-by-round components of the D102 Lean library are the right base for a CMS19-style proof).
3. **Outside-the-ZKP product crypto contains live and planned Shor-vulnerable primitives:**
   - **Live today in `apps/proven-media/`:** **Ed25519** signatures on item ProofManifests (`proven_media/manifest.py:22-69,139-160`), optional **secp256k1 ECDSA** Base Sepolia anchor transactions (`proven_media/base_sepolia.py:27-32,172-203`), and classical **TLS/HTTPS** on outbound testnet RPC (`base_sepolia.py:94-96,114`).
   - **Planned in service specs (`ZK60_PROVING_SERVICE_SPEC.md` and the paused private service repo design):** **HTTPS/mTLS** (classical ECDHE/X25519 key exchange **is** an HNDL risk for plaintext uploaded to a hosted prover unless hybrid PQ TLS 1.3 such as `X25519MLKEM768` is enforced), **KMS/HSM Ed25519** manifest & tenant co-signing, **Base mainnet secp256k1** anchoring, **OIDC** tokens, container/image signing (`cosign`), and optional **TEE remote attestation / client-to-enclave encryption**.
   - **No input-owner asymmetric keys exist today:** `CLAUDE.md:38`'s phrase *"owner-private keys, salts and openings"* refers to the local directory `~/zk60-owner-private/` holding the app's dev Ed25519 key, 256-bit symmetric `app.key` (`HMAC-SHA256`), optional testnet secp256k1 key, random 256-bit author bearer tokens, and raw PCS decommitment files (`input.dec`/`output.dec` containing field words + 256-bit Merkle salts).

**Legacy routes (zero production exposure):**
- **zkVM route (RISC Zero + Groth16 over BN254, D2–D7):** Groth16 over BN254 is **totally broken by Shor for soundness** (though Groth16 zero-knowledge is information-theoretically hiding, so Shor does **not** break Groth16 seal privacy). **No shipped, installed, or planned product uses it**; `zkvm-block/`, `zkvm-model/`, and the September 2026 Tech Week demo are legacy/dormant artifacts.
- **Lattice line (`zkmatrix-rs/src/ring/`, Route R MSIS/MLWE):** Research prototype, superseded by `hashline`, **not in production**. Its Module-SIS/Module-LWE core is post-quantum class (120.3–134.7 bits quantum `core-SVP` on frozen shapes); note three standalone non-lattice comparison binaries in the same crate use BLS12-381 (Shor-broken) and are unused by Route R.

---

## Summary Risk Matrix (Soundness vs. Privacy / HNDL)

Why we separate **soundness** from **privacy (hiding / zero knowledge)**: **harvest-now-decrypt-later (HNDL)** threatens the confidentiality of published proofs and intercepted traffic **retroactively forever**, whereas **soundness / signature forgery** only matters once a cryptographically relevant quantum computer (CRQC) exists before verification or token/manifest acceptance.

| Surface | Primitive(s) | Quantum Threat | **Soundness / Integrity** | **Privacy / HNDL** | Shipped / Planned? |
|---|---|---|---|---|---|
| **Installed ZKP (`hashline`):** Merkle, column digests, leaf salts, Fiat–Shamir, `ZkRng` | BLAKE3-256 (unkeyed, keyed D19, `derive_key`, XOF), 256-bit OS seed (`/dev/urandom`), 256-bit salts | Grover / BHT (no Shor) | **~49 bits PQ** on FS luck ($t^2 \cdot 2^{-97.78}$); Merkle collision $t^3/2^{256}$ non-limiting ($\le 2^{-64}$ at $t=2^{64}$) | **~128 bits PQ** (HNDL-safe for published receipts; symmetric hiding + exact masked sumcheck) | **SHIPPED (dev)** (`apps/proven-media/`, W16R2, J/J31) |
| **Installed ZKP (`hashline`):** Model/table/calibration digests | SHA-256 (`sha2` + Arm `vsha256*`) fed into BLAKE3 `TrainedModelStatement::identity` | Grover / BHT (no Shor) | **~85 bits PQ** collision ($2^{256/3}$) / **~128 bits PQ** preimage | Public weights/tables only (no secret data) | **SHIPPED (dev)** |
| **Installed ZKP (`hashline`):** Field, RS codes, Sumcheck, LogUp, Zero-check | Goldilocks `Fp` ($p=2^{64}-2^{32}+1$), `Fp2` ($u^2=7$, $|F|\approx 2^{128}$), RS coset codes, CFS/Libra masking | No Shor; algebraic error $\varepsilon$ enters QROM as $t^2 \varepsilon$ | **Bottleneck for $\ge 100$-bit PQ** (LogUp/sumcheck over `Fp2` caps classical $\varepsilon$ near $2^{-100}\text{–}2^{-125}$) | **Information-theoretic** (exact masking + `q_pad = Q` pads) | **SHIPPED (dev)** |
| **D63 Lean Formal Proofs** | Classical ROM (`PMF.uniformOfFintype (Q → D)`), classical query trees (`OC`), ideal coins | Model gap (classical ROM $\neq$ QROM) | **Classical ROM only** — no QROM theorem yet | **Classical ROM only** | **ACTIVE** (`formal/`) |
| **App (`apps/proven-media/`):** Manifest signing | **Ed25519** (`cryptography==43.0.3`) | **Shor (TOTAL BREAK)** | **Broken** at CRQC time (forged manifests) | N/A (public manifest metadata) | **SHIPPED (dev)**; KMS/HSM planned |
| **App (`apps/proven-media/`):** Optional testnet anchor | **ECDSA secp256k1** (`eth-account==0.13.7`) + Keccak-256 | **Shor (TOTAL BREAK)** on ECDSA | **Broken** at CRQC time (forged anchor txs) | N/A (only hashes on-chain) | **OPTIONAL (testnet)**; mainnet planned |
| **App (`apps/proven-media/`):** Auth, salts, CAS, commitments | SHA-256 (salted content, CAS, auth hashes), `HMAC-SHA256` (`app.key`), 256-bit `secrets` tokens | Grover / BHT (no Shor) | **~85–128 bits PQ** | **~128 bits PQ** (HNDL-safe for salted content commitments & `salt_enc`; note `app.sqlite3` & `*.dec` unencrypted at rest) | **SHIPPED (dev)** |
| **Opt-in Weight Storage (`hashline`)** | `XChaCha20-Poly1305` + 256-bit key + BLAKE3 AAD (`stable-weight-storage`, OFF by default) | Grover (no Shor) | **~128 bits PQ** (Poly1305 + 256-bit key) | **~128 bits PQ** (HNDL-safe) | **OPT-IN (OFF)** (future P3) |
| **Transport & Service Layer (planned)** | **TLS/HTTPS & mTLS**, OIDC JWTs, KMS/HSM signing, `cosign`/SSH, **AES-256-GCM** envelope encryption, optional TEE attestation/KEM | **Shor** on ECDHE/X25519, RSA/ECDSA certs, OIDC, cosign, TEE KEM; **Grover** on AES-256-GCM / API keys | **Classical signatures & OIDC broken** at CRQC time | **HNDL RISK on classical TLS/mTLS & TEE KEM** (hosted plaintext in transit); **AES-256-GCM at rest is HNDL-safe (~128-bit PQ)** if KEK wrapping is symmetric | **PLANNED** (`ZK60_PROVING_SERVICE_SPEC.md`, private service design) |
| **Legacy zkVM Route (RISC Zero)** | BabyBear STARK + Poseidon2 + **Groth16 over BN254** + SHA-256 journal | **Shor (TOTAL BREAK)** on BN254 Groth16 | **Totally broken** (BN254 DL/pairing + D4 trusted setup) | **Groth16 seal is perfectly hiding** (information-theoretic); SHA-256 salted journal ~128-bit PQ | **LEGACY / DORMANT** (zero products) |
| **Research Lattice Line (`zkmatrix-rs`)** | Route R: $R_q = \mathbb{Z}_q[X]/(X^{128}+1)$, MSIS/MLWE, BDLOP/Ajtai, SHA-256 FS *(plus 3 standalone BLS12-381 benchmark bins)* | Quantum sieving ($0.257 b$) on Route R; **Shor** on standalone BLS12-381 bins | **120.3–134.7 bits PQ** (`core-SVP`, 3/5 frozen shapes $< 128$ PQ) + FS QROM loss | **~156–179 bits PQ** (MLWE hiding + Gaussian/OTP masks) | **SUPERSEDED / NOT IN PRODUCTION** |

---

## Section 1: Installed Hash Line (`ops/zkp-mvp/gpu-metal/`)

Active crates: `ops/zkp-mvp/gpu-metal/{zkp-core,wide,multiproof,hashline}`. Covers the installed W16R2 Shieldstral-1.0-3B classifier app, the J / J31 joint-boundary small receipts, the 8B development paths, and the standalone CPU verifier.

### 1.1 Hash Functions & Symmetric Primitives

1. **BLAKE3-256 (`blake3 = "1.8"`):**
   - Dependencies: `ops/zkp-mvp/gpu-metal/zkp-core/Cargo.toml:9`, `ops/zkp-mvp/gpu-metal/hashline/Cargo.toml:34`.
   - **Unkeyed mode (`Hasher::new()` / `blake3::hash`):** Legacy Merkle nodes/leaves/columns/transcript (`zkp-core/src/hashtag.rs:154-159`, `zkp-core/src/merkle.rs:14-19`, `zkp-core/src/pcs.rs:157-163,190,711-716`, `zkp-core/src/transcript.rs:29-34`, `hashline/src/zk.rs:1284-1287`); statement/profile/table/block digests (`hashline/src/private_block/trained_statement.rs:970-975`, `hashline/src/private_block.rs:1056-1098,1221-1247`, `hashline/src/private_block/token_io/classify.rs:859-896,1244-1254,1302-1309,1715-1732`, `hashline/src/private_block/token_io.rs:642-680`, `hashline/src/private_block/joint_boundary.rs:146-168`).
   - **Keyed mode (`Hasher::new_keyed(&[u8; 32])`):** All D19 tagged-profile hashing (`zkp-core/src/hashtag.rs:154-159`) and `ZkRng::from_os` key derivation (`zkp-core/src/rng.rs:304-310`).
   - **Key derivation (`blake3::derive_key`):** Derives the 4 fixed public 32-byte domain keys per profile string in `HashTag::for_profile` (`zkp-core/src/hashtag.rs:92-101`).
   - **XOF (`finalize_xof().fill(out)`):** Counter-mode CSPRNG block stream in `ZkRng` (`zkp-core/src/rng.rs:25-30`, plus opt-in bit-exact aarch64 NEON 8-lane compression `HL_RNG_XOF=lanes8`, default off, `rng.rs:59-100,120-275`).
   - **`blake3::hazmat` parallel subtree hashing (bit-exact):** `par_absorb` (`HL_TRANSCRIPT_PAR=1`, default off, `zkp-core/src/transcript.rs:63-66,206-295`) and `BlockPublic::digest` / `a21_tree_digest` (`hashline/src/private_block.rs:1097-1247`).
   - **GPU Metal BLAKE3 kernels (unkeyed & `KEYED_HASH`):** Column hashing and device Fiat–Shamir sumcheck transcript (`hashline/src/gpu/metal_kernels.metal:1278,1371-1372,1404-1405,1441-1491`).
   - *Quantum impact:* No Shor vulnerability. Generic preimage/key-recovery reduced by Grover to ~128 bits; generic collision reduced by BHT to ~85 bits ($2^{256/3}$); see §5 for the CMS19 QROM bound ($O(t^2 \varepsilon + t^3 / 2^{256})$).

2. **SHA-256 (`sha2 = "0.10"` + aarch64 `vsha256*` hardware path):**
   - Dependencies: `ops/zkp-mvp/gpu-metal/zkp-core/Cargo.toml:11`, `ops/zkp-mvp/gpu-metal/hashline/Cargo.toml:36`. Hardware wrapper (`a21_sha::sha256`, default on via `HL_A21_SHA=1`): `hashline/src/private_block/run_sink.rs:90-170`.
   - **Exact scope:** SHA-256 is **never** used in Merkle trees, column digests, leaf salting, Fiat–Shamir transcript absorb/squeeze, or `ZkRng`. It **does** enter the statement/transcript binding chain indirectly via `TrainedModelStatement` (`ModelSource::{weights_sha256, config_sha256}` & `shards_digest` at `trained_statement.rs:82-83,99-104`; `IntegerCalibration` hashes at `:235-241`; `LayerRecord::{word_sha256, table_sha256, manifest_sha256}` via `a21_sha::sha256` at `:499-501,580-615`), which are encoded and BLAKE3-hashed into `TrainedModelStatement::identity()` (`:970-975`) and absorbed into the run transcript's `"calibration"` slot (`classify.rs:1726-1732`, `trained_statement.rs:26-29`). Also used for checkpoint/tied-table/manifest pinning (`tied_tables.rs:9,48`, `tied_tables/derive.rs:88-97,131`, `classify_tied.rs:63,72`, `token_io/load.rs:52-54,117-147`) and frozen public lookup-table spec digests (`zkp-core/src/tables.rs:27,134-136`, `hashline/src/tables_attn.rs:37,125,166`, `hashline/src/silu.rs:9,40`).
   - *Quantum impact:* No Shor vulnerability; ~128-bit quantum preimage / ~85-bit quantum collision on public model/table artifacts only (no secret inputs).

3. **Explicitly absent in `ops/zkp-mvp/gpu-metal/{zkp-core,wide,multiproof,hashline}/src`:**
   - Zero occurrences of SHA-512, SHA-384, Keccak, Poseidon, Rescue, SipHash, BLAKE2, HMAC, AES, RSA, ECDSA, Ed25519, X25519, or pairings.
   - One opt-in host-only AEAD (`XChaCha20Poly1305` + `zeroize` + BLAKE3 AAD) exists behind Cargo feature `stable-weight-storage` (**OFF by default**, `hashline/Cargo.toml:17-18,37-41`, `hashline/src/stable_weight_material.rs:18,333-338,394-395`) for future P3 weight registration storage; unused on all P1 paths.

### 1.2 Merkle Commitment & Salts

- **Tree structure:** Binary Merkle tree (arity 2), `Digest = [u8; 32]` (`zkp-core/src/merkle.rs:6`), power-of-two leaves $N = 2^{\text{log\_cols}} \cdot \text{inv\_rate}$ (or $2^{\text{code\_log}}$ in `wide/`), depth $h = \log_2 N$ (`merkle.rs:49-81`, `pcs.rs:1272`).
- **Salts:** **32 bytes (256 bits)** per encoded column (`salts: Vec<[u8; 32]>`; `zkp-core/src/pcs.rs:630,759,806`, `hashline/src/zk.rs:708,782,831`, `wide/row_fold/native.rs:380-382,613,702,798`).
- **3-level hashing:**
  1. Column digest: $c_j = H_{\text{col}}(\text{le64}(\text{col}[0]) \Vert \dots \Vert \text{le64}(\text{col}[r-1]))$ (`pcs.rs:167-172,200-236`, `zk.rs:1292-1297`, `wide/row_fold/native.rs:695,810-816`, `multiproof/src/lib.rs:99-102`).
  2. Salted leaf: $l_j = H_{\text{leaf}}(c_j \Vert \text{salt}_j)$ (64 B; `pcs.rs:725-730,821`, `zk.rs:843,873,1268`, `wide/row_fold/native.rs:707,817`, `multiproof/src/lib.rs:103-107`).
  3. Inner node: $p = H_{\text{node}}(\text{left} \Vert \text{right})$ (64 B; `merkle.rs:27-32,67-81,120-127`, `multiproof/src/lib.rs:139-143`).
- **D19a/D19b Keyed-Mode Domain Separation (`HashTag`):** Opaque `HashTag` (`zkp-core/src/hashtag.rs:47-53,92-101`) derives 4 fixed public 32-byte keys from the verifier-trusted profile string using `CTX_TRANSCRIPT`, `CTX_COLUMN`, `CTX_LEAF`, `CTX_NODE`. In `wide/row_fold/native.rs:32,335-359`, 7 role-separated `HashTag`s isolate `source-a`, `source-h`, `source-joint-classifier-boundary`, `switch-w2`, `switch-w3`, `switch-w4`, and `switch-base-mask`.
- **Path-depth binding:** Enforced (`path.len() == depth`) in `verify_zk_tagged` (`pcs.rs:1272-1277`), `mask_verify_tagged` (`zk.rs:1267`), `wide/row_fold/native.rs:805`, and `multiproof/src/lib.rs:113-159`. (Legacy untagged `verify_zk` at `pcs.rs:1159` and `MerkleTree::verify_path` at `merkle.rs:102-109` omit this check — D63 finding F9.)
- *Quantum impact:* **Binding (soundness):** CMS19 collision term $t^3 / 2^{256} \le 2^{-64}$ even at $t = 2^{64}$ (not the bottleneck). **Hiding (privacy / HNDL):** 256-bit independent per-column salts yield ~128-bit quantum hiding against Grover preimage/distinguishing attacks on unopened leaves.

### 1.3 Field, Reed–Solomon Proximity & Opening Queries

- **Base field `Fp`:** Goldilocks prime $p = 2^{64} - 2^{32} + 1$, `GENERATOR = 7`, `TWO_ADICITY = 32` (`zkp-core/src/field.rs:10-29`).
- **Extension field `Fp2`:** $\mathbb{F}_p[u]/(u^2 - 7)$, `NONRESIDUE = 7`, $|F| = p^2 \approx 2^{128}$ (`zkp-core/src/field.rs:15,136-209`).
- **ZK RS coset encoding:** Message polynomial $f_{\text{data}}$ ($\deg < n$) plus $(x^n - 1) g_{\text{pad}}(x)$ ($\deg < q_{\text{pad}} = Q$) evaluated on coset $7 \cdot G_N$ (no systematic positions; `pcs.rs:588-615,676-708`, `wide/row_fold/native.rs:617-645,687`).

| Profile / Commitment | `log_cols` / `width_log` | `inv_rate` / `code_log` | Opened cols $Q$ | Pads/row $q_{\text{pad}}$ | Decoding Regime & Notes | Citations |
|---|---|---|---|---|---|---|
| **R13 / W16 / 8B trained (`A`, `H`, boundaries)** | `14` (T128), `15` (T256), `16` (T512) | `inv_rate = 4` ($N = 4n$) | `256` | `256` | GeneralCode $\delta/3$; 1 `prox_vec` + 2 prox mask rows | `shape.rs:227-232,262-267,627,727,1123`; `layout.rs:1341-1353`; `pcs.rs:985` |
| **W16R2 (installed classifier app & 8B)** | `14` | `inv_rate = 2` ($N = 2^{15}$) | `280` | `280` | UniqueDecoding $\delta/2$ (D59 / BCIKS20 Thm 3.1): $2^{-113.93}$/opening | `shape.rs:301-303,324-348,1114-1121` |
| **Mask commitment `M` (all profiles)** | `9` ($m = 512$, $\deg < 1024$) | `code_log = 12` ($N = 4096$, rate 1/4) | `256` | `256` | `2*n_slots + 4` rows; GeneralCode $\delta/3$ ($2^{-106.25}$) | `zk.rs:690-692,751-786`; `token_io.rs:295-297`; `layout.rs:1125` |
| **Classifier / Token stages (`IN-C`, `OUT-C`)** | `12` ($n = 4096$) | `inv_rate = 4` ($N = 2^{14}$) | `256` | `256` | GeneralCode $\delta/3$ ($2^{-103.69}$/opening) | `token_io.rs:191,203-205,256-267` |
| **External token endpoint (`Tier::R1_MVP`)** | `8` ($n = 256$) | `inv_rate = 8` ($N = 2048$) | `256` | `256` | `data + 5` rows; GeneralCode $\delta/3$ ($2^{-106.25}$) | `token_io.rs:191,205`; `endpoint_g.rs:188,273-282` |
| **W16B6B block compact tower (v1/v2)** | `A/H: 20`, `W2: 15`, `W3: 10`, `W4: 11` | `A/H: 21`, `W2: 20/18`, `W3: 15`, `W4: 16` | `A/H: 275`, `W2: 120/138`, `W3: 120`, `W4: 120` | `= Q` per rung | UniqueDecoding $\delta/2$ + `BaseMask` at `W4` | `block_compact.rs:66-76,92-107`; `wide/row_fold/native.rs:466-473` |
| **J (Shield-3B, 26 blks) & J31 (8B, 32 blks)** | `J: 19`, `W2: 14`, `W3: 10`, `W4: 11` | `J: 20`, `W2: 18`, `W3: 14`, `W4: 15` | `J: 275`, `W2..W4: 120` | `= Q` per rung | Joint boundary error $2^{-104.75}$ (`classify_joint.rs:92`), whole-run floor = 97 bits (`:69`) | `joint_boundary.rs:10-33,51-79,556-568,773-777`; `classify_joint.rs:85-90` |

### 1.4 Sumcheck, LogUp, Zero-Check, and Absence of Grinding

- **Block sumchecks / zero-checks:** 23 slots per block (`N_SLOTS = 23`, or 24 on DD profiles with `SC_DD`; `layout.rs:976,1000-1038`), base degrees 2–4 (up to 5 with pad support indicators; +1 for bilinear `SC_SCORE`/`SC_PV`; `shape.rs:2692-2765`). Endpoint stages: `stage_in_c` has 4 slots (degrees 3,4,4,2; `stage_in_c.rs:48-51`), `stage_out_c` has 8 slots (degrees 2,4,3,2,4,5,3,2; `stage_out_c.rs:78-86`).
- **Masking:** CFS/Libra masking (`CfsMask`, $n_{\text{vars}} \cdot d + 2$ `Fp2` coeffs; `zkp-core/src/sumcheck.rs:194-280`) + trailing extension rounds (`ext = 1` or `2`; `sumcheck.rs:301-319`, `shape.rs:2737`), folded into mask commitment `M` with $\theta^{i+1}$ (`zk.rs:878-914,1097-1282`). Wide / J / J31 row-fold towers use 3 quadratic sumcheck rungs (`fold_rounds = [5, 6, 5]`; `joint_boundary.rs:19,564`) blinded by $U(x)$ (`wide/row_fold.rs:468-520`) and closed at `W4` against fresh `BaseMask` (`wide/row_fold/native/tower.rs:340-491`).
- **LogUp:** Committed multiplicity histograms in `A`, rational helpers in `H` (zero denominator triggers terminal refusal; `protocol.rs:1207-1229`), checked via `SC_TAB` + single value-0 sum claim masked by `SC_ZS` (`layout.rs:24,115,152-153,1033-1034`). Classical error per block is $(N + 3R - 1)/p^2$ (or R13 degree-2 $(N + 4 T_d - 1)/p^2$; `token_io/run.rs:188-202`).
- **Fiat–Shamir grinding / PoW:** **NONE.** Zero PoW / leading-zero-bit search exists anywhere in `zkp-core`, `wide`, `multiproof`, or `hashline` (`ZK60_LEAN_PRODUCTION_STATEMENTS.md:118` mentions grinding only as a future hypothetical).

### 1.5 Fiat–Shamir Transcript & `ZkRng`

- **`Transcript` (`zkp-core/src/transcript.rs:17-167`):**
  - Init: `BLAKE3_unkeyed(b"hashline-v1/" || domain)` (legacy) or `BLAKE3_keyed(key, b"hashline-v1/" || domain)` (D19 tagged; `:29-45`).
  - Absorb: `state = H_key(state || le64(label.len()) || label || le64(data.len()) || data)` (`:59-75`), little-endian encoding for `Fp` (8 B) and `Fp2` (16 B) (`field.rs:93-95,198-208`).
  - Squeeze: `out = H_key(state || b"squeeze" || le64(counter)); counter += 1; state = out` (`:120-130`, `u64` counter). Challenges: `challenge_fp` / `challenge_fp2` via 128-bit LE reduction mod $p$ (bias $2^{-64}$; `:132-148`); `challenge_indices` via 4 LE `u64` words masked by `bound - 1`, uniform with replacement (`:154-167`).
- **`ZkRng` (`zkp-core/src/rng.rs:9-36,289-416`):**
  - Production seeding (`ZkRng::from_os(domain)`, `:289-310`): reads exactly **32 bytes (256 bits)** from `/dev/urandom` via `read_exact` (fails closed on non-Unix or read error; does not use `getrandom` crate), derives `key = BLAKE3_keyed(entropy, b"hashline-zk-os-rng/v1/" || domain)`. Non-`Clone`/`Copy` (`:34-36`).
  - Stream: counter-mode `BLAKE3_unkeyed(key || le64(counter)).finalize_xof().fill(buf)` in 8,192-byte blocks (`:25-30`). Regular PCS uses 128-bit reduction mod $p$ (`:327-344`, D9 accepted bias); `wide/` `Coins` uses unbiased rejection sampling (`word < P`; `wide/row_fold/native.rs:363-383`).
  - Production callers all use `from_os` (`private_block/run.rs:1315`, `token_io/run.rs:953`, `classify_run.rs:570`, `run_fork.rs:2020,2238` spawning $L+1$ independent OS-seeded RNGs, `endpoint_g.rs:269`, `boundary.rs:448`, `joint_boundary.rs:611,642`, `block_compact.rs:129,183`). Deterministic `ZkRng::new(seed, domain)` (`rng.rs:279-285`) is confined to tests and legacy FFN CLI `--seed` (`zk.rs:634-656`).

### 1.6 Rust Security Floor & D63 Lean Formal Statements

- **Rust security-floor enforcement:** Whole-run union bound (`WholeRun::floor_bits = (-total_log2).floor() as u32`; `token_io/run.rs:106-161,205-245`, `classify.rs:1387-1421`, `classify_joint.rs:8,36-76,92`, `run_fork.rs:833-879`). Verifier policy enforces `--min-bits = 95` **before reading any segment** (`token_io/run.rs:276-278,1051-1056`, `classify_run.rs:972-973`, `classify_cli.rs:1204,1218-1226`, `classify_serve.rs:701-708,778`).
- **D63 Lean idealisations (`formal/ZK60Formal/Statements.lean`):**
  - **Classical ROM only (NOT QROM):** `Statements.lean:32-37,49-90,151-152` models the hash as a single uniform random function `H : Q → D` queried by classical deterministic trees `OC (I O α)`. `SoundRO.lean:5-27,160-165` and `ZK60_LEAN_PRODUCTION_STATEMENTS.md:194` explicitly state BLAKE3 is idealized as a classical random oracle. `SoundOpeningRO.lean:5-13` models interactive opening soundness without Fiat–Shamir.
  - **Ideal uniform coins (NOT CSPRNG):** `Statements.lean:154-156,224-232,261-267,339-346` draws uniform `Coins` via `PMF.uniformOfFintype`; `ZK60_LEAN_PRODUCTION_STATEMENTS.md:193` records CSPRNG→uniform as an explicit assumption.
  - **Targets (`Statements.lean:285-358`):** $\varepsilon_c = 2^{-40}$, $\varepsilon_s(q) = q \cdot 2^{-100} + 2^{-100}$, $\varepsilon_{\text{zk}}(q, R) = q \cdot 2^{-128} + R \cdot 2^{-120}$ for $q, R \le 2^{64}$, proved on Lean's 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Section 2: The zkVM Route (RISC Zero / Groth16 over BN254)

### 2.1 Definitive Status: Legacy / Dormant — ZERO Production Use

**No shipped, installed, or planned product uses the zkVM route or Groth16 receipts.**
- `apps/proven-media/` contains **zero code or config references** to RISC Zero, Groth16, BN254, or zkVM (`apps/proven-media/deploy.json:27-260`, `proven_media/provers.py:11-18`, `shieldstral_prover.py:39`, `shieldstral_fast_prover.py:1-15`).
- `docs/zkmatrix-poc/MVP_STATUS.md:3-162,3602-3607` refers to it in the past tense as *"the old zkVM line in September"* (`D4` trusted setup accepted *"for the old zkVM line only"*).
- `docs/zkmatrix-poc/WORK_ORDER.md:10-58` and `ZK60_PROVING_SERVICE_SPEC.md:233-234` list zero active or planned zkVM/Groth16 work (an optional Groth16 wrap is explicitly deferred past S6 at `ZK60_PROVING_SERVICE_SPEC.md:448-461`).
- `ZK60_DECISIONS.md:188-191` (`D2`) explicitly ruled out zkVM as the product prover ($\sim 10^{13}$ cycles for 8B). Last git activity on `zkvm-block/`, `zkvm-model/`, `zkvm-native-tools/` was 2026-09-18 (`db021baf3`, snapshotted 2026-10-16); the only UI touching Groth16 is the legacy Sep 2026 Tech Week demo (`scripts/zk60_techweek_demo.py:28-38,144-185`, `web/techweek/index.html:28-35`).

### 2.2 Primitives on the Legacy zkVM Path

- **Inner STARK (RISC Zero v3):** `risc0-zkvm = "=3.0.6"`, `risc0-zkp = "3.0.5"`, `risc0-circuit-rv32im = "4.0.5"`, `risc0-circuit-recursion = "4.0.5"` (`zkvm-block/host/Cargo.toml:11`, `zkvm-block/Cargo.lock:2059-2076,2152-2215`). BabyBear field ($p = 2^{31}-2^{27}+1$) with degree-4 extension ($\sim 124$ bits), FRI 50 queries, rate 1/4, `SEGMENT_LIMIT_PO2 = 18` (`zkvm-block/host/src/main.rs:21,153`, `zkvm-block/security/src/main.rs:3-29`, `results/zk60_loop_20260918/risc0-security.json:33-52,82-109`): 98.64 / 99.76 conjectured classical bits (45.30 / 46.02 proven list-decoding bits; D3 deviation). Uses **Poseidon2** over BabyBear (248-bit state $\Rightarrow \le 124$-bit classical / $\le 83$-bit quantum collision) and **`identity_p254`** (Poseidon over BN254 scalar field) for recursion (`zkvm-block/wrap/src/main.rs:136-140`, `zkvm-model/wrap/src/main.rs:171-175`); `Cargo.lock` also links `sha2 0.10.9`, `blake2 0.10.6`, and `risc0-circuit-keccak 4.0.6`. Inner STARK ZK is **not** relied upon (`ZK60_DECISIONS.md:313-314`, `ZK60_ZKVM_SOURCE_REVIEW.md:41-45,177-181`).
- **Outer SNARK Wrapper — Groth16 over BN254 (`alt_bn128`):** `risc0-groth16 = "=3.0.5"` + `ark-bn254 0.5.0` / `ark-groth16 0.5.0` (`zkvm-block/wrap/Cargo.toml:10-12`, `zkvm-block/Cargo.lock:59-182,2104-2128`, `zkvm-block/wrap/src/main.rs:48-58,144-181`); native Go/Circom prover (`gnark v0.12.0-risczero.0` + `gnark-crypto v0.15.0` BN254) using `crypto/rand.Reader` for two blinding scalars $r, s$ (`ZK60_ZKVM_SOURCE_REVIEW.md:20-39,77-94`). Relies on the RISC Zero `2024-05-17.1` trusted setup ceremony (D4, `ZK60_DECISIONS.md:254-307`, `zkvm-native-tools/src/lib.rs:22-68`).
  - **Quantum soundness:** **TOTALLY BROKEN by Shor's algorithm** (BN254 discrete log / bilinear pairing; ~100 bits classical after exTNFS, `ZK60_DECISIONS.md:206`).
  - **Quantum privacy (HNDL):** **PERFECT (information-theoretic) zero knowledge** per Groth 2016 Theorem 3 given a well-formed CRS and fresh uniform $r, s$ (`ZK60_ZKVM_SOURCE_REVIEW.md:29-39,86-94`, `ZK60_DECISIONS.md:274-276`). Neither Shor's algorithm nor CRS trapdoor compromise breaks Groth16 seal hiding.
- **Fixed 144-byte SHA-256 Journal & Host Entropy (D7):** `sha2 = "=0.10.9"` for `model_digest` and salted `endpoint` commitments with 32-byte `/dev/urandom` salts (`zkvm-block/statement/src/lib.rs:5-78`, `zkvm-model/statement/src/lib.rs:8-104`, `zkvm-block/host/src/main.rs:90-91,211-262`; `ZK60_DECISIONS.md:348-382`). PQ-resistant (~128-bit quantum preimage/hiding via Grover, assuming 32-byte salt secrecy).

---

## Section 3: Cryptography Outside the ZKP on the Product Path

### 3.1 Installed Reference App (`apps/proven-media/`)

Dependencies: `apps/proven-media/requirements.txt:1-9` (`cryptography==43.0.3` for Ed25519; `httpx`/`certifi` for tests), `requirements-testnet.txt:2` (`eth-account==0.13.7` optional testnet).

1. **Shor-broken (live today):**
   - **Ed25519 item ProofManifest signatures (`zk60.manifest/1`):** `Ed25519PrivateKey`/`Ed25519PublicKey` over canonical JSON excluding `"signature"`, `key_id` = first 16 hex chars of `SHA-256(pubkey)`, dev key stored raw 32 bytes unencrypted (`0600`) at `$PM_PRIVATE_DIR/publisher-dev-ed25519.key` (`apps/proven-media/proven_media/config.py:102`, `manifest.py:22-69,139-160`, `app.py:91,344-356,367-370,605-612`, `tools/verify_manifest.py:50-59,101-128`). Browser delegates verification to `POST /api/posts/{pid}/verify-manifest` (`static/app.js:732-741`). *Impact:* Shor breaks manifest unforgeability at CRQC time (integrity/authenticity, **not** HNDL privacy; ZKP receipts themselves are unsigned and verified directly against pinned model/policy digests).
   - **ECDSA over secp256k1 (optional Base Sepolia testnet anchor, `PM_PUBLISHER=base-sepolia`):** EIP-1559 tx signing via `eth-account==0.13.7` + `eth_utils.keccak` (`proven_media/base_sepolia.py:27-32,53,56-86,146,172-203,228`, `sepolia_bridge.py:84-104`, `tools/sepolia_setup.py:72-84,104-108`, `contracts/ProvenMediaAnchor.sol:5-20`). Throwaway key stored plaintext JSON (`0600`). *Impact:* Shor breaks anchor tx authentication at CRQC time (**not** HNDL privacy; contract emits only digests).
   - **Classical TLS/HTTPS on outbound testnet RPC:** Enforces `https://` via stdlib `urllib.request.urlopen` / system OpenSSL (`base_sepolia.py:94-96,108-115`). Local HTTP server (`serve.py:32-39`) binds plain HTTP on `127.0.0.1:8765` with remote HTTPS delegated to an external proxy (`apps/proven-media/README.md:440-441`). Fast-service IPC uses local Unix files (`0700`/`0600` + `flock`) and stdio pipes (`proven_media/fast_service.py:33-60,142-156`, `tools/fast_service.py:60-61,108-109,340-342`).
2. **Grover-halved only (symmetric / hash, ~128-bit PQ confidentiality & preimage, ~85-bit PQ collision):**
   - **ZKP receipts, statements, policies, CAS store, Merkle anchor & local chain:** **Unsigned** — SHA-256 digests only (`ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify_cli.rs:427`, `trained_block.rs:5100`, `ZK60_DECISIONS.md:1044`, `apps/proven-media/proven_media/publisher.py:48-55,131-180,255-263,366-392,406-425,497-513`, `config.py:40,83-93`, `tar_download.py:24-26,74-81`, `w16r2_public_verifier.py:18,150-171`).
   - **Salted content commitments:** Text `SHA-256("zk60/proven-media/content/v1" || salt_32 || u64-be(len) || utf8)` (`publisher.py:53,120-124`, `app.py:565-569`, `tools/verify_publication.py:116-119`, WebCrypto `static/app.js:536-544`) and image `SHA-256("zk60/proven-media/image/pm-img-area-v1" || salt_32 || u64-be(len) || rgb8)` (`items.py:30,112-117`, `app.py:479`). *Note:* Not yet bound inside the ZKP (`apps/proven-media/DESIGN.md:367-368,384`).
   - **Symmetric key `app.key` (32 B random, `0600`), salt masking & D45 screening (`records.py:80-87,245-280`, `store.py:94,121,146`, `post_lifecycle.py:157-190`):** Per-post 32-byte salt masked by XOR with `HMAC-SHA256(app.key, "pm-salt-v1|" || post_id)` (note: unauthenticated XOR pad, not AEAD; `app.sqlite3`, `content.ids`, and `input.dec` are unencrypted at rest, protected only by POSIX `0700`/`0600` modes and volatile-path refusal at `storage_policy.py:14-62`). D45 duplicate screening uses `HMAC-SHA256(app.key, "pm-screening-item-v1|" || canonical([kind, identity]))`.
   - **Author auth, sessions & CSRF (`auth.py:18-19,29-30,50-61,75-110`, `app.py:121-198,430`, `tools/create_author.py:27-33`):** 256-bit OS-random bearer access keys, session cookies (`pm_session`, 12 h TTL, `HttpOnly`, `SameSite=Strict`), and CSRF tokens (`secrets.token_urlsafe(32)`), stored as unsalted SHA-256 digests in `auth.sqlite3` (`0600`). Post IDs are 128-bit random identifiers (`app.py:430`, non-secret).
3. **Explicitly absent in `apps/proven-media/`:** RSA, X25519, HPKE, AES, JWT, Argon2/bcrypt/scrypt/PBKDF2, SHA-512, built-in TLS termination/X.509 certs, and BLAKE3 MAC.

### 3.2 Clarification of `"owner-private keys, salts and openings"` (`CLAUDE.md:38`)

There are **NO input-owner asymmetric or symmetric cryptographic keys** in either the ZKP CLI or `apps/proven-media/`.
- The ZKP prover writes raw PCS `Decommitment` structs (`data: Vec<Fp>`, `pads: Vec<Fp>`, `salts: Vec<[u8; 32]>`; magic `HLPTKDC1`, `0600`) to `input.dec` / `output.dec`, verified by `owner_rebuild_root` via public profile-keyed BLAKE3 (`ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io.rs:1595-1703`, `token_io/cli.rs:425-520`).
- `CLAUDE.md:38` refers to the local private directory `~/zk60-owner-private/` (`ZK60_MAC_BRINGUP_20261031.md:18-19,187`, `apps/proven-media/DESIGN.md:155-161`, `storage_policy.py:37-42`, `cli.rs:445,483-519`), which contains: `publisher-dev-ed25519.key` (dev manifest signing), `app.key` (symmetric `HMAC-SHA256` key), optional `testnet/throwaway.sepolia-key.json` (secp256k1), random bearer author access keys, `app.sqlite3`/`auth.sqlite3`, and per-run `input.dec`/`output.dec` PCS openings.

## Section 4: The Lattice Line (Brief — Research Only, Not in Production)

- **Status:** **Superseded research prototype, NOT in production.** `docs/zkmatrix-poc/U_PERF3_THROUGHPUT_MODEL.md:71-80` and `START_HERE.md:229-258,313-314` established it cannot reach 50 tokens/s on one GPU; `hashline` proved the same 12×512 statement 6.1× faster (`PROVING_CHANNEL_OPTIONS.md:159-176`); 8B was never run end-to-end; last commit to `zkmatrix-rs/` was 2026-09-02 (`3f68c8c63`); zero use in `apps/` or `WORK_ORDER.md`.
- **Route R primitives (`zkmatrix-rs/src/ring/`):** Cyclotomic ring $R_q = \mathbb{Z}_q[X]/(X^{128}+1)$ split into 8 CRT slots $K = \mathbb{F}_{q^{16}}$ ($q_{31} = 2^{31}-399$, fallback $q_{46} = 2^{46}-1103$; `zkmatrix-rs/src/ring/mod.rs:4-9,57-72`, `kfield.rs:1-8,35`). BDLOP/Ajtai commitments (`commit.rs:1-55`, `eval_proof.rs:16-33`, `two_tier.rs:1-60`), LaBRADOR/Greyhound-style batched opening recursion, masked GKR/LogUp (`gkr_masked.rs:1-36`, `lookup.rs:1-20`), quinary challenges ($5^{128} \approx 2^{297.2}$), discrete Gaussian rejection sampling (`sigma.rs:14-17`) + OTP pads, and **SHA-256** Fiat–Shamir (`zkmatrix-rs/Cargo.toml:30`, `ring/mod.rs:24,900-934`, `sumcheck.rs:30,40-106`; Python prototype `zk_lattice/sampling.py:5,21,68-75` uses **SHAKE-256**).
- **Quantum assessment:** Post-quantum class (no Shor break on Route R). Estimator (`docs/zkmatrix-poc/ESTIMATOR_NOTE.md:127-153,200-206`): MSIS binding is 136.7–153.0 classical / **120.3–134.7 quantum `core-SVP`** (3 of 5 frozen shapes dip below 128 quantum: 120.3, 125.9, 126.2); MLWE hiding is 177.8–203.2 classical (~156–179 quantum). Note: `zkmatrix-rs/Cargo.toml:25-28` also links **`blstrs`/`pairing` (BLS12-381 — Shor-broken)** solely for three standalone non-lattice comparison binaries (`src/bin/{curve_ipa,section3_kzg,structured_matrix}.rs`), unused by Route R.

---

## Section 5: Post-Quantum Security-Level Arithmetic & Upgrade Paths

*(Merged from Claude co-coordinator's QROM analysis, `RECOVERY_COORDINATION.md` 2026-12-04T02:36:53Z, cross-checked against the source inventory in §1.)*

### 5.1 QROM Theorem & Current `hashline` Numbers

- **Theorem used:** For the BCS transform of a public-coin IOP with round-by-round soundness error $\varepsilon$, a quantum prover making $t$ queries to a random oracle with $\lambda$-bit output succeeds with probability
  $$O\!\left(t^2 \cdot \varepsilon + \frac{t^3}{2^\lambda}\right)$$
  (Chiesa–Manohar–Spooner, TCC 2019, ePrint 2019/834; exact leading constants not yet checked against the full paper).
- **Soundness (current):**
  - Our D63 target is $\varepsilon_s(q) = q \cdot 2^{-\lambda_1} + 2^{-\lambda_0}$ with $\lambda_1, \lambda_0 \ge 100$ (`formal/ZK60Formal/Statements.lean:287`), and the current interactive union-bound count is $\varepsilon \approx 2^{-97.78}$ (8B T128, W16R2 $Q = 280$, D59; J classifier floor = 97 bits, `classify_joint.rs:69`).
  - **Classical:** A forger needs $\approx 2^{97.8}$ hash evaluations.
  - **Quantum:** $t^2 \cdot 2^{-97.78}$ reaches a constant at $t \approx 2^{48.9}$ — **about 49 bits of quantum soundness** (roughly half, from Grover search over Fiat–Shamir challenge luck).
  - **Merkle collision term:** With BLAKE3-256 ($\lambda = 256$), $t^3 / 2^{256}$ is $\le 2^{-64}$ even at $t = 2^{64}$ quantum queries, so **256-bit Merkle binding is NOT the limit**. (Likewise, SHA-256 model/table digests have $\sim 85$-bit BHT collision / $\sim 128$-bit preimage security, not the bottleneck.)
- **Privacy (zero knowledge & hiding — HNDL):**
  - Every `hashline` Merkle leaf uses an independent 256-bit salt from `ZkRng::from_os` (32-byte `/dev/urandom` seed into keyed BLAKE3 XOF; §1.2, §1.5), and the masked sumcheck plus `q_pad = Q` padding rows provide exact algebraic hiding (§1.3–1.4; D59).
  - Therefore, hiding of published `hashline` receipts rests **solely on 256-bit symmetric primitives**: Grover leaves **~128 bits of quantum security**, which **covers harvest-now-decrypt-later for published receipts** (confirmed by §1 & §3: no public-key encryption or asymmetric key material exists anywhere inside the ZKP receipt path; note that a formal privacy acceptance for W16R2/J and GPU proving is still owed classically per `MVP_STATUS.md:144-150`).
- **D63 Lean gap:**
  - All D63 Lean soundness and zero-knowledge proofs (`formal/ZK60Formal/Statements.lean`) are proved in the **classical** random-oracle model only. A formal post-quantum claim requires a QROM theorem; the round-by-round soundness modules of the D102 Lean library are the natural foundation for a CMS19-style QROM reduction.

### 5.2 What It Takes to Reach a Chosen Quantum Security Level

Because quantum soundness scales as $\approx \frac{1}{2} \lambda_1$ (for BCS without grinding), choosing a target post-quantum soundness level is a **product ruling for the console**:

| Target PQ Soundness | Required Classical Interactive $\lambda_1$ | Feasibility & Required Changes (Source-Checked) |
|---|---|---|
| **~49 bits PQ** *(current)* | ~97.8 bits | Already built (W16R2 $Q = 280$, J floor 97 bits). Classical only; below standard 64–128-bit PQ bars. |
| **~64 bits PQ** | $\approx 128$ bits per query | **Proximity / opened columns:** ESTIMATE ~30% more opened columns $Q$ and pads if proximity dominates (to be counted exactly per profile). **Algebraic bottleneck to check in `hashline`:** on `Fp2` ($|F| = p^2 \approx 2^{128}$), a single sumcheck round already costs $d / |F| \approx 2^{-125}$ and whole-run LogUp $(N + 3R - 1)/p^2$ is already $\sim 2^{-98}\text{–}2^{-100}$ (`token_io/run.rs:188-202`, `ZK60_DECISIONS.md` D27). Reaching whole-run $\lambda_1 \approx 128$ therefore **cannot** be done by raising $Q$ alone — it also requires either **LogUp/sumcheck challenge repetition** (2× independent `Fp2` challenges) or moving to a **larger extension field** (e.g., `Fp3` / `Fp4`, $|F| \approx 2^{192}\text{–}2^{256}$), or scoping the 128-bit bound carefully per round vs. whole-run under CMS19. |
| **~100 bits PQ** | $\approx 200$ bits per query | **Outgrows `Fp2` completely** ($d / |F| \approx 2^{-125}$ per sumcheck round). Requires a **larger extension field** (e.g., degree-4 extension `Fp4`, $|F| \approx 2^{256}$) for all sumcheck/LogUp/proximity challenges, plus substantially higher $Q$ (or higher-rate/FRI-style proximity), plus matching Lean formalization. *(Optional: Fiat–Shamir PoW grinding can trade prover hash work for bits classically, but Grover also halves grinding work.)* |

---

## Section 6: Concrete Action Plan (If Adopting Post-Quantum Requirements)

Ordered by urgency (HNDL first, then soundness/integrity, then formal proofs):

1. **Immediate (HNDL protection for any hosted / remote deployment):**
   - Enforce **hybrid post-quantum TLS 1.3 (`X25519MLKEM768`)** on all client-to-gateway HTTPS endpoints and intra-cluster mTLS before any private plaintext traverses a network (`ZK60_PROVING_SERVICE_SPEC.md:187,225`).
   - Keep at-rest envelope encryption strictly **symmetric 256-bit AEAD** (`AES-256-GCM` or `XChaCha20-Poly1305`) with symmetric KMS key wrapping; upgrade `apps/proven-media/proven_media/records.py:262-280` from unauthenticated HMAC-XOR to AEAD if private content is ever stored there.
   - If Phase 2b confidential VMs/enclaves are built, specify a **hybrid PQ KEM** (`ML-KEM-768/1024 + X25519`) for client-to-enclave content/opening encryption.
2. **Near-term (eliminate Shor-vulnerable signatures outside the ZKP):**
   - Replace or dual-sign **Ed25519** manifests (`apps/proven-media/proven_media/manifest.py` and planned KMS/HSM manifest signing) with **NIST ML-DSA (FIPS 204)** or **SLH-DSA (FIPS 205)** (or hybrid Ed25519 + ML-DSA).
   - Treat on-chain secp256k1 anchoring (`base_sepolia.py`, planned Base mainnet) as a timestamping convenience only — never as a post-quantum authenticity root unless the anchor chain itself adopts PQ accounts/signatures.
   - Ensure the legacy RISC Zero / Groth16 BN254 path (`zkvm-block/`, `zkvm-model/`) remains retired and never enters a product path (and drop any future plan for a Groth16 wrapper, `ZK60_PROVING_SERVICE_SPEC.md:448-461`).
3. **Medium-term (ZKP soundness tier & QROM formalization — requires console target choice):**
   - Console picks the target **quantum soundness level** (e.g., 64-bit PQ vs. 100-bit PQ vs. 128-bit PQ) and accepts the profile cost.
   - Perform an exact cost count (opened columns $Q$, pads, and `Fp2` repetition vs. `Fp3`/`Fp4` extension field) before changing any frozen profile.
   - Extend the D102 Lean library (`formal/`) with a **CMS19-style QROM reduction** from round-by-round soundness so D63 production statements cover quantum random-oracle adversaries as well as classical ones.
