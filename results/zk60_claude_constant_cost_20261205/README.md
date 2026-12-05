# Profile J: the constant term C of the run soundness bound, and the cost of option 2

Date 2026-12-05. Read-only analysis. No code, parameter or Lean file was changed, and nothing was built.
Files here: `constant_term.py` (exact rational arithmetic, `python3 -I constant_term.py`) and
`constant_term_output.txt` (its output). Every number below is from that script.

## 0. Short answer

* **C at J is about 2^-96.15, not 2^-97.** The largest term is **LogUp (Lk), 2^-96.54, which is 76% of C.**
  The earlier estimate left it out. The first rung is 2^-98.98 (the earlier rough figure was 2^-97.8), and M is
  2^-100.08 (this matches the earlier figure).
* **Option 2 as posed cannot work: raising query counts cannot bring C to 2^-100.** In every block tower rung,
  each round is charged its worst round type. That worst type is the fold line N/|K| (correlated agreement with N
  bad values, over K = Fp2, |K| = p^2 ≈ 2^128), not the column term. LogUp's charge (N_lk + 2M)/|K| does not
  depend on any query count either. The only term that queries can lower is M, and with M at its floor
  C is still **2^-96.25**.
* **What 2^-100 needs** (beyond query counts): the LogUp challenges (β, γ, α) **and** the tower's ε, fold and
  batching challenges must come from a field of about 2^256 (Fp4). After that, M becomes the dominant term, and
  the mask check count Q_M must go from 256 to **257 for ≤ 2^-100** (+21,424 B a run, +0.07%) or
  **261 for ≤ 2^-101** (+107,120 B, +0.34%). The field change is a protocol change and its cost is **not
  counted here**.
* **Free partial step:** a Lean re-proof that charges each round its own error instead of the window's maximum
  gives C = 2^-97.32. It changes no protocol bytes. It is not enough on its own.

## 1. The form of the bound and where C comes from

* Target: `εsTarget q = q·2^-100 + 2^-100` (`formal/ZK60Formal/Statements.lean:287`).
* The run endpoint's total, with every term named: `jcTot = εJ + εIn + εOut + Σ_{k<26}(εF + εL + εM + εSc + εRel
  + εLk) + Σ_k εIO` (`formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/Budget97.lean:63-66`). The kinds of a
  block root are M, Sc, Lk, IO and the nR relation layers (`.../JRunSoundClosure/WinF.lean:83-97`, `bkCap`).
* The verifier's charge is the sum, over the verifier's steps in each window, of that step's round error (`eR`,
  `vTotF`, `.../JRunSoundClosure/RunFS.lean:452-465`). So C = Σ over windows of (rounds × per-round error). A rung's
  per-round error is the **maximum** over its round types (`rungErr`, `formal/ZK60Formal/B6bFirstFS.lean:271-275`;
  `lbaseErr`, `.../JTowerSound/LaterBase.lean:149-151`).
* Field: p = 2^64 − 2^32 + 1 (`formal/ZK60Formal/CircuitField.lean:39`, Goldilocks), so K = Fp2 and
  |K| = p^2 = 2^128.000 (the task's "2^61 − 1?" is not correct). The bias is `fp2Bias = 1 + p/2^128`
  (`B6bFirstFS.lean:521`) and is negligible here. The digest space is 2^256 (`ExecTranscript.lean:45`), and
  `fibC = (2^128/p + 1)^2` (`ExecComposeFS.lean:1093`).

## 2. The composition of C at J (Lean window charges, Q_M = 256)

| Term | Formula (Lean) | Parameters at J (source) | Per round | Run total |
|---|---|---|---|---|
| **Lk**, LogUp, per block | 3 squeezes (β, γ, α) × (N + 2M)/\|K\|·bias² (`formal/ZK60Formal/LookupW16FS.lean:471-480`; header: per-round counts 2M, M, N + 2M − 1, charged as one count N + 2M) | N = \|ι\| + 2\|π\| = 32,276,480 + 2·(524,288 + 2,097,152); M ≤ T_d = 127,668 **[ASSUMED: J's block has the W16R2 Shieldstral T128 lookups, `results/zk60_w16r2_q280_20261103/recount_q280.out.txt:65`]** | 2^-102.81 | **2^-96.544** (76.1%) |
| **F**, block first rung | errB + (kr + 3)·errR (`.../JTowerSound/FirstFS.lean:285-290`, `:488`); errR = rungErr with B = N (`B6bFirstSound.lean:218-221`; MCA with N bad values, `B6bTowerSound.lean:985-1000`) | width 2^20, pads = checks 275, code 2^21, kr = 7 (`B6bTowerGeom.lean:158-159`; 76 ≤ 2^kr, `.../JTowerSound/ClaimHC.lean:106`) | fold 2^-107.000 (the column term is 2^-114.10) | **2^-98.978** (14.1%) |
| **M**, mask | 3·maskEps(34, 23) (`JBlockM.lean:688-689`; 3 rounds, `ExecOpeningFS.lean:571-573`); maskEps = max(34/\|K\|, 1025/\|K\|, (3071/4096)^Q_M, (2558/4096)^Q_M) (`ExecOpeningFS.lean:580-586`) | Q_M = 256 (`ops/zkp-mvp/gpu-metal/hashline/src/zk.rs:692`), domain 2^12 | 2^-106.370 | **2^-100.084** (6.5%) |
| **L**, W2 | (k + 3)·rungErr (`.../JTowerSound/LaterRung.lean:150-158`) | 2^15, 138/138, code 2^18, k = 6 (`B6bTowerGeom.lean:163-164`) | fold 2^-110.0 | 2^-102.130 |
| **L**, W3 | (k + 3)·rungErr | 1024, 120/120, code 2^15, k = 6 (`:168-169`) | fold 2^-113.0 | 2^-105.130 |
| **L**, BASE | 2·lbaseErr (`LaterBase.lean:235`) | 2048, 120/120, code 2^16 (`:172-173`) | λ line 2^-112.0 | 2^-106.300 |
| **J**, the run's joint tower (once) | first + later rungs as above | source 2^19, 275, code 2^20, k 5; W2 2^14/120/2^18/6; W3 2^10/120/2^14/5; BASE 2^11/120/2^15 (`JGeom.lean:120-131`; `ops/zkp-mvp/gpu-metal/hashline/src/private_block/joint_boundary.rs:10-26`) | W3 and BASE are column-bound: 2^-108.3 and 2^-108.9 | 2^-103.772 |
| IN-C opening | `jsoEpsIn 0` = 4,259,841/2^126 (`.../StageOpen/BndI.lean:79-88`; `u126`, `CountW16Target.lean:39`) | | | 2^-103.978 |
| OUT-C opening | `jsoEpsOut 0` = 3,932,161/2^126 (`.../StageOpen/BndO.lean:77-85`) | | | 2^-104.093 |
| Rel, define draws | draws × scEps(emax) (`.../JRunSoundClosure/WinSq.lean`, cap `WinSc.scEps`) | **ESTIMATE**: 1179·dmax/p² per block (the recount's zero-check allowance) | | ≈ 2^-110.8 |
| Sc, slot sumchecks | rounds × scEps(dmax), scEps = dmax·fibC/2^256 (`.../JRunSoundClosure/WinSc.lean:73`) | **ESTIMATE**: 23 slots of the recount plus 3 indicator slots, 443 rounds, dmax 5 | | ≈ 2^-112.2 |
| IO, census, stage define/LogUp/slot windows (`WinStS`) | not evaluated: their sizes are not instantiated at J in Lean | engineering count: of the same order as Sc and Rel, or smaller | | not counted |
| **Total C** | | | | **2^-96.150** |

Cross-check against the engineering count (`hashline/src/private_block/token_io/classify.rs:1387-1420`,
`classify_joint.rs:36-75`): its LogUp term is (N + 3R − 1)/p² per block, 2^-98.22 a run (the recount's line 75).
The Lean charge is larger by about log2 3, because all three LogUp rounds are charged the largest count. Its block
tower allowance is 2^-104.01 per block (`JBlockSound.lean:29`), against 2^-98.98 − log2 26 ≈ 2^-103.7 for the
first rung alone here.

**With per-round charges** (a Lean re-proof only; no protocol change; `Rung.firstErr` / `laterErr` / `baseErr`,
`B6bFirstSound.lean:220`, `B6bTowerSound.lean:1004-1010`; LogUp 2M + M + (N + 2M − 1)): Lk 2^-98.11,
F 2^-99.49, M 2^-100.08, **C = 2^-97.32**.

## 3. Option 2: raising query counts

| Q_M | M | C |
|---|---|---|
| 256 | 2^-100.08 | 2^-96.15 |
| 260 | 2^-101.75 | 2^-96.22 |
| 270 | 2^-105.90 | 2^-96.25 |
| ≥ 290 | 2^-111.71 (the 1025/\|K\| floor) | 2^-96.25 |

Raising the tower column checks changes nothing in the block rungs, because each round is charged its fold
line. In the joint tower it removes at most 0.5% of C. **No combination of query counts reaches 2^-100 or 2^-101.**
Without the field change, even the per-round re-proof together with every query count at its limit stays above
2^-98.

**What does reach the targets** (the script's §"minimal Q_M"):

| Change | ≤ 2^-100 | ≤ 2^-101 |
|---|---|---|
| installed fields (Fp2), any form | not reachable | not reachable |
| LogUp challenges only in Fp4 | not reachable (2^-98.68 at best) | not reachable |
| LogUp **and** tower challenges in Fp4 (Lean max form) | Q_M = **257** (C 2^-100.13) | Q_M = **261** (C 2^-101.22) |
| the same with the per-round re-proof | Q_M 257 (2^-100.25) | Q_M 260 (2^-101.21) |

With both challenge sets in Fp4 and Q_M = 256, C = 2^-99.80, and M is 82% of it. Q_M can rise that far: a mask
row holds its coefficients plus Q_M pads within 512 positions (`zk.rs:690-692`, `:762`), and the largest mask has
2 + n·d = 112 coefficients (`ops/zkp-mvp/gpu-metal/zkp-core/src/sumcheck.rs:206-207`), so Q_M ≤ 400 fits.
Because the pads equal Q_M, the privacy rank checks must be run again.

## 4. Cost

* **Mask checks** (`formal/ZK60Formal/ExecBlockWire.lean:112`): each column costs 8 + mRows·8 + 32 + maskPath·32
  = 8 + 50·8 + 32 + 12·32 = **824 B per block**. Here mRows = 2·23 + 4 = 50 (`RunShieldBlkInst.lean:502-503`) and
  maskPath = 12 (`zk.rs:691`). That is **21,424 B per run (26 blocks), 0.0685%** of J's 31,275,588 B
  (`docs/zkmatrix-poc/MVP_STATUS.md:69-70`).
  * Q_M 257: +21,424 B (+0.07%).
  * Q_M 261: +107,120 B (+0.34%).
  * Q_M 280: +514,176 B (+1.64%).
  * Time: **no per-query measurement exists in the repository.** By operation count, each extra column costs
    the verifier, per block, one leaf hash over 400 B plus 12 Merkle compressions and a 50-term combination:
    26 × 13 hashes a run, which is microseconds. The prover's extra work is a path copy and two extra pad
    coefficients.
* **The field change** (LogUp challenges and tower ε, fold and batching challenges in Fp4): **not counted here.**
  D27 (`docs/zkmatrix-poc/ZK60_DECISIONS.md:56`) names the LogUp half as the "next milestone: 100 bits"
  route: LogUp-GKR with a 256-bit challenge, or lookup repetition at about −33% throughput [D27's estimate].
  The tower half would make the fold messages and the folded rows Fp4. Its receipt and time costs need a
  design count before anyone relies on them.

## 5. Recommendation

1. Record this finding with the deviation: **C at J ≈ 2^-96.15**, LogUp-dominated, which is lower than the
   2^-97 previously quoted. Query counts cannot buy 2^-100. The binding levers are the challenge fields of LogUp
   and the tower folds.
2. Take the free step now: the per-round Lean re-proof (C → 2^-97.32, no bytes).
3. For 100 bits, plan one profile version with LogUp and tower challenges in Fp4 (D27's next milestone) and
   Q_M = 261 (≤ 2^-101 with margin). The mask part fits the < 50 MB goal (D83) easily: 31.38 MB against 50 MB.
   The fold and LogUp part must be counted before anyone says it fits.

Assumptions to check: J's block LogUp sizes (taken from the W16R2 Shieldstral T128 recount); the Rel and Sc
estimates; the IO, census and stage window terms, which are not evaluated (expected to be small).
