# D63 for profile J (`w16b6j-dev-v1`): the Lean port plan

Status: adopted by the coordinator on 2026-12-01 under D85 (3) and D87. **J1 done the same day** (merged `cbcc7e90b`): its reading record (`results/zk60_claude_lean_j1_20261201/J1_READING_RECORD.md`) corrects seven points of this plan, and a second reading matched all 95 rows. J2, J3 and J4 are next and can run in parallel. Citations
spot-checked by the coordinator (`run.rs:191`, `joint_boundary.rs:9-12`, `classify_joint_run.rs:16-18`, commits
e6a9e61a1 and a14ecc8ff, and the existing Lean names `Site`, `JointOk`, `JointExtract`); the rest is the planning
agent's reading.

Planning agent, written 2026-12-01 about 21:52 UTC (clock read). Repository head 974aab818; Rust paths relative to
`ops/zkp-mvp/gpu-metal/`; Lean paths relative to `formal/ZK60Formal/`. No Lean and no code was written.
Labels: COUNTED (file:line or command), DERIVED (arithmetic on counted figures), ESTIMATE.

## 1. What J changes against W16R2 (COUNTED unless marked)

J is run profile `…private-classify-run-shieldstral-3b-t128-w16b6j-dev-only/1` (`hashline/src/private_block/run.rs:191`)
over the block shape W16B6B **/2** (`token_io/classify.rs:382`). In what follows `hashline/src/private_block/` is
abbreviated `pb/` and `wide/row_fold/native/` is `rf/`.

1. **A and H are no longer opened by `pcs::verify_zk_tagged`.** Each block's A and H go into wide rows (36 and 40
   rows of 2^20 words, mask bases 2280/2516, `pb/block_compact.rs:51-64`). They are opened by ONE attached tower:
   a masked eq-weighted first fold (7 rounds), then code switches to W2 (2^15 wide, 138 checks, code 2^18 in /2),
   W3 (1024, 120, 2^15) and BASE (2048, 120, 2^16) (`:75-87`, `:307-313`). In the verifier, `check_opening` and
   `verify_zk_tagged` on A and H are replaced by `block_compact::verify` (`pb/protocol.rs:4476-4486`, `:4520-4524`).
2. **The source roots are absorbed differently:** lanes, width log, data rows, code log and pads
   (`pb/block_compact.rs:150-164`, called at `pb/protocol.rs:4488`, `:4496`).
3. **Compact slot masks.** In /2 the A/H mask rows past `mask_base` are dropped (`pb/block_compact.rs:101-104`).
   Each private terminal's mask is one Fp2 scalar pair, consumed exactly once. It is not a mask row evaluated at the
   tail (`pb/argument.rs:370-394`, `:2276-2284`).
4. **No boundary commitments per segment.** The 27 planes B_0..B_26 go into ONE commitment J: 28 logical rows of
   2^19 words, 54 sites, 30 physical lanes, 275 pads, code 2^20 (`pb/joint_boundary.rs:9-25`; geometry test
   `:338-349`). J is bound in segment 0 before any IN-C challenge, with a statement digest over the whole layout
   (`:65-88`).
5. **The IO terminals become census claims on J.** Slots 21/22 of each block, IN-C's QZC and OUT-C's IO slot record
   `(site, data part, cm, value)` (`pb/argument.rs:1891-1902`, `:2365-2366`; `token_io/stage_in_c.rs:258`,
   `stage_out_c.rs:449`). The census refuses an out-of-order site, an unaligned span, a non-canonical word or
   `cm = 0` (`pb/joint_boundary.rs:207-220`). Its mask pair comes from J's row 27 (`:107-122`, `:135-143`).
6. **One J opening at the end** of OUT-C's segment, through the same tower suffix in its single-source form
   (`rf/tower/joint.rs:226-239`; `token_io/classify_joint_run.rs:84-107`). The verifier refuses any leftover
   sequential claim (`pb/protocol.rs:4448`; `stage_in_c.rs:510`, `stage_out_c.rs:823`).
7. **A nested transcript.** Each tower runs on a child transcript that is keyed from the parent's state. Its
   terminal state and counter are absorbed back into the parent (`rf/tower.rs:878-901`; `rf/source.rs:251-271`).
8. **/2 allows zero BAT weights** (`pb/block_compact.rs:86`; `rf/bat.rs:40-42`). This changes both a refusal site
   and a soundness term.
9. **Endpoint geometry:** log_n 12 at rate 1/8, against W16R2's 14 at 1/2. NTT 2^21 (`pb/shape.rs:705-712`,
   `:1097`; `pb/protocol.rs:41`, `:62`; asserted at `pb/block_compact.rs:243-244`).
10. **Accounting:** one tower per block plus one J tower; the 27 boundary terms are still charged though replaced;
    floor 97 bits (`token_io/classify_joint.rs:8`; `classify.rs:1496-1498`).
11. **Unchanged:** the native circuit. Slots, n, the data rows and M's 50 rows are equal to W16R2's
    (`pb/block_compact.rs:241-242`). M is still checked by `mask_verify_tagged` (`pb/protocol.rs:4512`), and IN-C
    and OUT-C keep their legacy M/A/H openings (`classify.rs:1769-1830`). There are still 28 segments
    (`classify_joint_run.rs:27`).

The Rust J verifier that is new against W16R2: 1,192 lines (`block_compact` 320, `joint_boundary` 404,
`classify_joint_run` 250, `compact_wire/joint` 124, `classify_joint` 94) plus the tower crate `wide/`
(6,581 lines, of which about 1,743 are tests) and `multiproof/` (1,164). COUNTED with `wc -l`.

## 2. W16R2 Lean families against J (lines COUNTED by `wc -l` on the families named)

| Family | Files / lines | For J |
|---|---|---|
| Foundations: `Statements*`, `Assembly`, `Sound*`, `Hiding*`, `FS*`, `ZKHybrid`, `ThirdParty/`, `Exec{Field,Blake3,Transcript,Merkle,Mle,Sumcheck,Cfs,…}` | 64 / 28,816 | **Unchanged.** `rs_proximity_half` and `mca_rsCode` (FlashProve `Code/Half.lean`), `column_test_sound`, `extract_sound` and `FSTree*` are the tower's ingredients |
| Circuit, slots, LogUp, layout: `Circuit*`, `Slot*`, `Rel*`, `BlockDefine*`, `BlockW16U1*` (not export check), `CountW16*`, `CoverW16*` | 90 / 36,224 | **Unchanged** (item 11). The one exception is the terminal construction for compact masks: **same pattern** |
| Block verifier, PCS, binding, extraction: `ExecBlock*`, `ExecOpening*`, `Binding*`, `LinkW16*`, `Extract*` | 37 / 16,957 | **Same pattern for M and the slot loop. NEW for A/H:** `BlockParams.pcsVerify`/`checkOpening` (`ExecBlockVerify.lean:178-196`) give way to a two-source `towerVerify` |
| Boundary: `*Bnd*` | 10 / 4,779 | **Replaced. NEW:** J's census, site schedule and statement digest |
| Run soundness, W16R2: `RunBlkU1*`, `RunStgShieldU1*`, `RunW16*`, `RunShieldU1*` | 13 / 18,124 | **Same pattern.** The opening kinds change (KBW to the J tower; KAW to the block tower), and the order changes too (J root in segment 0, J opening last) |
| Honest prover and refusal cover: `HonestShieldU1*` without ZK | 10 / 16,321 | **Same pattern, plus the tower prover.** New refusal sites: degenerate challenge, prover sum, census |
| Zero knowledge: `HonestShieldU1ZK*` | 14 / 25,463 | **Same pattern** for the assembly. The view decomposition goes from 84 openings (`HonestShieldU1ZKProgInst.lean` header) to 26 block towers + 1 J + 5 stage openings, with new coins and a new count |
| R13 bases beneath: `HonestShield*` 69,562; `Run*` generic 52,132; `Block*` generic 39,235; `Stage*`/`RunStgShield*` 54,983; `ZK*` 6,452 | | **Unchanged** (reused as W16R2 reused them) |
| Split/fold limit closers | 9 / 4,187 | **Unchanged**, except `ExecOpeningSparse` now covers only the stages' openings |
| D84 kernels: `FirstFoldKernel`, `OracleKernel`, `BatKernel`, `KernelLaunch` | 4 / 2,675 | **A start for the tower's prover model** (algorithm level only) |
| Export check `BlockW16U1ExportCheck` | 1 / 1,877 | **Same pattern** |

The whole W16R2 top closure is 664 modules / 361,284 lines (COUNTED, import closure of
`HonestShieldU1ZKProgInst`, `HonestShieldU1Top`, `RunStgShieldU1Run`, `BlockW16U1Done`). The W16R2-specific layer
is 71,591 lines across 65 files (single block 9,806 / run 18,124 / honest 16,321 / ZK 25,463 / export 1,877). It was
committed from 2026-11-25 to 2026-11-28 (COUNTED, `git log` dates of dd255855e to 3618e81dd).

**Nothing in Lean models the B6b tower** (merge note a14ecc8ff). It is the one genuinely new mathematical object.

## 3. The two statements for J

- **Run data:** the J statement (profile J, the 26 block digests and publics, policy, tables, `in_spec`, verdict,
  binding digest, `b0.scale`) and the 28 segment byte strings.
- **Acceptance predicate:** `joint_run::verify` returns `Ok` (`classify_joint_run.rs:16-108`), after the common entry
  at `classify_run.rs:944`. In order:
  - `decode_joint_in`;
  - `VerifierRun::begin`, which binds the J root and digest;
  - `stage_in_c::verify_joint`;
  - for each k: frame decode, the `pb-run-stage`/`pb-run-block` absorbs and `verify_core_joint` (M, then the tower,
    then a check that no sequential claim remains), then the trailer;
  - `decode_joint_out` and `stage_out_c::verify_joint`;
  - `run.finish`: the census is complete (54 sites, in order), then `into_wide`, then `verify_attached`;
  - the final trailer.

  The Lean predicate must be compared with this list field by field.
- **Statement 1:** unchanged in form: `CircuitIff ∧ IOPExtract ∧ Complete ∧ Binding` through `productionReady_of`.
  The extractor now decodes each tower's source matrix (close case at δ/2) and J's 27 planes, not 79 Ligero
  matrices.
- **Leakage Λ:** unchanged, `classifyLeak` (T, d, layer count, served bit), with the verdict public. J publishes no
  new field: `scale` and the layout digest are profile constants, and the receipt length is fixed. D87's "public
  content only" label stays until the statements and a privacy acceptance exist.
- **New in the simulator:**
  - J's root: a salted Merkle tree (`merkle_hiding`).
  - The 54 IO terminals: each is `cd·MLE(B_j)(r) + cm·(m_a + u·m_b)`, with a fresh uniform pair and `cm ≠ 0`, so it
    is uniform (`fp2_uniform`).
  - The compact A/H terminals: the same, with pairs from the block sources.
  - Each tower opening simulated from its claimed values alone. This is an HVZK lemma for the masked fold, where U
    masks the round messages, plus three code switches and BASE's independent mask. Its proof is a coin shift (pads
    at least as many as checks on every rung; carried pads; uniform fill; U's own pads), the pattern of
    `HidingMOpening.mOpenView_shift`.

  So far only a toy-geometry rank test supports the tower's hiding (e6a9e61a1). No real-geometry argument has been
  written.

## 4. Lanes (one agent, a few days each; durations are ESTIMATE)

| # | Lane | Depends on | Acceptance | Kill |
|---|---|---|---|---|
| **J1** (start now) | **J's reading record:** every constant and check of item 1's list against the Rust lines, and the Lean interface: `TowerGeom` (width, pads, checks, code log, fold rounds per rung), with an abstract `towerVerify`/`jointVerify`. Namespaced `B6b.`/`J.`, because `Site`, `JointOk` and `JointExtract` already exist in the tree. 2 d | none | A second agent re-reads the table with no mismatch. The statements compile with `sorry`-free definitions only | The acceptance predicate cannot be expressed without modelling `wide/` internals: then J3 comes first |
| J2 | **Tower soundness, generic in `TowerGeom`.** One eq-weighted round is a line, so `mca_rsCode` iterated k times; then the column test at δ/2, the code-switch generator claims, the pending claim carried to the next rung, BASE, and the extraction of the source matrix. This follows `results/zk60_claude_size_20261129/FIRST_FOLD_SOUNDNESS_CHECK.md`. 5-7 d | J1 | At the installed numbers, the per-block sum is ≤ the /2 allowance, 2^-104.01 (corrected by J1: 2^-103.65 is the /1 tower's figure; J's own allowance is 2^-104.75; `pb/block_compact.rs:316-317`) | The written argument fails a step |
| J3 | **Tower zero knowledge, generic.** A pad-hiding lemma for the coefficient-form code `m(z) + (zⁿ−1)p(z)`, then a coin shift per rung, then the opening's view as a function of its claimed values only. 7-10 d | J1 | One theorem of `openingView_law_eq` form per rung, then composed | A real leak (a view coordinate that no coin absorbs) **stops the lane and raises a protocol finding** |
| J4 | **Compact masks and the J census:** consume-once, site schedule bijection, census refusals, IO routing in the slots and stages. 3-4 d | J1 | Terminal and claim lemmas replace the mask-row forms. An agreement corpus from a test-only Rust export passes with 0 failures and a negative control fails | — |
| J5 | **Tower executable verifier:** `verify_attached` (both forms), the `TowerWire`/`JointWire` decoders, the nested transcript on the code chain (via `FSTree*`) and a corpus check. Rungs W2/W3/BASE now; the first rung after D89's design. 6-8 d | J1 | `towerVerify_ok_iff` its J2 model; corpus 0 failures | — |
| J6 | **Block J verifier and single-block soundness** (`verify_core_joint`, the new absorbs, M, the tower). 4-5 d | J2, J4 (J5 to close) | The `BlockW16U1Done` analogue | — |
| J7 | **Run soundness:** 28 segments, J root first, census, final opening, kinds, doom/alive covers, budget against the 97-bit floor. 6-8 d | J6 | The `RunStgShieldU1Run` analogue on J's predicate | — |
| J8 | **Honest prover and refusal cover** (tower prover; zero weights allowed in /2). 5-7 d | J4, J7 | The `shdU1_honest_productionReadyL` analogue with hooks | — |
| J9 | **ZK assembly:** view decomposition, coins, count, then `ProductionReadyL` with `classifyLeak`. 7-10 d | J3, J8 | Closes with no open `W_zk` premise | — |
| J10 | **Readings and limits:** two independent readings; a non-vacuity record checked against the predicate field by field (not only that the premises are met); an export check; the README limits. 3-5 d | J9 | No High finding open | — |

**Parallel:** J2, J3, J4 and J5's later rungs after J1; then J6 to J9 in sequence (J8 can start beside J7).

**Every lane's gate:**
- Never close an equality between two different fold functions with `rfl` (shrink, dense, tiled, Metal shortcut);
  rewrite with `foldl` lemmas instead.
- Scan every new declaration name against the whole tree before merging.
- Run a whole-tree build in a scratch copy.
- `#print axioms`: only `propext`, `Classical.choice` and `Quot.sound`.

## 5. Stability: start now, or wait

- **Will not change under D89 or D95's branch:**
  - the circuit layer (item 11);
  - compact masks and the J census (J4);
  - M and the stages' legacy openings;
  - the run order of item 4;
  - the generic tower lemmas, provided they are parametric in `TowerGeom`.

  J1, J2, J3, J4 and J5's later rungs are safe to start now.
- **Will change.** D89's step 1 (GPU offload) is byte-neutral, so only the D84 kernel models may grow. Step 2, a
  denser first fold or a narrower first stage, is a protocol change: it changes the first rung's geometry (2^20,
  code 2^21, 275 checks, 7 rounds), the error budget, the ZK count and the coins, and a denser fold may stop being
  one line per round. J2's round lemma must therefore not hard-code arity 2. If it does, a curve version is needed
  (ESTIMATE +3-5 d). **Wait on:** J5's first-rung model, the instance constants, and the numeric parts of J7 and J9.
- **D95**, candidate A (lookups without committed helper columns), is on a separate branch. If adopted it changes
  LogUp, A/H's helper rows and the source schedule, which would mean a separate port. Do not wait for it.
- **Owner-side:** D85, D87 and D89 were given by the proxy and await Victor's confirmation.

## 6. Total and the limits that remain

**ESTIMATE: 48-66 agent-days, about 10-13 lane-weeks.** With three lanes in parallel that is 4-6 calendar weeks.
The same-pattern lanes (J6-J10) may go faster: the W16R2 layer of 71,591 lines was committed over 4 days (DERIVED
from §2). The new lanes J2, J3 and J5 have no precedent and dominate the variance. J3 is the critical path.

**Limits that would remain, as README lists them for W16R2:**
- BLAKE3 as a random oracle; ideal coins.
- Nothing in Lean about the Rust binary, the threads or Metal (the W2 encoder and the first fold included).
- No compiled Lean verifier.
- Model-to-code equality rests on readings and agreement corpora, not on proof.
- The installed export is not tied to the run data.
- The first stage reuses R13's verifier, unless that limit is closed.
- The header and split/sparse-form limits.
- The 27 replaced boundary terms are charged conservatively.
- The nested-transcript key derivation is assumed injective.
