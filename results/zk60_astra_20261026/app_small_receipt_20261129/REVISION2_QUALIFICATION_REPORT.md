# Shieldstral 3B revision 2 trained proof qualification

November 29, 2026 · Qualification finished 22:00:07 UTC · Apple M3 Ultra

**A CPU-only verifier accepted all 28 frames of the revision /2 proof.** The proof measured **46,175,696 bytes** and took **88.437 s** to generate. Verification of the extracted archive took **12.190 s**, returned `not-flagged` and reported a 97-bit floor. The proof was 3,824,304 bytes below the 50 MB development target. [Qualification results, all 28 frame hashes and guard records](REVISION2_TRAINED_RESULT.json)

## Same trained request across revisions

| Profile | Proof bytes | Prove, s | Prover command with setup, s | Independent CPU verify, s |
| --- | --- | --- | --- | --- |
| W16R2 baseline | 669,561,472 | 11.308 | 46.762 | 6.553 |
| Compact /1 with the merged speed changes | 45,818,184 | 94.625 | 129.645 | 12.214 |
| Compact /2 on the same native base | 46,175,696 | 88.437 | 123.407 | 12.190 |

Revision /2 used W2 rate 1/8, a domain of 2¹⁸ and 138 queries. The preceding /1 used rate 1/32, a domain of 2²⁰ and 120 queries. Compared with that /1 run, /2 changed proof size by **+357,512 bytes**, native proving time by **-6.188 s**, and CPU verification time by **-0.024 s**. Each row represents one proof using fresh randomness. The /2 source also changes accounting and validation, so the full difference cannot be attributed to the W2 rate alone. [Revision /1 report](D84_SPEED_INTEGRATION_REPORT.md) · [Baseline measurements](BASELINE_PHASES.json) · [Selected parameters](../../zk60_sol_20261105_w16r3/b6b/classifier/REVISION2_QUALIFICATION_INPUTS.json)

The classifier evaluated the public 52-token garden post under its sexual-content policy with the installed 26-layer model. Its original token sequence and all 52 activation files matched the preceding run byte for byte. The proof contains both endpoints, all 26 trained blocks and 27 intervening boundaries. The public statement added 5,109 bytes. The 29-file TAR measured 46,213,120 bytes including packaging. The model, public export and executable are provisioned separately. [Archive census and input comparisons](REVISION2_TRAINED_RESULT.json)

## Verification and compatibility

| Check | Observed outcome |
| --- | --- |
| Verifier built with Metal support, GPU disabled | Accepted the newly produced /2 statement and 28 frames in 11.856 s. |
| Separately built no-Metal guest | Accepted the independent extraction in 12.190 s. Its model identity was derived from the guest export before proving. |
| Owner replay and input opening | Accepted the proof and bound the original 52 tokens to the input commitment. |
| Three altered /2 receipts | Rejected the changed mask authentication path, changed boundary path and oversized opening. |
| /2 proof under the /1 selector | Rejected at the canonical statement check. |
| Original /1 proof under the /2 selector | Rejected at the canonical statement check. |
| Original /1 archive under /1 | Accepted its 45,808,552 proof bytes in 12.559 s. |
| Archived W16R2 proof | Accepted and rehashed all 28 frames, 669,561,472 bytes. |

The two selector refusals above used the new CPU-only executable, which implements both revisions. The exact-commit integration check separately uses the original frozen /1 executable. The original /1 archive and its statement digest were verified again. [Control outcomes](REVISION2_TRAINED_RESULT.json) · [Original /1 qualification](TRAINED_RESULT.json)

## Source and accounting

The qualified /2 sources were assembled on speed merge `178fb24679dfd867d659504b4caa22b85991f487`. The checksum of the 349-file, six-crate inventory was `a06a78b80890cb0f90a0fe665216bbd58df6f1bf8ee15d20ff860b89d49830a4` for both builds. Twenty-one files changed. The release prover linked Metal. The independent guest linked CPU libraries only. The native pre-proof test reproduced the approved 204-byte accounting clause, and the public statement matched the independently selected parameter line. [Native release manifest](../../zk60_sol_20261105_w16r3/b6b/classifier/revision2_release/W16B6B_V2_MANIFEST.json) · [Candidate specification](../../zk60_sol_20261105_w16r3/b6b/classifier/REVISION2_CANDIDATE_SPEC.json)

At this geometry, the calculated canonical ceiling is 47,097,312 proof bytes and the conservative accounting gives approximately 97.4885 bits, rounded down to 97. The guarded prover process took 123.811 s and peaked at 7.43 GiB RSS. The CPU guest process, including setup, took 44.126 s and peaked at 1.81 GiB RSS. This is one trained development request. Production soundness, full-verifier privacy and general latency remain unqualified. [Resource records](REVISION2_TRAINED_RESULT.json) · [Accounting inputs](../../zk60_sol_20261105_w16r3/b6b/classifier/REVISION2_QUALIFICATION_INPUTS.json)

## Replaying the retained receipt

The local guest kit resides in the ignored directory `ops/zkp-mvp/candidate/w16b6b-v2-20261129/`. It contains the archive, SHA-256 `432bf88def2824a95f35e68c5e60d6643859593ae4c610cfa0eb4543f965eba7`, and the CPU guest, SHA-256 `e9ec8b5f3cfffdf010c463f740389caf50dfb5f839117b66b13b130200c2d482`. The public result pins all 29 archive members. Use the repository environment with the pilot public model export and a writable private scratch directory. [Replay helper](replay_revision2.py) · [Build and qualification runner](run_trained.py)

```sh
lane=results/zk60_astra_20261026/app_small_receipt_20261129
kit=ops/zkp-mvp/candidate/w16b6b-v2-20261129
scratch=$(mktemp -d)
python3 scripts/zk60_resource_guard.py run --class cpu --label v2-guest-replay \
  --need-gib 12 --cap-gib 22 --max-secs 360 --wait-secs 2400 \
  --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- \
  python3 -IB "$lane/replay_revision2.py" "$kit/zk60_classify" "$scratch"
```

## Exact commit integration

Commit `a865af8d4d0ce4ce07bafa5a18f2e32ea842379d` matched the qualified six-crate inventory. All 1,351 active suite cases passed with 161 ignored. Both rebuilt executables accepted all three archived profiles, and the original /1 guest refused /2. Both file-permission control outcomes matched the tag. [Integration results and rebuilt binary hashes](REVISION2_INTEGRATION_GATE.json)

An independent source review of all 21 changed files passed. It checked the transcript clone, one-read mask handling, distinct profile selectors and the accounting for 60 retained openings across 26 block masks, 27 boundaries and seven endpoint or stage terms. [Review entry of 22:03 UTC](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)

The seven new regression cases all passed. They covered one-read slot masks, exact parameter wording, opening counts, tower wire-size accounting, distinct revision selectors, packed source words and draw order, and the revision-specific zero-draw rule.

| Release suite | Passed | Failed | Ignored |
| --- | --- | --- | --- |
| hashline-integration | 148 | 0 | 2 |
| hashline-docs | 5 | 0 | 0 |
| hashline-lib-bins | 1,060 | 0 | 156 |
| wide-native | 31 | 0 | 0 |
| zkp-core | 88 | 0 | 2 |
| multiproof | 3 | 0 | 0 |
| private-block-kernel | 10 | 0 | 1 |
| private-block-kernel-shaped | 6 | 0 | 0 |

| Verifier rebuilt from the candidate commit | Frozen W16R2 | Frozen compact /1 | Frozen compact /2 |
| --- | --- | --- | --- |
| metal | 28 frames accepted | 28 frames in 13.110 s | 28 frames in 12.157 s |
| cpu | 28 frames accepted | 28 frames in 13.103 s | 28 frames in 12.249 s |

Both rebuilt executables performed these replays with GPU execution disabled. The 077 permission probe produced the expected fixture failure on both the original tag and the integration candidate. Mask 022 exercised the intended public-file refusal and private-file acceptance. The declared ignored cases remain outside the pass count. [Earlier tag controls](D84_GATE_HARNESS_CONTROLS.json) · [Exact revision gate](REVISION2_INTEGRATION_GATE.json)
