# Current efficiency-plan runtime comparison

Completed 2026-11-05T09:25:53.075856+00:00. The measured source was frozen at 2026-11-05T09:06:09.172220+00:00: `1f1fd1c8bb5f8cd5eff3a727ca96d4f54c8ba036+worktree.5424517f2e20`. It includes F12/version-2 fixes, constant/challenge-only refusals, H122 parallel public-model checks and A3 adaptive CLI witness-cache sizing. Release code was rebuilt in a separate source/target directory from this snapshot. The timing harness and instrumentation are unchanged from the preceding experiment except the source identity string. [Source pins](SOURCE_BASELINE.json), [binary](benchmark_binary.json), [instrumentation audit](instrumentation-audit.json).

**Weights are public.** The approximately 20/s figure means 128 input positions divided by the proof-call time on a synthetic stack. It is neither generated-token throughput nor a private-weight result. Here the synthetic proof call reaches 24.94 positions/s. The full measured pipeline through durable receipt storage reaches 9.74 positions/s before separate verification.

## Matched measurements

Seconds; warm medians from three observations following one first-process sample. Parentheses are the observed warm range, not a confidence interval or p95. The same Mac, inputs, weights, geometry, Rayon16/six proof workers and timing boundaries are used as in the [preceding post-F12 experiment](../flashprove_f12_runtime_20261105/REPORT.md). Each sample rebuilds the dependent chain from the same initial input. First-process does not mean cold OS caches. Guard admission and process startup are outside request clocks.

| Workload | Forward + witness | Proof including encoding | Encoded ready | Durable pipeline (range) | Separate verification |
|---|---:|---:|---:|---:|---:|
| Synthetic 32-block stack | 6.053 | 5.132 | 11.211 | 13.138 (12.719–13.321) | 1.386 |
| Trained 26-block stack, row 4 | 7.053 | 9.901 | 16.991 | 18.931 (18.614–19.061) | 1.978 |
| Trained 26-block stack, row 10 | 6.969 | 9.957 | 16.957 | 18.903 (18.620–18.921) | 1.986 |

| Workload | Previous durable median | Current durable median | Observed change |
|---|---:|---:|---:|
| Synthetic 32-block stack | 13.578 | 13.138 | -3.2% |
| Trained 26-block stack, row 4 | 21.843 | 18.931 | -13.3% |
| Trained 26-block stack, row 10 | 22.031 | 18.903 | -14.2% |

These consecutive shared-host observations are not randomized interleaved A/B trials and do not isolate a causal speedup. No unrelated workload was stopped. Synthetic and trained rows use different widths, weights and opening counts; they do not form a controlled model-size comparison.

The synthetic stack repeats diagonal weights for 32 blocks at 4,096-wide 8B geometry; it is not a trained 8B model. The trained workload is 26 dense Shieldstral text blocks, width 3,072, from a checkpoint reporting 3,849,090,048 parameters. Embedding lookup, vision, final norm/head and token selection are excluded.

Encoded-ready includes forward/witness construction, statement preparation and proof/frame encoding. Durable time also includes writing, fsync, hashing and the public-test marker. Network transfer is unmeasured. Separate verification uses the already loaded public model in the same process; verifier process startup/model loading is excluded. Every sample also verifies the receipt again after disk readback.

For trained row 4, model authentication/loading takes 37.384s; setup plus the first-process durable pipeline takes 57.915s before verification. Warm durable pipeline plus one verification has median 20.912s. Synthetic and trained receipts are 818.729 MB and 844.186 MB.

## Witness-cache distinction

The unchanged matched harness already retains every witness before the proof call. It exercises H122's parallel preflight, but it does not call the CLI stack-prove function. Therefore **these timings do not measure A3's adaptive-cache gain**. The new cache-size unit test checks this Mac's sizing behavior separately. No test-only default is substituted for production behavior. [Scope](CACHE_SCOPE.json).

## Ordinary execution denominator

Fresh exact CPU forward uses the same trained blocks, inputs, int8 weights, quantizers and integer semantics, through exact float64 Apple Accelerate products within existing bounds. BLAS8, one warmup and three observations; Python3.12.13/NumPy2.3.5 in the same intact environment as the preceding experiment. Output validation/hash work is separate for this denominator; native forward/witness includes hash bookkeeping. This is not optimized GPU serving.

| Input | Exact CPU forward seconds | Encoded ready / forward | Durable / forward |
|---|---:|---:|---:|
| row4 | 2.150277 | 7.90× | 8.80× |
| row10 | 2.159763 | 7.85× | 8.75× |

## Validation and weight privacy

Sixteen scoped controls pass, including F12/version/refusal, all-plane parallel/sequential equality, mismatched-public-block rejection and adaptive cache sizing. All 13 timed receipts verify in memory and after disk readback; all four tamper checks reject. All 338 layer/sample outputs match the preceding snapshot and 208 trained pairs match fresh exact forward. All 364 saved frame-manifest entries and byte totals are checked. The unchanged harness hashes and verifies persisted bytes during each sample, then deletes receipt frames. Manifests, output hashes, timing records and logs remain; no later independent wire verification is claimed. [Measurements and audit](analysis.json).

The fresh source audit confirms that `BlockPublic` contains the actual weight tensors, the P1 layout has no W commitment, and the verifier consumes public blocks. Approved-model P3 consistency remains explicitly unimplemented. Stable-weight storage and toy private-weight components do not supply a matched full-stack private-weight mode. **There is no defensible seconds or percentage overhead for hiding weights yet.** That requires the missing private-weight commitments/openings and approved-model consistency path, followed by matched measurements of setup, proving, memory, receipt size and verification. Older tiny-FFN results cannot be extrapolated to this stack. [Source audit](WEIGHT_PRIVACY_SOURCE_AUDIT.json).

All 17 guarded leaves and three controllers are terminal; 16 leaves succeeded and one failed before proof because the isolated test lacked its public fixture path. The corrected attempt pins the existing fixture and passes. The failed plan/log remain preserved. All 37 recorded owned PIDs are absent. The final source recheck found 0 of 300 tracked snapshot files changed since freezing; later revisions do not inherit these timings. [Closure](closure.json), [source recheck](SOURCE_RECHECK.json).

No native/privacy adoption, app installation or classifier proof is claimed. The separately tested [post-F12 app candidate](../a5_f12_migration_20261105/README.md) and its exact binary remain frozen. Full A1–A8 obligations, numerical integration, native Mac execution and owner review remain open. [Handoff](HANDOFF.json).
