# Measured runtime comparison and private-weight cost

Completed November 4, 2026, on this Mac. This supplements and supersedes the unmeasured local runtime rows in the [earlier FlashProve source comparison](../flashprove_comparison_20261104/REPORT.md).

**The approximately 20–23 positions/second figure did not hide weights.** It was a public-weight, synthetic, proof-call-only measurement. A direct latest-source measurement now separates execution, witness preparation, proving, persistence and verification. The accelerated full-block path has no matching private-weight mode; the repository's repaired private-weight experiment is a tiny FFN, not a complete transformer.

## Measured local results

All times below are seconds for **128 input positions**, one request. These are transformer-block measurements, not generated-reply tokens/second. Warm columns are medians of three samples after one cold sample. Parentheses show observed minimum–maximum, not a confidence interval.

| Workload | Forward + witness | Proof call, including frame encoding | Encoded proof ready, including forward | Through durable storage, median (range) | One memory verification |
|---|---:|---:|---:|---:|---:|
| Synthetic 32-layer W16R2/Q280 | 20.218 | 5.039 | 25.265 | 27.245 (27.225–27.371) | 1.648 |
| Trained 26-layer R13, row 4 | 17.036 | 12.750 | 29.810 | 31.813 (31.769–31.848) | 4.903 |
| Trained 26-layer R13, row 10 | 17.067 | 12.702 | 29.730 | 31.729 (31.446–31.793) | 4.862 |

"Encoded proof ready" is the measured total through persistence minus the separately clocked persistence stage. The durable clock includes file writes, fsync, frame hashing and the required test marker. Verification, receipt rereading and transport are separate. Column medians need not sum exactly; each comes from complete per-sample measurements. The three warm synthetic runs imply **4.70 positions/s** through durable storage, versus **25.40 positions/s** on the proof call alone. The trained runs imply **4.02–4.03 positions/s** through storage.

For trained row 4, storage plus one verification has median **36.716 s**. Resident-process startup is excluded from warm measurements: row 4 spent **37.990 s** authenticating/loading the model and preparing its public statement data; setup plus its first pipeline was **71.091 s**, before verification. The raw process additionally performs a second verification, a first-sample tamper control and experiment bookkeeping; its total elapsed time is not request latency.

Proof receipts were **818.729 MB** for the synthetic stack and **844.186 MB** for the trained stack (decimal MB). No network-transfer latency was measured. Peak sampled process RSS was **46.94 GiB** for trained row 4; GPU/unified-memory telemetry must not be added to that as independent physical memory.

## Matched ordinary execution

The denominator executes the **same 26 trained blocks, exact integer quantizers, weights, calibration, public input and causal context**. It uses cached NumPy float64 matrix products through Apple Accelerate BLAS, under the existing exactness bounds, with all range/refusal checks active. Every layer's output matches both the authenticated historical reference and every latest-native sample bit-for-bit. The block workload excludes embedding lookup, final norm/head and token selection in both numerator and denominator.

| Input | Ordinary exact forward, median seconds | Encoded-proof-ready / forward | Durable pipeline / forward |
|---|---:|---:|---:|
| row 4, 8 threads | 2.067551 | 14.42× | 15.39× |
| row 10, 8 threads | 2.079595 | 14.30× | 15.26× |

The 16-thread row-4 forward control was **2.082791 s**, versus **2.067551 s** at 8 threads. Each uses one warmup plus three measured samples. This sensitivity check and the second input reduce dependence on one run; they do not provide publication-grade p95 or an unloaded-machine result.

These ratios describe this exact CPU-forward versus CPU/Metal-prover implementation. They are **not GPU-normalized ratios**, an optimized Metal/vLLM serving comparison, or complete classifier request overhead. The native forward produces proof remainders and trace data: its row-4 warm trace alone was **15.086 s**, plus **1.577 s** assigning witness planes. It must not be used as ordinary-inference speed. The inference timer excludes external output hashing; the native forward/witness clock includes its diagnostic layer hashes. All raw component clocks are retained.

The two inputs were selected before their final measurements: 128-position prefixes of public ToxicChat rows 4 and 10, from an existing authenticated evaluation. They are not complete prompts or classifier verdicts. An initial "synthetic" label in frozen forward metadata was corrected by subsequent provenance verification; see [input provenance](inference/PROVENANCE.md). The separate diagonal 32-layer workload remains synthetic.

## Latest source and profile compatibility

The baseline is the newest relevant local Q280 implementation found in the worktree audit: tip **`3c46bc90ab71551fe5c223b25ac96080b34c8169`**, implementation **`62b0e01e`**. It was rechecked during this run. It is newer than the integrated Q260 path and remains unmerged/unregistered. This experiment adds only test instrumentation, a timed wrapper checked against the unchanged builder, and an explicit test-only run identity. No production protocol, calibration invariant, admission gate or registration was changed.

The synthetic measurement uses **W16R2, Q280, rate 1/2**. The complete trained measurement uses the **R13 Shieldstral profile, Q256**, executed by that latest source. W16R2 full-stack loading refused the trained model's differing layer lookup-plane counts; no common supported gate choice makes all 26 identical under the existing API. Using R13 preserves the actual model arithmetic and all checks. It would be incorrect to label the trained numbers as demonstrated W16R2/Q280-profile throughput. [Exact compatibility evidence](w16_trained_compatibility.md).

A separate **one-layer trained W16R2/Q280** diagnostic succeeded without further source changes: four verified receipts, an altered-frame rejection, and exact layer-zero output parity. Its warm medians were **0.572 s** forward/witness, **0.479 s** proof call and **1.150 s** through storage. This demonstrates that real dense weights work on that profile for this layer; it does not resolve heterogeneous full-stack admission or support multiplying the result by 26.

The model is the local public `mistralai/Shieldstral-1.0-3B` export, source revision `003ec7e2b0bab5f0e6307edbaf186fa5822b76f5`, profile SHA-256 `2ba468f98085caf1136f27cf66220f93d8e316acb8dbae7e98f9eb68347f05a0`. The 26 text blocks are the measured scope; the checkpoint's total parameter count is not a claim that every checkpoint component was proved. Strict checkpoint/tied-tensor authentication passed using an existing exact local checkpoint through the supported `ZK60_MODELS` override. No model download or recalibration was needed.

V1 binary SHA-256: `1291415b0dfa8b58914d97c234c59cd89a4f8a524a02a7f18fcf1efc29f3d1c7` (synthetic and toy timings). V2: `ae19bdf6fa6977fa25d8a80fb1822e27733700886fc988c2ca87b7a318c96fa3` (trained timings). V2 corrects an instrumentation-only mix-up between global and layer-zero calibration and adds its regression test. Both binaries and exact source versions are retained. [Source deltas](prover_candidate/SOURCE_DELTA_v2.json), [attempts including failures](ATTEMPTS.md).

## What hiding the weights would cost

The fast full-block verifier takes `BlockPublic` containing the actual attention, norm and FFN weights; its layout explicitly says P1, public weights, no W commitment. Hiding weights therefore changes the proof relation and verifier, not just a visibility flag. It needs masked weight commitments, private-weight matrix-product checks/openings and linkage to an approved model. Reusing a commitment can move work offline only under a reviewed masking/reuse and anti-rollback scheme; the repository's storage components do not supply that full protocol. [Detailed source audit](weight_privacy.md).

We measured the **repaired experimental T32/d16/f16 FFN**, CPU, Q256, rate 1/8, with identical witnesses, fresh OS randomness and endpoint owners, no weight cache, one warmup pair and ten alternating measured pairs. All 22 wire proofs verified; four repaired wire/adversarial/mask controls also passed.

| Tiny FFN mode | Median proof-ready time | Receipt bytes |
|---|---:|---:|
| Public weights (P1) | 56.131 ms | 5,029,244 |
| Fresh private weights (P3) | 57.068 ms | 5,066,204 |

Paired P3-minus-P1 differences ranged **-3.437 to 3.893 ms**. The median paired delta was **0.212 ms**, smaller than the observed timing spread. No full-model percentage follows: this FFN is tiny, has no attention, and even its P1 baseline already commits W, unlike the fast full-block path. The experimental repair is not full-model privacy acceptance or a complete nonlinear-transcript hiding theorem.

The old archived 485.33/499.04-second P1/P3 comparison belongs to a legacy FFN path with a documented weight-disclosure defect. Its +2.82% is **not** a valid estimate for adding weight hiding here. The current complete-model private-weight latency remains unmeasured because the matching implementation is absent.

## Fair comparison with FlashProve

FlashProve's [pinned performance guide](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/guide/performance.md) reports **17.41 ± 0.15 positions/s** at batch 1 and **111.23 ± 0.92** at batch 24, with masking enabled, on one H100 80GB and 24 host CPUs. It proves a 1,024-position Maverick prefill/next-token statement, a different model, context, arithmetic and privacy scope. These are the authors' reported results, not a local reproduction or a privacy test.

Batch 1 takes about **58.8 s**; batch 24's **9.2 s/request** is amortized work while the actual batch waits about **221–226 s**, before verification and queueing. Reported steady rates exclude startup and about **39 minutes of offline weight commitment**. The full H100/Linux workload and required host memory are unavailable on this Mac. Its published 71–93× serving-baseline ratios use different hardware normalization and FP8 vLLM arithmetic, so the local ratios above cannot establish which prover is faster by a normalized multiplier.

The earlier inferred approximately 9 positions/s local figure was not a direct complete forward-to-proof clock. These experiments supersede it with explicit complete clocks. Our earlier 20–23 figure also excluded execution/witness preparation and did not hide weights. Comparing either directly with FlashProve's online private-weight rate would conflate both scope and privacy.

## Reproduction and limits

- Machine: M3 Ultra, 32 CPU cores, 80 GPU cores, 256 GiB unified memory. Native runs use 16 Rayon threads, six D55 proof workers and six verification workers; Metal is required, with no silent CPU fallback. Small repaired FFN runs are explicitly CPU.
- Every heavy leaf is serialized by the repository resource guard; plans pin source/binaries, and guard records plus host process telemetry are retained. Other pre-existing Mac work was not stopped. These are shared-host exploratory timings; close repetitions do not certify an unloaded box.
- Every native sample verified in memory and from persisted bytes, with matching frame hashes. The first sample of each workload also rejected an altered fork frame. Verification uses the public verifier in the same process, not a fresh verifier process. Final residual bytes and every layer hash were checked independently. Successfully verified large frames were removed by the documented harness; their hashes, sizes and timing records remain. Failed attempts are retained.
- D55's real-content acceptance flag remains false. All receipts are public-fixture test artifacts marked not for publication. Numerical correctness and timing do not grant privacy/profile acceptance. No production deployment, merge, model change or security claim resulted from this experiment.
- `python3 analyze.py` validates completion, timing accounting and all-layer parity and writes [analysis.json](analysis.json). `python3 write_report.py` renders this report. Exact commands/environments are in `plans/`; completion and raw logs are in `jobs/`. [Attempt ledger](ATTEMPTS.md) explains the retained failures.
