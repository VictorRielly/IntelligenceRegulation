# FlashProve compared with our latest Mac prover

**Follow-up:** the authorized runtime experiments and private-weight audit are in [the November 4 runtime report](../flashprove_runtime_20261104/REPORT.md). That report supersedes the unmeasured Q280 row and the inferred approximately 9 positions/s accounting below. In particular, the current accelerated full-block prover exposes weights; its matching private-weight full-stack implementation is absent. The repository's repaired P3 experiment is a small FFN circuit, not a full-stack mode.

Research completed November 4, 2026. This comparison uses the latest relevant local implementation found, including an unmerged Q280 worktree and its completed November 3 validation logs. It does not treat the older laptop prover, an old CLI executable, or the Q260 timing fixture as our latest implementation.

Anthropic's release is [FlashProve](https://github.com/anthropics/FlashProve), announced [November 2](https://www.anthropic.com/research/provable-inference). The inspected release is version 0.16.0, commit `9e2bdd8ff5bf9c62f18263d7dac189b0400b260c`, Apache 2.0. It is a research artifact that the authors say they are not maintaining. We retained 23 selected upstream files, verified their Git blob hashes against that commit, and saved a [source manifest](upstream_source_manifest.json).

The main conclusions are:

- Our recent progress materially changes the comparison: W16 range lookups, D55 concurrent block proofs, Metal sumcheck batching, and D59 rate-1/2 commitments are already present. FlashProve does not reveal that we simply forgot those broad ideas.
- The historical **77×** number is reproducible, but it is an October laptop-CPU comparison. FlashProve's roughly **71–93×** figures are H100 GPU-time comparisons with different models, numerical formats, batching and proof scope. Their numerical similarity does not establish equivalent efficiency.
- FlashProve offers concrete ideas for exact integer GPU products, smaller commitment openings, and reusable private-weight commitments. The first local priority remains timing and accelerating the actual witness/forward computation.
- The privacy goals differ. FlashProve exposes prompt/response to the verifier and hides weights; our P1 requires private input/output, with public weights permitted. Our classifier deliberately reveals a verdict. Neither system's integer correctness claim establishes equality with ordinary floating-point inference.

## Which local version this comparison uses

| Local state | What was verified | How it is used here |
|---|---|---|
| Main checkout `104183c7` | November 3 D55 gate records; runtime source clean in the inspected paths; W16R2 still Q260 | Integrated source and acceptance state |
| Q280 candidate `3c46bc90`, implementation `62b0e01e` | Existing binary SHA-256 `fd00944450c96682db47fa67aa521c907314343036e1347c80f01f11cee66dac`; Q/pads 280 and production counter fixes | **Latest relevant local implementation baseline** |
| Q280 validation | Targeted CPU 248 passed/0 failed; Metal 134/0; matching goldens. Later full run 898 passed, 3 documented known failures, 92 ignored | Completed evidence, including uncommitted logs newer than the README |
| Q260 W16R2 + D55 timing | Retained synthetic T128 benchmark, approximately 22.9 positions/s on the proof-call timer | Latest inspected speed evidence, expressly **not a Q280 measurement** |

The Q280 full-test wrapper returned zero after checking the expected failure set; the raw Rust suite returned 101. This is not an all-tests-pass claim. Q280 remains unmerged and unregistered, and the runtime privacy/registration conditions remain separate from numerical correctness tests. The Q280 executable is a test/prover binary, not evidence that the installed production CLI has been upgraded.

The audit checked runtime-source status across all 16 in-repository worktrees and inspected relevant branches, binaries and logs. It found no uncommitted changes in those runtime source directories. No current trained 8B Mac complete-stack throughput record was verified in the inspected latest lanes; synthetic or old laptop logs must not fill that gap. Full provenance and limitations: [local runtime audit](local_runtime.md), [snapshot](local_runtime_latest_snapshot.json).

## Runtime: what the retained numbers actually measure

| System and workload | Rate / time | Clock and statement |
|---|---:|---|
| Our historical laptop CPU, trained Llama-3-8B, T128, 32 blocks | 432.539 s; 0.296 positions/s | Includes runtime sealing, witnesses and proving; excludes embedding, final norm, head and token selection |
| Our M3 Ultra, Q260 W16R2 + D55, synthetic 8B-shaped T128 stack, six forks | 5.579 s; **22.94 positions/s** best retained sample | Proof call only; witnesses and initial serial chain are outside the timer |
| Same Mac fixture, untimed residual allocated to each call | Approximately **9 positions/s** | Inferred warm accounting, not a directly timed trained end-to-end request; initial chain/setup is still separate |
| Our latest Q280 candidate | **No new controlled rate established** | Implementation and validation advanced beyond the timing above |
| FlashProve, Maverick, T1024, batch 1, one H100 80GB | **17.41 ± 0.15 positions/s**, 58.796 ± 0.50 s/request | Online prefill/proving; startup, offline commitment and response verification excluded |
| FlashProve, same model and GPU, batch 24 | **111.23 ± 0.92 positions/s**, 9.206 amortized s/request | Actual batch wait 220.7–225.9 s; main workload checks one next token per 1,024-position prompt |

FlashProve's rates are the authors' reported measurements, not measurements on this Mac. Its published benchmark uses a third-party 4-bit Maverick conversion, integer execution, 24 host CPUs, and request batching. Maverick is a 400B-parameter MoE with about 17B active parameters per token; our dense 8B/T128 workload cannot be normalized by dividing total parameter counts. Prompt processing is not generated reply throughput. [Technical report](https://www.anthropic.com/document/flashprove-technical-report), [performance definitions](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/guide/performance.md).

The important batching distinction is that **9.2 seconds is amortized GPU time per request, not the time a user waits**. Batch 24 gains about 6.39× throughput relative to batch 1, while each request waits for the whole batch. Our six D55 forks instead overlap blocks within one request. These are different schedules.

Additional operational figures matter when judging deployment costs:

| FlashProve published quantity | Value and qualification |
|---|---|
| Five-batch rate including startup | 103.60 ± 0.84 positions/s; still excludes serving-script verification |
| Offline commitment | About 39 minutes; amortizing it over the first 1,000 requests gives 88.81 ± 0.46 positions/s |
| Proof size | 18.78 MB average; client key + leaf files 6.24 MB per commitment, excluding configuration files |
| C++ verification | About 21 seconds on one thread; 17.07 seconds at 24 threads on the reported machine |
| Host memory | 269.7 GB while serving; 299.6 GB while committing; full-model script requires 330 GB available |
| Whole stored replies under clipped-gap policy | 108.67 all-position tokens/s, or 39.1 reply tokens/s; selected stored replies, no live generation engine |

These are distinct configurations and clocks, not additive components of a single rerun. The release's largest batch, 64, is near the H100's memory limit and is not its recommended reliable 80GB setting. The full supported prover is an H100/Linux/CUDA workload, so a full reproduction on this 256GB Mac is not available. [Recorded figures](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/docs/figures.tsv), [build requirements](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/prover/docs/build.md).

Our Q260 fixture's receipt is **790.844 MB**, with 2.38 seconds of six-thread verification. FlashProve's reported receipt is much smaller on its different workload. This makes opening compression worth investigating, but does not establish a normalized size or verifier-speed multiplier. Q280 increases counted block bytes by about 3.52%; do not silently reuse Q260's receipt measurement for it. [Local evidence](local_runtime.md).

### Resolving the 77× question

The local raw logs reproduce:

```text
Q8 Ollama median CPU prefill = 22.767463535 positions/s
Normalized 128-position forward time = 128 / 22.767463535 = 5.622057978 s
Historical trained block-stack proof = 432.539 s
Ratio = 432.539 / 5.622057978 = 76.936×
```

The Q8 prompts actually contained 103–104 positions, so the denominator is normalized, not an exact 128-position measurement. Its activation/nonlinearity arithmetic also differs from our exact integer model. At T32 the same dataset gives approximately 100.6×, so 77× was never a universal upper bound. [Arithmetic and source hashes](local_runtime_arithmetic.json).

FlashProve calculates **71.4×** versus batch-24 prefill and **93.0×** versus the highest baseline load tried, normalized per GPU. The baseline is stock vLLM's FP8 model on eight H100s, measured separately. These exclude startup/commitment and do not normalize host resources. No current matched inference denominator exists in the inspected Q280 evidence. Consequently, **we cannot establish the current Mac overhead ratio or declare parity from 77 versus 71–93**. [Upstream cost definition](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/guide/performance.md), [retained upstream rows and calculations](external_runtime_evidence.json).

The public repository lacks the primary timed-run records and program checksums needed to audit those headline measurements independently. Its measurement driver can produce new runs of the same kind, but does not reproduce the original evidence. This is a provenance limitation, not a claim that the reported numbers are false. [Reproduction limits](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/docs/limits.md).

## Optimizations: overlap and useful differences

| Mechanism | Latest local position | What FlashProve adds |
|---|---|---|
| Goldilocks field arithmetic | Already uses the 64-bit Goldilocks field, quadratic extension | Same base field, cubic extension; no evidence for a 31-bit migration |
| Masked sumchecks and GPU scheduling | Already masked; Metal batches rounds with CPU challenge replay | Gram-matrix folding can compute several rounds after fewer large-table reads |
| Commitment rate | D59 rate 1/2 already implemented; latest candidate Q280 | Recursive fold-and-hop/code switching, out-of-domain samples and list-decoding analysis |
| Lookup/range work | W16 wider tagged checks already reduce committed words | Probabilistic matrix smallness checks could reduce per-element work; require a new analysis |
| Exact products | Existing deferred reductions and optimized folds | Signed-byte decomposition into exact INT8 Tensor Core GEMMs with bounded INT32 accumulation and modular recombination |
| Concurrency | D55 forks one request's blocks | Cross-request batching shares expensive private-weight opening work |
| Private weights and MoE | Current compared accuracy path has public dense weights | Reusable masked anchor/leaf commitments, finite reuse budgets and hidden expert routing |

Sources and code-level detail: [architecture audit](architecture.md), upstream [protocol](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/docs/protocol.md), [field](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/blocks/field/field.h), [exact GPU products](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/prover/engine/products.cuh), and [Gram folding](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/prover/engine/fold.cuh).

There is no isolated upstream ablation that gives a transferable speed multiplier for each idea. In particular, H100 Tensor Core code is not directly a Metal optimization, MoE sparsity offers no corresponding dense-layer saving, and changing the extension or commitment analysis is not a byte-preserving patch. Our previous no-gain Gruen zero-check experiment should be retained; the Gram/PCS hotspot is a different potential application.

## How the proofs differ

| Question | FlashProve | Our latest native line |
|---|---|---|
| Which secrets? | Intended private weights, intermediate values and routing; verifier knows tokens and architecture | P1 private content/endpoints/intermediates, public weights allowed; classifier verdict intentionally public; P3 adds weights |
| What output statement? | Exact policy checks the integer model's greedy choice at selected positions; clipped-gap policy only checks configured score limits | Exact integer relations; timed block-stack path omits token-I/O; separate next-token/classifier profiles add those relations |
| Formal evidence? | Substantial Lean protocol proofs and a Lean verifier | Internal analyses, numerical error accounting, adversarial controls, privacy gates and named accepted CPU artifacts |
| Implementation coverage? | C++/CUDA equivalence to Lean is tested, not formally proved | No equivalent machine-checked theorem for the full Rust/Metal implementation |
| Security figure? | Lean soundness approximately `q / 2^124 + 2^-101`, under its stated assumptions | Latest Q280 recount about `2^-97.779` for the 8B/T128 whole run, under its local accounting |

The last row compares different mathematical quantities. Neither “128 versus 97” nor “96 versus 97” establishes stronger deployed security. FlashProve's printed target counts proof of work; its query-dependent theorem is not a fixed 128-bit guarantee. Its compiled completeness/ZK theorems cover exact-match, one commitment and one request per proof within stated budgets, not its batch serving path or whole-proof hiding under clipped gap. The executable Lean path also has parsing/compiler trust boundaries. [Actual theorem scope](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/lean/THEOREM.md), [printed accounting](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/verifier/docs/output.md).

Clipped gap is an important product distinction: accepting a reply within score limits is weaker than proving it was the exact greedy output, and neither checks a sampling seed/distribution. The release reports that none of 96 scored replies from either of two ordinary serving engines matched every integer-model greedy token. Its compatibility policy is therefore consequential, rather than cosmetic. [Policy and arithmetic limits](https://github.com/anthropics/FlashProve/blob/9e2bdd8ff5bf9c62f18263d7dac189b0400b260c/guide/known-limits.md).

Our accepted privacy statements must also retain their artifact scope: D58 covers named Shieldstral CPU builds and policies, D36 named TinyLlama next-token CPU freezes. They do not automatically accept W16R2/Metal. D55's real-content flag remains false even after the merged gate records. See the [guarantees audit](guarantees.md) for acceptance conditions, hiding assumptions, model identity and the distinction from our separate Groth16/zkVM lane.

## What to do next

1. **Measure the latest candidate with a complete trained-request clock.** Pin source/binary, measure initial forward, witness expansion, proof, serialization and verification separately, and report startup-inclusive and steady costs. Use a matched optimized inference baseline. This resolves the largest current comparison uncertainty.
2. **Prioritize exact witness acceleration.** The retained fixture allocates about 8.6 untimed seconds per call versus 5.6 seconds of proof. That inference motivates direct profiling; it is not a trained-model measurement. H124's exact SIMD/GPU path is already identified locally. Preserve integer results and range refusals.
3. **Prototype exact byte-GEMM where profiling justifies it.** Include packing, reuse, overflow bounds and recombination. Retain a reference path and extreme-value controls. No speed gain on our Mac or a 5090 has yet been measured.
4. **Design recursive openings to reduce receipt size.** Start with a current receipt component census, then specify masking, out-of-domain checks and composition. This is a protocol/profile project; no local size reduction is promised yet.
5. **Treat private-weight reuse and probabilistic range checks as separate research changes.** The former helps P3 and needs anti-rollback reuse accounting; the latter needs integer no-wrap, completeness and refusal-leakage analysis. Neither should silently weaken P1 or exact output claims.

The comparison is complete as a source-and-evidence review. New benchmarks, implementation experiments and an independent security audit are follow-up work. No builds, heavy proof jobs, source modifications, registration changes, merges or publication were performed. The existing source and results remain intact for continuation after the reset.
