# Shieldstral 3B proving time on the same 52-token request

**29 November 2026 · M3 Ultra · 26 trained blocks · T128 · public garden fixture and sexual policy**

The installed W16R2 profile took **11.308 s** to prove the request. W16B1 took **12.423 s**. A separate native process verified each complete receipt with Metal disabled, returned the original verdict and reported 97 bits. Both proofs dispatched **all 52 block A/H commitments to Metal**. The original compact W16B6B/1 run took **611.750 s** for the same proof-generation interval. Its 2,471 MiB peak GPU memory establishes use of the device somewhere in that process. Individual W16B6B phases require the matched instrumented run. [Measured baseline rows and guard records](BASELINE_PHASES.json) · [Frozen W16B6B run](TRAINED_RESULT.json)

| Scope and phase | W16R2, seconds | W16B1, seconds | Frozen W16B6B/1, seconds | Execution in the measured baseline pair |
| --- | ---: | ---: | ---: | --- |
| Input and output endpoints | 0.096 | 0.097 | — | Host and Metal. Four device commits and five sparse opening folds per request |
| Sequential boundary work | 0.182 | 0.191 | — | Host and Metal. All 27 commits and 27 opening folds ran on the device. Fused RS ran on 27 W16R2 and zero W16B1 boundaries |
| Block cores, all 26 | 9.304 | 9.975 | — | Host and Metal. Detail below |
| Sealing, dispatch and remaining time outside stages | 1.726 | 2.160 | — | Wall-clock remainder outside the 28 timed stages |
| **Total proof generation** | **11.308** | **12.423** | **611.750** | Same native timer |
| ↳ Source A commitments | 0.560 (0.022/block) | 0.592 (0.023/block) | — | 26 successful fused Metal commits in each run, plus host work |
| ↳ Source H commitments | 0.555 (0.021/block) | 0.578 (0.022/block) | — | 26 successful fused Metal commits in each run, plus host work |
| ↳ Slot arguments | 3.373 (0.130/block) | 3.603 (0.139/block) | — | 598 timed slots each. Metal batched 3,609 and 3,632 rounds respectively. Host work is included |
| ↳ M commitment and opening | 0.072 (0.003/block) | 0.078 (0.003/block) | — | Host mask implementation |
| ↳ A/H openings | 0.648 (0.025/block) | 0.674 (0.026/block) | — | 52 Metal sparse folds in each run. The compact profile uses its own CPU tower |
| ↳ Other block work | 4.097 (0.158/block) | 4.449 (0.171/block) | — | Includes data preparation, frame submission and time outside block phase marks |
| Native command including setup | 46.762 | 46.641 | 646.706 | Includes model loading and work outside the proof timer |
| Guarded process wall | 47.275 | 47.699 | 646.833 | Includes wrapper and native command, excludes guard queue |
| CPU guest proof verification | 6.553 | 6.080 | 43.452 | Fresh native process with Metal disabled |
| Proof bytes | 669,561,472 | 659,442,304 | 45,808,552 | 28 native frames each |

Indented rows partition the block-core subtotal. Displayed values are rounded. The source records sum to each native proof timer. The boundary total includes B0’s commitment inside IN-C and the final opening inside OUT-C, both subtracted from the endpoint rows. Each timed block has 23 slot marks. Host-side construction of lookup witness and helper rows belongs to other block work. The reported Rayon setting was **8 CPU threads** in every run. Counts are successful backend operations within the elapsed intervals; the experiment did not sample the number of busy CPU workers per interval. W16B6B’s measured single-block component split on generated inputs is available separately. [Matched phase counters](phase_results.py) · [Component timings](TOWER_RESULT.json)

Both baseline binaries used the release hashline classifier, `gpu-metal`, the offline lockfile and three Cargo build jobs. Apart from the W16B1 boundary/profile patch they used the same local native sources and timing patch. Runtime settings matched the frozen compact prover, including `HL_GPU=1`, `HL_GPU_REQUIRED=0`, host fast paths, batched sumcheck and sparse fold. The matched pair also enabled the public phase clock. The runner retokenized the pinned text and checked all 52 saved activation-plane digests before each proof. W16R2 proof/verify guards were `b07a06bdde8f` and `ba7ec5553a7c`; W16B1 guards were `7577a20d6e85` and `204b9bb9f1be`. An initial W16R2 preflight refused the requested owner-directory placement before any proof. The measurements use the corrected public/owner directory layout. [Benchmark runner](run_baselines.py) · [Instrumentation](phase_overlay.py) · [Public measurements](BASELINE_PHASES.json)

The historical W16B1 comparison had 11.461 s of proof generation and 46.189 s of native command time. Against that run, W16B6B/1 cost **53.38×** as much for proving and **14.00×** as much end to end. Against the new W16B1 timing it cost **49.24×** as much for proving. Each is a single-run observation. [Earlier run and timing scopes](TEST_REPORT.md)
