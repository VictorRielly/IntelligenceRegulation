# Latest Mac source: H124 tiled products and timing boundaries

Read-only follow-up on November 4, 2026. Main tip examined: `740e454f898c2afbf17276e231c0ae7938dede17`; tiled-product implementation: `aec7e3e664fa1f1501411123aaa4ad8a01a49822`. This is newer than the isolated Q280 source used in [the completed direct runtime experiments](REPORT.md). Those earlier measurements and their source pins remain unchanged. This note reviews the newer owner's completed run; it does not claim another locally executed benchmark.

**The approximately 20 positions/second figure used public weights. The latest fast path still does.** Its layout explicitly says `P1 (weights public, no W commitment)`, `BlockPublic` contains the weight tensors, and `verify_core` takes those tensors. The D55 real-content privacy gate remains false. The presence of experimental P3 FFN and weight-storage components does not provide a hidden-weight mode for this full-transformer path. The [weight-privacy source audit](weight_privacy.md) and its conclusion still apply.

## Latest measured proof-call clocks

The owner's `results/zk60_h124_witness_20261104/d55_ab_tiled.log` reports a successful synthetic W16R2/Q280 run: 32 blocks, 128 positions, six proof workers, two warm passes, serial arm first in both passes, shared host.

| Quantity | Latest recorded result | Boundary |
|---|---:|---|
| Fork proof call, warm pass 0 | 5.736 s; 22.32 positions/s | Witnesses and statement prepared before the timer |
| Fork proof call, warm pass 1 | 5.278 s; 24.25 positions/s | Same boundary |
| Mean proof-call wall | 5.507 s; 23.24 positions/s | Two samples; no confidence interval |
| Fork verification | 2.71 s | Pass 0 only; outside proof timer |
| Fork receipt | 818,728,672 bytes | No durable-write or network clock |
| Setup | 9.1 s | Includes the initial dependent forward chain and fixture setup |

The source verifies only `p == 0` in each arm. Therefore the latest test's success must not be described as independent verification of every timed receipt. The earlier direct experiment did verify every timed sample, including persisted-byte readback, but that is separate evidence on its pinned source.

## Why the inferred 8.4 seconds is not a fresh-request latency measurement

The owner's README computes about 3.09 seconds of witness work per call by subtracting setup, timed proof calls and two verifications from the rounded total, then dividing by five calls. Adding the best proof call gives about 8.4 seconds, or 15.3 positions/s. These are **inferred** quantities.

There is an additional scope limitation visible in `run_fork_tests.rs:1882`: setup executes the entire dependent chain and saves every layer input in `xs`. The subsequent `witnesses` closure rebuilds the 32 witnesses concurrently from those already known layer inputs. Thus its per-call remainder excludes discovering the dependent intermediate values for a new request. Setup also includes other work, so its whole 9.1 seconds cannot simply be added as a measured per-request forward cost. Statement preparation and allocation/bookkeeping can remain in the subtraction residual too.

A direct timer around fresh input → dependent forward → witness construction → proof encoding is still needed on this new implementation before calling a number its fresh-request latency. Durable storage, verification and transfer require separate clocks. The earlier 27.245-second synthetic durable clock and 31.7–31.8-second trained clocks remain measurements of the earlier pinned implementation; they must not be presented as the latest tiled implementation's latency. The source change is sufficient reason to repeat that direct harness in a future measurement tranche, without repeating the completed old-source run.

## Hidden-weight latency remains unmeasured at model scale

Hiding weights requires masked weight commitments, private weight-side matrix-product checks/openings, and linkage to an approved model. Some work might move into preprocessing if a reviewed reuse protocol supports it. This changes the proof construction; there is no matching full-stack P3 benchmark to time today.

The completed repaired tiny-FFN experiment measured P1/P3 medians of 56.131/57.068 ms over ten alternating pairs; the paired median difference was 0.212 ms and lay within the observed spread. Its tiny geometry, missing attention and P1 baseline that already commits weights prevent extrapolation to this fast no-W-commitment stack. The archived legacy +2.82% figure belongs to a defective older privacy path and is not a valid estimate.

No whole-model private-weight percentage or seconds penalty is established. These clocks count positions in a fixed prefill/block workload, not autoregressively generated reply tokens. Source and log hashes for this follow-up are in `H124_TILED_SOURCE_AUDIT_20261104.json`.
