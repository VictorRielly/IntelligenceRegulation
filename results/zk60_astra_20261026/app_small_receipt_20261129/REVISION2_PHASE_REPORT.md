# Where the tagged /2 proof spends its time

November 29, 2026 · Apple M3 Ultra · One 52-token trained Shieldstral 3B request · Eight Rayon workers

**Proving took 88.726 s. The 26 block towers accounted for 50.251 s, and constructing their A and H source commitments took another 26.753 s.** A separately built CPU guest verified the same 46,137,608-byte proof in **11.842 s**. Its largest measured operation was W2 batching inside the tower verifier, at 5.682 s. The guest read all 28 frames, returned `not-flagged` and reported the expected 97-bit development floor. [Full phase record, frame digests and executable hashes](REVISION2_PHASES.json)

## Same request as the qualification

| Metric | Original tagged qualification | Instrumented run |
| --- | ---: | ---: |
| Native proving | 88.437 s | 88.726 s |
| Prover command including setup | 123.407 s | 123.579 s |
| Independent CPU verification | 12.190 s | 11.842 s |
| Proof frames | 46,175,696 bytes | 46,137,608 bytes |
| Peak prover process RSS | 7.43 GiB | 7.56 GiB |
| Peak prover GPU memory | 3,032 MiB | 2,992 MiB |
| Peak CPU guest process RSS | 1.81 GiB | 1.81 GiB |

Both runs used the same installed model, public policy, 52 token IDs and 52 activation files. Each generated a proof with fresh randomness, which affects the overlap of authentication paths. The instrumented guest's guarded process took 43.978 s including setup. The new receipt's statement added 5,109 bytes. The 28 frame checksums, sizes and statement checksum were independently recomputed from the files after guest verification. [Tagged qualification](REVISION2_TRAINED_RESULT.json) · [Instrumented run](REVISION2_PHASES.json)

## Wall-time breakdown

The four rows partition each native timer. Boundary work at the two endpoints is charged to the boundary row. The remainder outside stages is the native timer minus the 28 stage intervals. It excludes the separate command setup time.

| Exclusive portion of the request | Prover | CPU guest |
| --- | ---: | ---: |
| Input and output endpoints, excluding boundary work | 0.108 s | 0.077 s |
| All 27 sequential boundaries | 0.259 s | 0.058 s |
| All 26 block cores, excluding boundary work | 86.185 s | 9.942 s |
| Native work outside stage intervals | 2.173 s | 1.765 s |
| **Total** | **88.726 s** | **11.842 s** |

The full block-stage timers, including their boundaries, ranged from 2.982 to 4.766 s on the prover, with a median of 3.205 s. On the guest they ranged from 0.363 to 0.434 s, with a median of 0.370 s. The JSON retains all 28 ordered stage times, all per-stage wide-encoder counters and aggregates of 598 slot intervals per side. [Stage and slot data](REVISION2_PHASES.json)

### Block operations

| Measured operation across all trained blocks | Prover | CPU guest |
| --- | ---: | ---: |
| Construct A source commitments | 12.348 s | — |
| Construct H source commitments | 14.405 s | — |
| Execute the 23 slot arguments per block | 4.606 s | 1.200 s |
| Commit or check M and its openings | 0.105 s | 0.090 s |
| Generate or check the attached towers | 50.251 s | 6.369 s |
| Encode or decode the tower wire format | 0.108 s | 0.085 s |

The first fold took **36.518 s** inside the 38.948 s first tower phase. Its first batching kernel took 19.718 s inside that fold. Source-tree salt generation took 5.651 s for A and 5.790 s for H. The W3 tree transform took 1.704 s. These inner timers are nested. The CPU guest's W2 batch accounted for 5.682 s of 6.369 s in its tower checks. [Nested timers by operation and tree role](REVISION2_PHASES.json)

| Tower phase | Prover | CPU guest operation | CPU guest |
| --- | ---: | --- | ---: |
| First fold, W2 commitment and queries | 38.948 s | First replay | 0.067 s |
| Batch W2 claims | 6.342 s | Batch W2 claims | 5.682 s |
| Fold W2 and open W3 | 3.551 s | W3 replay | 0.470 s |
| Batch W3 claims | 0.588 s | W4 replay | 0.040 s |
| Fold W3 and open W4 | 0.398 s | Final masked check | 0.104 s |
| Batch W4 claims | 0.055 s | | |
| Final masked check | 0.355 s | | |

The wide Metal encoder recorded 78 calls across 182 chunks, covering 3,796 rows, with zero fallbacks. The separate slot-table path recorded 286 declines to the host and zero resident hits on tagged /2. All Metal dispatch counters were zero on the no-Metal guest. The timing record includes process CPU seconds alongside elapsed seconds so multi-worker execution can be examined independently. [Device and worker counters](REVISION2_PHASES.json)

## What the timings say about the next tests

The 27 sequential boundary openings occupied **15,488,396 proof bytes**, while their measured proving and checking work occupied only **0.259 s** and **0.058 s**. Replacing these openings could reduce receipt size substantially. The joint design's added time and memory still require a native measurement. The first fold and A/H source commitments dominate this request's prover latency. [Receipt census](REVISION2_PHASES.json) · [Joint proof test criteria](JOINT_BOUNDARY_BUILD_PLAN.md)

D65 sets a target of at least 110 proved tokens/s for a complete private 8B forward pass on one GPU. Its stream clock includes witness work and requires verification of every receipt. This experiment used the 3B classifier. This single proof supplies latency and memory baselines. The matched installed-versus-small-receipt stream test follows the second speed gate and precedes the standalone joint-proof test. [Throughput clock and decision D85](../../../docs/zkmatrix-poc/ZK60_DECISIONS.md)

## Reproduce the measurement

The source is tag `w16b6b-dev-v2`, commit `e77e6cf4eeb479b6fc3f3631fab609e11239aa47`. Prover and guest sources were extracted separately. All 349 native files matched the qualified six-crate inventory before applying the 13-file timing patch. The prover linked Metal and the guest used a no-Metal build. Run the following in the repository's project Python environment with the installed public export and the qualified fixture directory. The runner obtains the resource guard for each build and native run. [Runner](profile_revision2.py) · [Clock patch](revision2_phase_clocks.patch)

```sh
lane=results/zk60_astra_20261026/app_small_receipt_20261129
work=$(mktemp -d)
python3 -IB "$lane/profile_revision2.py" prepare "$work"
python3 -IB "$lane/profile_revision2.py" build "$work"
python3 -IB "$lane/profile_revision2.py" prove "$work" --fixture "$fixture"
python3 -IB "$lane/profile_revision2.py" verify "$work" --fixture "$fixture"
python3 -IB "$lane/profile_revision2.py" summarize "$work"
```

The public record contains the four guard IDs, clock patch and tool checksums, hashes of the public fixture inputs, separate binary hashes and native-log hashes. The source timer for tower encoding covered 26 prover calls, and the corresponding decoding timer covered 26 guest calls. The receipt, binaries and captures are retained in private local scratch. [Reproducibility record](REVISION2_PHASES.json)
