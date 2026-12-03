# Target 3b first-W2 terminal-pair fusion

**Measurement recommendation — KILL Target 3b.** Keep the existing first-W2 implementation. The candidate exercised the fused branch on every compact profile and preserved all proof bytes and refusal results. Its trained J first-W2 gains ranged from 3.70% to 3.99% across the two sides and two orders. Synthetic J31 also missed the 5% requirement on reversed-order verification. This compares the gated integration `5a889c5abf92a8f028f0dce07eb012673a90cd2f` with its first parent `a276e5c7d5a76041dcdce96d1bc3587f520830ad` on this Metal host.

## Timing results

Each row pairs two window medians in parent-then-candidate and candidate-then-parent order. A positive percentage is a reduction. The spread is the larger absolute difference between the two parent medians or the two candidate medians. The registered decision requires a first-W2 reduction of at least 5% and a saving larger than that spread on both sides of both compact profiles, with no outside-spread opening or whole-call regression.

| Profile | Side | Mean parent W2 (s) | Mean candidate W2 (s) | First-order gain | Reversed-order gain | W2 spread (ms) | Opening gain | Whole-call gain |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| J | Prove | 1.920 | 1.846 | 3.70% | 3.99% | 7.1 | 1.68% | 0.86% |
| J | Verify | 4.160 | 3.998 | 3.88% | 3.92% | 2.1 | 3.08% | 1.74% |
| J31 | Prove | 2.453 | 2.314 | 5.91% | 5.44% | 19.7 | 1.59% | 0.74% |
| J31 | Verify | 2.471 | 2.336 | 6.00% | 4.94% | 38.0 | 4.42% | 3.23% |

Opening and whole-call gains use both observed window medians. The underlying records include warmup scope totals, each measured request, separate later BAT and NTT clocks, uninstrumented reference wall, CPU time and GPU timestamp coverage. [Paired comparisons](COMPARISON.json) · [Trained J](J.json) · [Synthetic J31](J31.json) · [Legacy W16R2](W16R2.json)

The 12 timing guards admitted 1,526 uncontested samples and independently verified 80 warm and measured receipts. Peak tracked RSS was 19.12 GiB and peak GPU memory was 6.08 GiB on this host. [Sources, fixture identity, binaries and build guards](SOURCES.json) · [Reproduction](reproduce/RUNBOOK.md)

The W16R2 negative control recorded zero first-W2 calls. Its pooled observed whole-request changes were 0.65% faster proving and 0.30% faster verifying. All opening and whole-request comparisons stayed within the allowed regression spread. The reversed-order trained J candidate guard `caa4f24955b2` completed native verification but one of its 153 samples reached 339.8% outside CPU against the 320% limit. The crossover uses its clean replacement `1fda7fd1188e`.

## Correctness and activation

All five intact fixed-coin proofs verified. The parent and candidate produced identical lengths and SHA-256 digests for every ordered frame. Each of three changes to each receipt produced the same damaged-frame digest and exact verifier error. Both counted builds also matched their ordinary counterparts. [Ordinary comparison](PARITY.json) · [Counted parent comparison](PARENT_CENSUS_PARITY.json) · [Counted candidate comparison](CANDIDATE_CENSUS_PARITY.json)

The candidate counted each execution of the branch that combines two sibling leaves, separately during proof generation and intact verification. Each side produced the totals below. The parent recorded zero fused pairs on every profile. The candidate's measured totals matched the independent count from term/tile geometry. A fused pair removes two terminal recursive visits. [Per-block counters and log identities](CENSUS.json)

| Profile | First-W2 calls per side | Actual fused pairs per side | Terminal visits removed per side | Intact frames | Matching refusals |
| --- | ---: | ---: | ---: | ---: | ---: |
| Trained W16R2 | 0 | 0 | 0 | 28 | 3 |
| Trained `/1` | 26 | 1,154,989,056 | 2,309,978,112 | 28 | 3 |
| Trained `/2` | 26 | 1,154,989,056 | 2,309,978,112 | 28 | 3 |
| Trained J | 26 | 1,154,989,056 | 2,309,978,112 | 28 | 3 |
| Synthetic J31 | 32 | 1,421,524,992 | 2,843,049,984 | 34 | 3 |

The parent used native compute guard `3d426cfbfe5f` for the count. The ordinary and counted candidates used `7f8c3c3e6291` and `803cb8e30306`. The ordinary parent reused `e825546dfb95` after matching the pinned native sources, the complete fixed-coin and refusal harnesses, both native binary digests and the five admitted log digests. The parent also recorded the actual Metal caller fields used to check Target 3a. [Caller geometry](PARENT_GEOMETRY.json)
