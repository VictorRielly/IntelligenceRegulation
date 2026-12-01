# B6a WP0 per-block results

The planned T128 spike passed the GPU limit at every W rate. Every rate
crossed the +15 ms host cutoff, including on the independently optimized
host build. The registered comparison returned no candidate for the
end-to-end set. [Measurement plan](WP0_MEASUREMENT_PLAN_20261124.md)

| W rate | GPU added, Sol | Host added, Sol | Host added, independent repeat | Host added, optimized build |
| --- | ---: | ---: | ---: | ---: |
| 1/8 | 2.71 ms | +103.37 ms | +102.81 ms | +44.38 ms |
| 1/4 | 0.84 ms | +124.64 ms | +99.07 ms | +37.66 ms |
| 1/2 | 0.68 ms | +139.14 ms | +108.97 ms | +35.78 ms |

Guard `00ca47952f72` exited 0 after 239 seconds. Each rate recorded seven
measured trials. Metal produced the same keyed leaves, sampled columns
and salted W root as the CPU tower. Each host trial verified its tower
through the same transcript and matched the dense and rational generator
claims. Removing the legacy absorbs saved a median 6.16 ms. The dominant
measured phases were BAT and the prover tower. The independent base
repeat used the same 332 source files and reached the same cutoff
at all rates. Its host medians differed from this run by up to 30.17 ms.
The optimized build changed `pcs/switch.rs` and `tower.rs`. It brought
the fastest host median to +35.78 ms, 20.78 ms above the cutoff.
[Sol raw log](qualification-wp0/attempt-00/measure.log) ·
[Sol guard and result](qualification-wp0/attempt-00/result.json) ·
[Independent base result](../../zk60_claude_review_20261116/b6a_wp0/qualification-wp0/attempt-00/result.json) ·
[Optimized result](../../zk60_claude_review_20261116/b6a_wp0/qualification-wp0-hostfix/attempt-00/result.json)

The test uses synthetic T128 source columns constructed before the
timed intervals. The host reading includes W preparation, salts and
the Merkle tree, BAT and tower work, and synchronous commit wall time
outside the timed device interval. Whole-receipt latency and verifier
throughput still need their separate comparison. The smaller, slower
profile remains a product decision.
[Existing core qualification](B6A_T32_CORE_20261124.md)
