# D101 A/H subphase diagnostic

**The next target is W2 BAT claim-weight assembly.** In a guarded post-merge J31 diagnostic, building claim weights took **5.038 s proving and 5.238 s verifying**. That was 45% and 87% of the compact opening, including the wire codec. The code already distributes this work across Rayon tiles, but Target 1 left its arithmetic intact. The small gain is not evidence that the remaining work is necessarily serial.

The clocks cover the public synthetic 32-block 8B-shaped T128 fixture at merged `4d87eaa10142e2d2cfdddc5984c30adcbefdfb24`, with one lane and one fork worker. The prover used the existing Metal backends and the verifier used the existing CPU path. One excluded warmup and one measured request each produced 34 frames and verified after native reread. The shared guard `1f0b715b8047` exited 0 with 38 clean contention samples. This is a ranking from one measured request, not a speedup experiment or a trained 8B result.

| Disjoint wall-time bucket, seconds | Prove | Verify |
| --- | ---: | ---: |
| BAT claim-weight assembly | 5.038 | 5.238 |
| Other BAT, including NTT | 0.242 | 0.557 |
| First fold work outside transcript | 3.607 | <0.001 |
| Later fold preparation, contraction and shrinking | 0.443 | 0.083 |
| Oracle commitments, hashing, Merkle builds and opening extraction | 1.741 | — |
| Parallel path, column and BASE replay walks | 0.025 | 0.045 |
| Instrumented transcript work | 0.011 | 0.010 |
| Compact wire encode or decode | 0.120 | 0.100 |
| Other work in the root, including frees and wrapper overhead | 0.081 | 0.011 |
| **Total, including wire** | **11.308** | **6.045** |

The original D100-style scope excludes the wire codec. It independently recorded 11.184 s / 5.940 s and 59.017 / 46.131 process core-seconds. It saw 1.885 seconds of traced Metal execution for proving and none for verification. The new tower scopes differed from the old clocks by 3.0 ms and 3.1 ms across the 32 blocks. Worker intervals for leaf hashing, Merkle paths and field replay are recorded separately. They sum per-worker elapsed time and are never added to the wall-time table.

## Attribution and proposed change

- The first large W2 BAT spends its claim time in `wide/row_fold/native/bat.rs:182–206`. All later BAT work, including its transforms and coefficient updates, takes only 0.136 s proving and 0.101 s verifying. Even if charged entirely against the shared claim timer, W2 claim assembly accounts for at least **4.902 s and 5.137 s**. This bound does not assume that the inclusive later timer is additive.
- The expensive loop in `wide/row_fold/native/bat_kernel.rs:93–134` clips each ordered claim term to an output tile, then walks the equality tensor. Where both children intersect, it computes `scale * (1-x)` and `scale * x` as two field multiplications. Compute `right = scale * x` once and use `left = scale - right`. For one-child intersections, keep the existing direct product. This removes one full extension-field multiplication per branching node without allocating a tensor table, changing tile or term order, changing a field value, or changing any draw, opening order or wire byte. Exact canonical field arithmetic makes the re-association valid. This is a proposal, not a shipped change.
- A complete (n)-leaf tensor uses (2n-2) child multiplications today. The proposal uses (n-1) multiplications plus (n-1) subtractions. A **conditional** 25–35% reduction in the W2 claim timer would save about **1.2–1.8 s** on each side in this fixture, about 11–16% of proving and 21–31% of verification's tower wall. Branching, memory and per-tile overhead prevent treating the arithmetic count as a time measurement.
- Before taking it, compare the exact output weights against the current recursion at 1, 3 and 8 workers for off-alignment, tile clipping, overlaps, duplicate terms, canonical zero/one factors and arbitrary extension values. Require five-profile fixed-coin and exact refusal parity and repeat the quiet J and J31 prove/verify measurements. Drop the change if it drifts on correctness, or if the claim-work and whole-phase reduction do not beat measured noise on both sides. First-fold backend work remains the second prover target, not the verifier target.

[Machine-readable readback](SUBPHASES.json) · [Raw arithmetic timing table](subphases.tsv.gz) · [Reproduction](reproduce/RUNBOOK.md)
