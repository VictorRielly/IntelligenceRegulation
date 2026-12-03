# D101 Target 3b — first-W2 terminal-pair census and gate

This candidate compiles terminal pair fusion into `PendingSwitch::batch_next_using`, the paired-block first-W2 path shared by the prover and verifier. The separate joint-boundary `batch_from_source` monomorphization maintains the current recursion. Later tower transitions do not call this kernel. In a full two-leaf intersection, the right value is `scale*x` and the left value is `scale−right`, with the same additions in the same order as the parent. Clipped singletons and every higher level stay in the old recursion. This implementation changes no draws or weights and removes no field arithmetic. It removes two terminal calls and the generic two-way split per full sibling pair. Compiler branch overhead on nonterminal nodes is part of what the A/B tests must resolve.

Build and run the existing `bat_kernel::tests` with `RAYON_NUM_THREADS=1`, `3`, and `8` in separate admitted processes. The exhaustive small intersection test compares fused and parent weights to the frozen pre-1b implementation, with canonical zero, one, and arbitrary near-modulus values. The tiled test compares both paths to dense direct tensor evaluation and includes duplicate and overlapping terms, off-alignment, singleton/clipped pairs, constants and a short final tile. No dependency or test-only environment switch is added to the production crate.

## Census only

Separately from timing, run a pinned source overlay in a disposable parent and candidate checkout. Point `native_dir` at `ops/zkp-mvp/gpu-metal/wide/row_fold/native` in each checkout and pass its actual file hashes. Install the two overlay files in that disposable census build only. Use the exact J/J31 admitted fixture and record source and binary identities.

```sh
"$PY" -B "$t3b_recipes/census_overlay.py" "$arm" "$native_dir" "$census_out" \
    --bat-sha256 "$bat_sha256" --kernel-sha256 "$bat_kernel_sha256"
```

Each first W2 call emits one `D101_T3B_FIRST_W2` line. Sum its seven counters per request and side, with normal fixture metadata to distinguish proving from verification. Require the same static census between parent and candidate and between matching prove/verify scopes. On the candidate the overlay counts actual fused-branch executions, combines them once per tile, and asserts that the observed count equals the independent geometric prediction. It does not merely report that the branch is eligible. Require nonzero observed pairs on `/1`, `/2`, J and J31, and no optimized calls on W16R2. This diagnostic build is not the timing arm.

- `t3b_first_w2_terms` counts the ordered terms, including constants and duplicates. `t3b_first_w2_term_tile_intersections` counts every non-empty term/tile intersection, including constants.
- `t3b_first_w2_tensor_leaves` counts only positive-depth tensor leaves. `t3b_first_w2_full_sibling_pairs` counts pairs whose two terminal leaves are in the same tile, with repetitions counted independently. For intersection `[lo,hi)` relative to the term, its contribution is `max(0, floor(hi/2)−ceil(lo/2))`.
- `t3b_first_w2_clipped_terminal_singletons` is the excess of tensor leaves over twice the full-pair count. Aligned native cubes should have no clipped terminal singletons, while the generic test deliberately exercises them. `t3b_first_w2_observed_fused_pairs` is zero on the parent and reports actual candidate executions. `t3b_first_w2_removed_terminal_visits` is twice the observed count. These are traversal counts, not retired CPU instructions.

Use the established exclusive `w2_bat_claim_terms` first-W2 scope for timing with the census removed. Keep later BAT and NTT scopes distinct. Apply the predeclared **5% and outside-spread** first-W2 improvement on both sides on both profiles, exact five-profile 146/146 frame and 15/15 refusal parity, and no end-to-end regression outside spread. Do not combine 3a and 3b in an A/B comparison. Pin the actual integrated parent and use whichever 3a decision has already been made.
