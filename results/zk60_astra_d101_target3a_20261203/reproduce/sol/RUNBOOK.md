# D101 Target 3a measurement and sentinel recipes

Use the actually selected merged-tree first parent and candidate. Stage the normal fixed-coin three- and eight-billion controls for parent, candidate and a separate clean sentinel arm of the exact candidate. Use the existing five-profile native tests, fixture, guards and matching/error reader. Never instrument or replace the source in the primary production parity arms.

## Sentinel arm

Stage and extend controls as in `results/zk60_astra_d101_20261202/reproduce/RUNBOOK.md`. Apply `sentinel_overlay.py` to `ops/zkp-mvp/gpu-metal/hashline/src/gpu/metal_wide_commit.rs` in each staged `parity3-reference` and `parity8-reference` tree before the build. Use the authenticated **staged** preimage SHA-256 in each arm. The frozen three-billion fixed-coin overlay adds a D89-METAL statistics wrapper to this file, so only the eight-billion preimage equals the pristine candidate file. Verify the authenticated fixed-coin hunk produces the actual staged preimage, and verify that its application commutes with the sentinel overlay. The script is intentionally not a Cargo feature. It requires the expected source digest and writes a new file. Install that file at the staged Rust path and record both file digests and the resulting control source inventories. Never apply it to the shared tree or time this binary.

```sh
for size in 3 8; do
    rust_file="$sentinel_arm/parity$size-reference/ops/zkp-mvp/gpu-metal/hashline/src/gpu/metal_wide_commit.rs"
    if [ "$size" = 3 ]; then staged_sha256="$t3a_staged_3b_sha256"
    else staged_sha256="$t3a_staged_8b_sha256"; fi
    "$PY" -B "$t3a_recipes/sentinel_overlay.py" "$rust_file" "$rust_file.sentinel" \
        --expect-sha256 "$staged_sha256"
    mv "$rust_file.sentinel" "$rust_file"
done
```

Run the normal controls (`positive_controls.py build` and then `compute`) using the same build and compute admission as the production parity arms. Make fresh run dirs and record the binary, source inventory and guards. Run `check_controls.py` for production-vs-parent and sentinel-vs-production. Require all 146 frame lengths and digests, all intact verifier acceptances and all 15 damaged frame digests and exact error messages. Run the coverage reader against the sentinel arm and keep the admitted log hashes matched to the ordered frames record.

```sh
"$PY" -B "$t3a_recipes/check_sentinel.py" "$sentinel_arm" "$sentinel_coverage_json"
```

The scratch Rust overlay writes a nonzero value in each reserved host output slot before publication, black-boxes it, clears the logical length without releasing its storage, runs the same production append/download operations, asserts no sentinel remains in **every** returned Fp word and digest, then emits `D101_T3A_SENTINEL PASS`. No incomplete result is examined. The retained short-chunk path uses its ordinary zero initialization. This makes the host destination coverage auditable. It does not itself poison Metal kernel scratch or prove CUDA behavior. The native full-output comparison tests both the old and new Metal host downloads against independent CPU results on full/short chunks and rejects deliberately late noncanonical input.

Expect zero optimized A/H invocations on W16R2. The compact `/1`, `/2`, J selectors must cover at least 26 pairs, J31 at least 32, with equal A/H counts. For all four selectors the native source geometry is log 21, width `2^20`, and 275 pads per physical lane. A has `base_rows=36`, zero extra rows/prefix and 36 physical rows. H has `base_rows=40`, two extra lanes of the extension-valued mask, a 15-word extra prefix and 42 physical rows. The default 16-row chunks leave A/H short tails of **4/10** rows. Require these fields, encoded lengths and digest counts on every marker. If a build legitimately uses a different lane/chunk policy, record it and revise its expected counts explicitly before admitting the sentinel run.

## Observer arms

Apply `timing_overlay.py parent|candidate` to the respective staged timing file with its recorded hash, using the same isolation as for the sentinel arm. Store the observer-source hash and binary hash, and compare only matching pinned quiet crossovers. This overlay has no sentinel writes. Per returned source A/H commitment it emits `D101_T3A_HOST` after releasing the wide session, with eight names prefixed `t3a_src_`.

- `encoded_prefill_ns`, `encoded_copy_ns`, `merkle_prefill_ns`, `merkle_copy_ns` are wall intervals. The prefill entries exclude allocation and cover only host destination initialization. The copy entries include first-touch faults when deferred into the copy. Merkle entries sum across all levels.
- `encoded_zero_words`, `merkle_zero_digests` count logical stores, not cache or DRAM transactions. For default 16-row chunking, per block the parent counts `78 × 2^21` words and `2 × (2^22−1)` digests, while the candidate counts `14 × 2^21` words and zero digests. The net logical cut is `64 × 2^21` words plus `2 × (2^22−1)` digests, 32.5 GiB on 26-block J and 40.0 GiB on 32-block J31.
- `session_wait_ns` is call-to-return from `acquire_wide_ntt_session` (including initialization, not a pure lock-block counter). `session_hold_ns` bounds the lease work from successful acquisition until the session and its temporaries are released. Neither is additive to the other scopes; report them separately. Verify no increase in first-touch stalls, session contention or peak RSS erases the end-to-end benefit at the same serving budget.

Apply the plan's predeclared threshold and exact-parity gates. Run neither observer arm during another NOTICE. Preserve all rejected or contaminated attempts separately.
