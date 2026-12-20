# Proposed serial CPU forward NTT twiddles

This is the forward-table projection of `NttTables::new` at Rust revision
`a156784412119eb19ebdbed4b1b42abf9bb28bc7`. The shipped constructor fills the
root arrays, then uses `roots[max_log]` to build its forward table. The
projection calls `Fp::two_adic_root(max_log)` directly and uses a serial
`while` loop for the forward portion of `ntt.rs:30–43`. The extractor
gets the exact shipped field bodies from `field.rs`. This probe covers
forward-table contents on the proposed implementation. The shipped
constructor still builds the paired forward and inverse tables.

`CpuNttTwiddlesBridge.lean` checks both statements for every unsigned
32-bit log `k ≤ 32` admitted by the field:

- `two_adic_root_refines` gives the exact executable `twoAdicRoot k` returned
  by the extracted root code, using the existing D102 power and multiply bridge.
- `proposed_forward_twiddles_refines` gives the whole field-valued result
  `[rootGF k ^ j | j = 0, …, max(1, 2^k / 2) − 1]` in that order whenever
  `k` is below the target's `usize` bit width. The first entry is `1`,
  including the one-entry table at `k = 0`. The length uses the same integer
  division as Rust.

## Replay

```sh
bash results/zk60_cpu_ntt_twiddles/replay.sh /path/to/d102-aeneas-spike
```

The script uses the pinned offline D102 tool directory, the bundled
Charon/Aeneas, and Lean 4.34.1 on 64-bit macOS. It verifies the source slice
and Lean model source digests, checks the regenerated Lean bytes, recompiles
the D102 field bridge and this probe, and checks both theorem axiom reports
under the shared resource guard. The Vec model covers contents and lengths.

For a negative control, change `cur = cur.mul(w)` to
`cur = w.mul(w)` at [table.rs](rust/src/table.rs#L11),
regenerate the Lean files in a scratch checkout, and rerun the Lean bridge
check. The loop-step proof should fail because the extracted loop resets the
running power to the same value on each step.
