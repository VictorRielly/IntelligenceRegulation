# Dense serial forward NTT in Lean

`forward_evaluates` takes a dense list of canonical coefficients in natural
order and a forward twiddle table for a maximum log at least as large as the
row log. It proves that the output has the same length as the input and that
output `i` is the polynomial evaluated at `rootGF(log)^i`, in natural order.

`scatterDense_at` places each natural-order coefficient in the same
bit-reversed slot used by the checked scatter. `invariant_base` gives the
width-one groups, and the induction applies the checked stage theorem at
every width from two through the row width. The final group is the
repository's executable `evalRadix`. The evaluation claim follows from
`TowerNtt.evalRadix_spec`.

This result starts with dense coefficients. The earlier one-lane sparse
scatter describes ordered accumulation into the bit-reversed buffer.
The Rust driver needs to establish the same initial layout and implement
the checked width sequence. The shipped Rayon path also needs the
in-place and schedule correspondence described in the stage-step record.

The concrete checks compute all four and all eight outputs of two
nonzero input polynomials. Their tables and expected values were
computed independently by modular exponentiation at the corresponding
roots. Both output lists are checked in evaluation order.

## Replay

```sh
bash results/zk60_cpu_ntt_all_stages/replay.sh /path/to/d102-aeneas-spike /path/to/built/formal
```

Replay checks the prepared formal directory's model sources and
toolchain pins against this repository before it uses the compiled
`ZK60Formal.Lib.SegmentRun.JHonest.TowerNtt`. It rebuilds the Lean
stage-step dependency and checks the induction, evaluation theorem,
and the two examples under the shared guard.

For a negative control, change the pass count from `log` to
`log - 1` in [forward](CpuNttAllStages.lean#L44). The final
invariant and both output checks should fail.
