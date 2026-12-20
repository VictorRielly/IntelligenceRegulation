# Proposed serial CPU bit-reversed coefficient scatter

The large CPU route of `generator_message_with` uses a bit-reversed
coefficient index and accumulates sparse entries in their original
order. This probe follows the one-lane loop at `bat_kernel.rs:68–83`
of Rust revision `a156784412119eb19ebdbed4b1b42abf9bb28bc7`.
It takes an existing row of length `2^log` and an ordered list of
prepared `(position, coefficient)` entries for that lane.
The proposed serial loop updates that row with the exact shipped
field addition. The shipped code selects each extension-field component
in the caller and uses full-word reversal and a right shift for the index.

`CpuNttScatterBridge.lean` proves the following properties.

- Reversing the low `log` bits agrees with full-word reversal shifted
  right by `word_bits - log`. Reversing twice restores each legal
  coefficient index.
- The extracted arithmetic loop computes that low-bit reversal.
- The extracted scatter returns the same entire lane as Lean's
  left fold of indexed additions. Repeated positions are accumulated
  in input order and the initial row contents are part of the statement.

The proof uses the Aeneas checked slice model and covers one prepared lane.
The caller's scratch preparation, extension-field lane selection and
parallel launch are outside this loop's interface.

## Replay

```sh
bash results/zk60_cpu_ntt_scatter/replay.sh /path/to/d102-aeneas-spike
```

The script uses the pinned offline tools and shared guard to regenerate
the extracted Lean, compile the D102 field bridge, and check this probe
and its four axiom reports.

For a negative control, change `position /= 2` to `position /= 4`
at [scatter.rs](rust/src/scatter.rs#L6), regenerate the Lean in a scratch
checkout, and check the bridge. The loop-step proof should reject the
resulting two-bit skip.
