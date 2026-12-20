# Proposed serial CPU forward NTT width pass

The CPU verifier's bit-reversed row route calls `forward_butterflies` at
`ntt.rs:133` before the tile boundary and at `ntt.rs:150` for the
cross-tile stages. At the pinned Rust revision
`a156784412119eb19ebdbed4b1b42abf9bb28bc7`, this helper takes two
halves of a group or paired tile fragments. It uses
`tw[(offset + j) * stride]` for local index `j`, with a stride of
`max_n / width`. The tile fragments use `offset = i * BLOCK`.

`proposed_forward_width_pass` reads the two supplied slices and writes
two fresh vectors in serial order. It visits the same pairs as the shipped
helper's zip, using the exact field operations and twiddle address. The
shipped helper updates the halves in place as part of the Rayon schedule.

`CpuNttWidthPassBridge.lean` checks that every output pair is the existing
Lean butterfly on the supplied inputs and indexed twiddle, in both halves'
original order. The stride must be positive and the twiddle addresses for
the visited slice indices must be in range. `twiddle_window_fits`
discharges the address bound for any fragment contained in the group half
when the table length is `half * stride`. That is the length of the
max-width forward table for the nontrivial power-of-two widths used by the
CPU schedule. At width two the concatenated groups give the earlier
adjacent-pair pass. The statement starts with prepared halves and table
contents. It covers one helper call for any complete group or tile fragment.

## Replay

```sh
bash results/zk60_cpu_ntt_width_pass/replay.sh /path/to/d102-aeneas-spike
```

The script regenerates the extracted Lean with the pinned offline tools,
compiles the D102 bridge and the earlier width-two result, and checks the
four theorem axiom reports under the shared guard.

For a negative control, change `offset + j` to `offset - j` at
[pass.rs](rust/src/pass.rs#L11), regenerate the Lean in a scratch checkout,
and check the bridge. The extracted loop step should fail to refine the
Lean address calculation.
