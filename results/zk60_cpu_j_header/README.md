# Compact J block transcript header

This proposed serial Rust slice follows the compact-profile header in native
revision `a156784412119eb19ebdbed4b1b42abf9bb28bc7`. It changes no deployed verifier.
It reuses the existing serial transcript and field operations, with their
published Rust-to-Lean correspondence proofs.

`header_for_block` proves that the extracted Rust produces exactly the three
field values of `jBga` and the complete transcript state of `jHdr`. The order is:

1. Absorb the A root and its five numeric fields: physical lanes, width log,
   logical rows, code log and pad count.
2. Absorb the M root.
3. Draw beta, gamma and alpha, in that order.
4. Absorb the H root and its five numeric fields.

Each numeric field uses the original label and eight little-endian bytes.
`source_refines` proves each six-absorb source operation for every represented
geometry. `header_result` exposes the canonical model field values, complete
final transcript state, and exact counter advance of three. Absorbs preserve the
counter; the three draws require `counter + 3 ≤ U64.max` so checked native
increments cannot overflow.

The header makes sixteen hash calls: six for each source, one for M and three
draws. The native tests check their order, labels, root bytes, all ten numeric
values, preserved key selection and successive squeeze counters. Expected draw
words are independently decoded from the recorded BLAKE3 digests. All fixture
values are synthetic public constants.

## Caller interfaces

| Interface | Requirement |
|---|---|
| Profile | This is the compact branch; the existing entry-check adapter supplies that profile choice. |
| Decoded roots | `aRep`, `mRep` and `hRep` connect the actual 32-byte decoded roots to the same block core. Frame decoding is separate. |
| Trusted geometry | `aGeom` and `hGeom` connect the five supplied integers to `J.srcA` and `J.srcH`. Constructing these values from the trusted tower configuration is separate. |
| Hash backend | Existing `HashAgrees` relates the supplied native hash interface to model `H`. This record adds no hash axiom or cryptographic security claim. |
| Transcript start | The supplied native transcript is represented by `modelTr`; composing it with prior blocks remains a caller responsibility. |
| Counter room | At least three checked increments remain. A whole-run count bound can discharge this condition. |

This is functional correspondence for the header. It does not establish an
entire verifier, a wire decoder, a randomness distribution or a performance gain.

## Replay

Use the pinned D102 tools, a built Lean 4.34.1 formal tree and a successful
published routed-step replay directory:

```sh
bash results/zk60_cpu_j_header/replay.sh D102_TOOLS BUILT_FORMAL ROUTED
```

The replay checks native, model, baseline Rust, prior proof and translator pins.
It restores the published positive routed-step source because the prior replay
retains its own deliberate source mutation. It then adds only this header,
regenerates both extracted modules, checks their hashes, recompiles the five
existing proof modules and three new modules, and runs two native tests.

Two isolated controls change the code-log label and swap beta/gamma in the
returned record. Each must fail the intended Lean theorem (`source_refines` or
`draws_refines`). An extraction, resource or hash failure alone does not count.
Control logs remain in their named subdirectories; the positive replay reports
`CONTROL name: intended header proof rejected` after each expected rejection.

Clean replay `c7c2081cee15` passed both extraction hashes, all ten reports with
only the standard Lean axioms, two native tests and both intended rejections.
The guarded macOS arm64 run took 73 seconds and peaked at 3.47 GiB sampled RSS.
