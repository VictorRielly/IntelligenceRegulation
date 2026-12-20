# Opening query positions

This functional correspondence record connects the native transcript's
`challenge_indices` operation to `Tr.challengeIndices` for any existing
`StepHash` implementation satisfying `HashAgrees`.

`indices_refines` proves the complete ordered list, including repetitions,
its length, the complete ending transcript and exactly `ceil(n / 4)` counter
increments. It requires a power-of-two native bound and that much counter
space. `indices_not_power_of_two` gives the native assertion failure and the
model's `none` result for an invalid bound. `mask_indices_refines` specializes
the result to 256 positions in a domain of 4,096 and 64 increments.

The four proof modules reuse the published D102 byte and inner-loop proof.
The inner loop is definitionally identical to that extraction. The outer
loop generalizes its hash bridge to the existing `StepHash` interface; the
squeeze proof preserves the hash input, optional key, state and counter.

## Source boundary

`NATIVE.json` pins the shipped transcript and field sources. The small Rust
slice in this record makes the original four eight-byte chunks an explicit
index loop and moves the squeeze operation behind `StepHash`. It retains
little-endian decoding, the low-bit mask, output order, partial final batch,
power-of-two assertion and counter update. It does not alter deployed code.
The extraction and its proof are for this slice; the source correspondence
to the pinned production function remains an explicit review boundary.
`HashAgrees` remains the existing hash-backend interface, not a new proof of
that backend.

This shared helper is independent of the opened-column leaf rule. Its mask
specialization supplies the query-index step of the installed
`maskVerifyR lrV2`, not a theorem for the whole opening. Combining weights,
the earlier guards and absorbs, transforms and column checks remain separate.
This record makes no privacy, cryptographic security or performance claim.

## Replay

```sh
bash results/zk60_cpu_opening_indices/replay.sh D102_TOOLS BUILT_FORMAL POSITION
```

`POSITION` is the retained successful replay of
[`zk60_cpu_j_position`](../zk60_cpu_j_position/README.md). Its Rust sources and
the seven reused proof modules are pinned. The replay uses its offline package
cache and the existing formal/support libraries, re-extracts this slice and
compiles only its small dependency set and the four new modules. It does not
repeat the installed stage/provider build. The script uses plain macOS
utilities plus the pinned Rust, Charon, Aeneas and Lean tools.

Three synthetic native fixtures check keyed and unkeyed operation, empty,
partial and complete batches, original order/repetitions, exact squeeze
messages and the invalid-bound assertion. Two deliberately altered source
copies must fail the intended Lean theorem: discarding the transcript key,
and incrementing the squeeze counter by two instead of one. Each is re-extracted before its
proof check. Their diagnostic logs stay in separate control folders; any
`sorryAx` reports from these failed compilations are **not accepted proof
evidence**. Only the successful replay's positive axiom reports count.

Replay `eda572995ace` completed with exit 0 on 2026-12-20 in 100 seconds,
with 3.42 GiB peak process RSS. It used a clean environment with the plain
macOS PATH plus the pinned tools. Both extraction digests matched, all 15
positive axiom reports used only the standard axioms, the three native fixtures
passed and both source controls failed at `squeeze_refines`. An earlier
wrong-bound control exhausted Lean reduction during error reporting; it was
not counted as a successful control or as proof evidence.
