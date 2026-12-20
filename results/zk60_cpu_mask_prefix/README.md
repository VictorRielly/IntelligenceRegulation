# Installed mask-verifier prefix

`installed_prefix_refines` connects the extracted native prefix of
`mask_verify_tagged` to the executable model through the column-count check.
It preserves the combined weights, all 48 ordered proximity draws, all 256
ordered query positions (including repeats), and the complete ending
transcript. Each of the four native refusals has the original error kind
and the transcript at that return point. Length and sum checks stay in their
original order; they are not caller premises.

`installed_mask_continuation` uses this observation as the exact prefix of
`maskVerifyR lrV2`. The remaining continuation is the original `mColsCheckR`
under that same leaf rule. Transforms, opened-column checks and the whole
mask-opening theorem are outside this record.

`installed_prefix_cost` proves that an accepted prefix advances the counter
by exactly 113: one initial scalar, 48 proximity scalars and 64 index digests.
The two absorbs preserve the counter. `challenge_vec_refines` is reusable
for arbitrary counts and initial transcripts, with room for that many draws.

## Conditions and boundaries

The final native theorem requires:

- The existing `HashAgrees` relation between the hash backend and the model.
- Exactly 23 metadata rows for the installed configuration.
- `FunctionalShape` for each verifier-owned functional, as in the combined
  weight record: valid row, original coefficient count, and width at most 512.
- The supplied native column count is the original model column-list length.
- Initial counter plus 113 fits the native unsigned 64-bit counter.

The metadata geometry and decoded-column projection remain explicit joining
conditions. No caller provides a successful sum check, opening length,
intermediate transcript, combined result or query list.

`NATIVE.json` pins the production prefix, coefficient-count and field
definitions and original transcript helper. The source slice uses explicit
indexed loops for the original iterator-based scalar collection and the
previously checked weight and index components. It preserves the early
`n_base` arithmetic. Column payloads are not read by this prefix; its count
is passed separately and its original base-column count is retained for the
subsequent phase. Error strings are represented by their distinct refusal
kinds. `verify_start` proves the Lean helper factoring equals the extracted
native function; this is not an extra correspondence assumption.

The reviewed source slice, pinned translator, existing field-library bridge
and `HashAgrees` boundary remain part of the claim. No deployed code changes.
This record makes no privacy, cryptographic-security or throughput claim.

## Replay

```sh
bash results/zk60_cpu_mask_prefix/replay.sh D102_TOOLS BUILT_FORMAL WEIGHTS
```

`WEIGHTS` is a retained successful replay of
[`zk60_cpu_mask_weights`](../zk60_cpu_mask_weights/README.md). The script
checks that result and its pinned sources, stages public prerequisite proof
sources and the offline cache, re-extracts this slice, and checks the listed
modules. It uses plain macOS utilities and the pinned Rust, Charon, Aeneas
and Lean tools.

Five native fixtures cover success, ordered repeated indices, both absorbs,
the key and counter, and all four refusal positions. Two separately
re-extracted controls change the sum's middle coefficient and the product
polynomial's absorb label. Each must fail the exact native source-factoring
proof. Resource failures do not count. Failed diagnostics are kept separate
from the positive proof reports, including any unaccepted `sorryAx` reports.

Clean replay `05d43a890265` passed on 2026-12-20: both extraction hashes,
56 positive declarations (20 new and 36 prerequisite reports), all five
native fixtures and both source controls. Reports used only `propext`,
`Classical.choice` and `Quot.sound`, with no Lean errors or `sorryAx` in the
positive log. It took 235 seconds and sampled 3.62 GiB peak RSS. After that
run, the outer guard deadline was widened from 240 to 300 seconds for replay
margin; proof sources and Lean limits were unchanged.
