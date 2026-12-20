# Complete installed mask-opening verifier

`installed_mask_field_refines` connects the proposed native `mask_field::verify`
to `maskFieldR lrV2 tag 23`. It composes the published prefix through
`installed_mask_continuation`, the published direct evaluator, the salted
Merkle path and every ordered column check. Native error variants are observed
through the model's existing message renderer; Rust string formatting is not
part of this proof.

The native wrapper runs the original prefix and checks all returned columns
in order. The first refusal is preserved: position, column length, path
length, path authentication, product equality and proximity equality.
Repeated positions remain repeated checks. The 512 root powers are prepared
once per opening. Both roots and every point calculation are derived from
the native code. The accepted prefix supplies the 23 weight rows internally;
the final theorem has no evaluation, prepared-table, weight-count or column
acceptance premise.

The remaining inputs are the existing `HashAgrees` boundary, representation
of the leaf/node keys, 23 verifier-owned mask specifications,
`FunctionalShape`, and room for the prefix's 113 counter increments. No
canonical-word, nonzero-difference, position-distinctness, domain-key-presence
or additional refusal condition is introduced. The fixed specification and
functional-shape producers are separate integration work. This record does
not claim a whole block verifier or a measured speed improvement.

The leaf payload and path loops reuse the published Merkle component through
proved exact-body adapters for `StepHash` and the existing field-word wrapper.
The fixtures check exact hash payloads and keys, all refusal kinds and their
order, repeated positions, and the whole wrapper's transcript and hash calls.
The hash callback in those fixtures is synthetic; the Lean statement retains
`HashAgrees`.

## Replay

```sh
bash results/zk60_cpu_mask_columns/replay.sh D102_TOOLS BUILT_FORMAL DIRECT
```

`DIRECT` is a successful saved replay of `zk60_cpu_opening_direct`. The replay
checks and copies source bytes, then extracts again and rebuilds every listed
prerequisite proof. It uses no previously compiled proof of the newly
extracted crate. Compiler, translator, native sources, model sources,
prerequisite proof sources and extraction outputs are pinned.

Two altered-source controls omit the salt from the leaf payload and reverse
the column-position comparison. Each must fail its intended Lean proof after
fresh extraction. Control diagnostics remain separate from accepted proof
reports; a resource failure cannot count as a rejected control. The positive
checker permits only `propext`, `Classical.choice` and `Quot.sound`, requires
all named reports and all four native fixtures, and requires both controls.
All work runs serially under the shared guard and its 12 GiB cap.

## Recorded validation

Clean replay `4a630e9f6247` passed on 2026-12-20 in 277 s, peaking at
3.76 GiB. Fresh extraction matched both pins. All 108 positive reports
(31 new) used only the permitted axioms; all four native fixtures passed.
Both altered-source copies failed their intended proof without a resource
failure. The complete native and Lean source bytes are unchanged from that
replay; only this validation paragraph was added afterward.
