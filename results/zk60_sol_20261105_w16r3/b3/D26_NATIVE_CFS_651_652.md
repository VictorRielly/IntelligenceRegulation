# D26 native round and CFS/M transport

Equality of the terminal closure is enough for the CFS step once both
ordered round chains are honest. The two initial sums may differ.
The proof identifies the CFS middle defects as zero for any number of
main and extension rounds. It connects sampled nodes to the coefficient
polynomials under the producer's degree and node equations. It also
matches the verifier's native-word interpolation under canonical
challenges and proves that subtracting the terminal and multiplying
by the inverse mask challenge returns the value M must open.
[Lean proof](D26NativeCfs651.lean) · [Formal certificate](D26_NATIVE_CFS_651.json)

The CFS correction is chosen separately for each pair of transported
regular tapes. It preserves all masked round coefficients and each
wire scalar, including the masked claim for a slot that consumes
earlier host edges. It preserves the ordered M values, with each
standalone scalar preceding its evaluation and the host scalars at
the end. The next conditional lift applies the native 512-word,
256-pad M equivalence at fixed public weights and sample positions once
the two component projections of the preserved values have been
identified. This supplies concrete algebraic steps for the earlier
abstract joined-view theorem. It does not instantiate its full
native acceptance premise.
[Prior terminal bridge](D26_CHECKED_PACKING_649_650.md) ·
[Joined view and acceptance boundary](D26_JOINT_RECEIPT_TRANSPORT_577_587.md)

The replay checks all 34 pinned T128 frames against the archived
ordered transcript-response digest. It constructs two modeled
regular-tape cases for each schedule and fits a CFS shift in each case.
Each case covers 689 slots, 10,741 rounds, 41,974 native node words,
753 extension guards, 386 host edges, and 992 ordered M values. The
64 multi-extension slots retain the zero-at-one guard in both modeled
chains. Each ordered M value and the native theta-weighted projection
are checked by applying the coefficient weights independently to
both modeled tapes. Swapping in the other correction changes masked
rounds in each of the 33 frames with a private slot. Changing just
the terminal changes the recovered M value in both cases for all
34 frames. The second-extension corruption fails the recurrence in
each of the 32 frames that use more than one extension.
[Replay certificate](D26_NATIVE_CFS_652.json)

The replay uses genuine public bytes and challenges but synthetic
unmasked polynomials and CFS tapes, not recovered private values or an
alternate native witness run. It does not regenerate M pads or paths.
The remaining join needs the degree and sampling equations for all
admitted native builders and optimized paths, the correspondence of
the ordered functionals to the native M components, and preservation
of complete acceptance and refusal behavior. Deployment and the
concrete BLAKE3 comparison remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_cfs651.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_cfs652.py
```
