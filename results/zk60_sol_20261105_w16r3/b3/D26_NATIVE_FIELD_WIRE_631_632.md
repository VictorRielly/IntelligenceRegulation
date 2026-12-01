# D26 canonical native field messages

Lean now carries the existing ordinary PCS, LogUp H, and M tape
equivalences through the native field serialization. Goldilocks values
use their unique canonical little-endian word. An extension element
has unique coordinates in the basis `1, U` with `U² = 7`. Its native
encoding writes the `c0` word before `c1`. The proof identifies that
encoding with the executable field model on canonical inputs, without a
caller-supplied byte encoder. [Lean source](D26NativeWire631.lean) ·
[Ten checked declarations](D26_NATIVE_WIRE_631.json)

Regular group folds use the ordered member weights and write the
message coordinates before the pads, followed by the proximity vector.
The column projection takes a list of row selectors. H's extra
zero-sum rows and dedicated sum combination have separate selectors.
M writes the product and proximity coefficients, then gathers each
sampled column in slot order with real then imaginary rows, followed by
`b_re, b_im, u_re, u_im`. Lean checks the exact M payload extents.
For the configured 512 message nodes, each coefficient vector is
16,384 bytes and a column has `8 * (2 * slots + 4)` value bytes.
[Regular tape transport](D26RegularTape583.lean) ·
[Native M dimensions](D26NativeMaskLift582.lean)

The reader theorems now take equality of the transported field views,
the actual ordered sample indices, and a field-value gather premise at
each occurrence. From these and the shared ideal positional tape they
derive the adaptive reader's byte agreement for regular PCS and M.
Repeated indices remain separate occurrences. No byte equality at
unsampled positions is required. [Prior Merkle bridge](D26_FIELD_MERKLE_BRIDGE_625_626.md)

The source check pinned the Rust field and wire codecs, the regular and
M builders, and both the serial and parallel transcript absorption
paths. The independent typed scan covered all 34 retained T128 frames
and 137 openings. It checked 422,667,392 opening-vector bytes, including
26,416,712 extension elements, and 41,302,672 sampled base elements.
Every field word was canonical, and the sampled occurrence digests
matched the prior verifier join. Controls distinguished reversed
extension coordinates and refused a word at the modulus and a
truncated second component. [Source and receipt certificate](D26_NATIVE_CODEC_632.json)

This closes the byte conversion step under the field-view and layout
premises. The retained scan does not prove that every admitted native
prefix implements those algebraic views, public grouping and sample
gathers. The universal native command correspondence, deployed
observer and concrete BLAKE3 comparison also remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_wire631.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_codec632.py
```
