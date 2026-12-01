# D26 B3 and sealed-token constructor extents

The B3 forest and its host points use different dimensions. The
three F pieces remove 1, 2 and 3 feature bits from the original host
point. The forest's live cube is already one bit smaller than the old
padded F cube, so its equality starts, private table suffixes and lift
exponents are 0, 1 and 2. Down projection uses the original feature
axis and fixes the token prefix from its host point. Its single virtual
table reads exactly three private words in piece order.

Lean checks the resulting piece extents, row alignment, exact packed
activation-group slices and the piece-local A/H counter arithmetic in
`B::finish`. The normalized scan accepts a local suffix cube with
those dimensions and consumes precisely the declared A/H words in
order with no remainder. The down table's three children retain the
correct coordinate extents after restriction.
[Lean proof](D26NativeExtents667.lean) · [Formal certificate](D26_NATIVE_EXTENTS_667.json)

For the four changed sealed arms, the checked table order and private
word counts are 2 for IN IO, 3 for OUT SEL, 1 for OUT SBOOL and 2
for OUT IO-s. The sealed token and selector sites fix different leading
bits in the same commitment and have disjoint reserved mask pairs.
The proof checks descriptor lengths and coordinate bounds, including
the P-3 lifts and the IO-s trailing token coordinates. For public
buckets 32 and 128 the half log is 7, with one data row and seven
commitment rows. Bucket 512 uses half log 9, four data rows and ten
commitment rows. The PCS row width remains 256 words in all three.

The source-bound replay checks 96 local cubes and 288 equality slices
across the 32 retained forests. It verifies all 864 local A and 384
local H descriptors, including offsets, slice coefficients, extent,
mask row and terminal order. The 32 down slots expand to 96 restricted
children. All four changed sealed arms pass on the retained endpoint
frames. The two held input halves are in IN slot 0 and OUT slot 12,
at mask rows 1 and 3 respectively, and use the original 256-word
sealed-owner width. The other admitted buckets have geometry controls,
not captured proof runs.
[Source and replay certificate](D26_NATIVE_EXTENTS_668.json)

The formal model takes public layout offsets and row lookups as inputs.
The replay checks those against the pinned source-derived layout for
the retained receipts. It did not run a native prover or contract
trained matrices. This is not whole-Rust correspondence for every
slot constructor. Next, join the checked normalized scans to the
typed terminal expressions, instantiate the reached verifier in both
worlds, and carry the result through the public release gate.
[Prior typed expression join](D26_NATIVE_IR_665_666.md) ·
[Reached reader join](D26_SLOT_VERIFY_659_660.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_extents667.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_extents668.py
```
