# D26 absolute regular PCS opening preimages

An accepted grouped vector is not enough to recover its individual
terminal claims. The Lean proof gives a constructive way to satisfy
both the individual terminal and every selected column read. It sets a
message direction to the terminal value and uses the pad subspace to
fit the sampled values. In a group, it solves the final member from
the clear vector and the other fitted members, then proves that this
same final member has the required terminal and samples. The proof
also justifies folding the implicit ambient rows before interpolation.
A determinant repair yields two base-field rows whose sampled deltas
vanish. The H reserve pair retains zero sum in each row separately.
[Lean proof](D26RegularAbsolute703.lean) · [Formal certificate](D26_REGULAR_ABSOLUTE_703.json)

The replay uses the exact source-reconstructed claims, retained
coefficients, and ordered samples from the continuously verified
receipt. It constructs two compressed regular row tapes per owner.
Each ambient row is an explicit polynomial given by the shared linear
pad fit, and the nonzero row repairs are materialized. The second
model changes a data message row with a zero-total difference and
solves the H reserve pair, ordinary member pairs, and proximity pair
in dependency order. Both fit the same full member vectors, so both
match the individual terminals, all grouped vectors, and the
independent proximity vector. Across all 103 regular openings, the
replay matched 5,934 individual terminals, 1,511 grouped vectors,
and 1,659,696 ordered member/sample equations. In 66 openings it
also changed an individual terminal while leaving the grouped vector
and sampled values unchanged.
[Replay certificate](D26_REGULAR_ABSOLUTE_704.json) ·
[Continuous verifier closure](D26_CONTINUOUS_CLOSE_693_694.md) ·
[Paired mask and ideal registration catalogs](D26_OWNED_CATALOG_701_702.md)

The replay does not expand and hash every unobserved regular column.
It does not recover original producer tapes or prove that either
modeled data family is a complete admitted native witness. The
regular row fits use the same retained receipt as the M fits. They
supply the field layer needed to assemble both owner types into a
single ideal whole-receipt comparison. Actual mint and service
provenance, concrete BLAKE3, and deployment remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_regular_absolute703.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_regular_absolute704.py
```
