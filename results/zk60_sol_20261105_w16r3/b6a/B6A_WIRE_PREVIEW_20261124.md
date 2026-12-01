# B6a opening payload and WP0 preflight

The candidate transport reads and writes the paired A/H opening payload
using the existing frame reader. The caller derives the source dimensions
from its Layout and supplies the tower parameters. The payload carries W's
root, the original A/H column records, the first fold, W2's root, the W
columns, the last fold, BASE and the W2 columns in that order. It gives the
reader fixed bounds for every field vector, position and Merkle path.
[Codec](integration-9fbc85292/hashline/src/private_block/b6a_wire.rs)

## Shieldstral T128 counts

The 37 A vectors and 10 H vectors fill 47 rows of W. Their 13,160 pad
coordinates fit into the 48th row. The first fold has six rounds. Each
folded row has 16,384 coordinates, so W2 uses 16 rows of width 1,024 and
its fold has four rounds. W2 draws 120 positions from its 32,768-column
encoding. The two unchanged A/H column sections account for 11,721,920
bytes per T128 block. The superseded A/H clear vectors total 12,531,328 bytes.

| W rate | W queries | Tower bytes | A/H payload bytes | Classifier estimate, 26 blocks |
| --- | ---: | ---: | ---: | ---: |
| 1/8 | 138 | 296,624 | 12,018,544 | 351,459,168 |
| 1/4 | 169 | 333,128 | 12,055,048 | 352,408,272 |
| 1/2 | 280 | 470,688 | 12,192,608 | 355,984,832 |

Tower bytes include both 32-byte roots, ten rounds at three Fp2 values
each, the BASE row and the two column lists. Each tower column carries an
eight-byte index, one Fp2 value per actual row, a 32-byte salt and one
32-byte digest per tree level. The classifier estimate starts with the
measured 669,561,472-byte receipt in the plan, subtracts the clear vectors
and adds the tower for each block. It assumes the same remaining framing
and boundary openings. Full classifier receipt lengths still need a
measured reconciliation. The table prices the three spike rates without
selecting a rate. [Plan and original accounting](../../../docs/zkmatrix-poc/ZK60_SIZE_B6A_BUILD_PLAN_20261124.md#L133)

## Validation and the Metal source check

The codec's test entry point proves a small A/H opening, serializes and
decodes it, and verifies the decoded opening from the same public prefix.
It compares the two A/H column sections with the old column encoding,
requires byte-identical re-encoding, and tests refusal of a noncanonical
field word, out-of-range tower index, truncated payload and short typed
path. Three candidate tests passed in the locked offline hashline test
build. The ordinary canonical frame test and W16R2 profile geometry test
also passed in this snapshot.
[Codec tests](integration-9fbc85292/hashline/src/private_block/b6a_wire_tests.rs)

Wave-2's keyed Metal coset encoder takes evaluations on the size-n
subgroup and refuses an empty pad array. A bridge can apply the size-n
forward NTT to each component row of W, then pass one explicit zero pad
per row to the low-level device hook. The device's inverse NTT restores
the original coefficients, and the zero pad preserves their polynomial.
The CPU test compares this bridge to the plain coefficient encoder at
the T128 width and all three rates. A future measured arm must compare
the keyed leaves and salted root with the tower, record the bridge
preparation separately from the device work, and charge that preparation
in the host comparison if the device route uses it. Metal rate 1/8
falls outside the existing fused RS selector's rates. Device verification
and timings remain open.
[Metal commit](integration-9fbc85292/hashline/src/gpu/metal.rs#L2995) ·
[CPU coset encoder](integration-9fbc85292/zkp-core/src/pcs.rs#L674)

The codec is compiled under the test configuration. Profile routing,
block-core integration, Metal and rung gates, and all full receipts
remain pending. Profile integration needs NTT tables that cover the
chosen W domain, including log 17 if rate 1/8 is selected.
