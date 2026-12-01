# D26 hidden-length input endpoint for W16R3

The trained W16R3 receipt uses the public-row profile. Its native IN constructor requires exactly 128 prompt IDs, its output stage uses row 127, and its profile gate refuses the two sealed-selector variants. D25 T2 requires the true length to stay inside the owner-checked input commitment. The publication prototype therefore establishes a development boundary for the fixed-length run. Meeting the token product rule requires variant P and its own verifier, owner and privacy evidence. [D25 and D26 rulings](../../../docs/zkmatrix-poc/ZK60_DECISIONS.md#L54) [Native variant gate](source-d78-heldout-exact501/hashline/src/private_block/token_io/run.rs#L338) [Native input admission](source-d78-heldout-exact501/hashline/src/private_block/token_io/stage_in.rs#L79) [Publication prototype](D78_TRAINED_OBSERVER_524.md)

The endpoint checker exercises every supported prompt length in the T32, T128 and T512 control buckets, for 672 input cases. It verifies real-ID right padding, structural zero padding and the selector at position $P-1$. For each bucket it also constructs two owner planes with identical padded token IDs and different true lengths. Their selector halves differ. This isolates the binding supplied by the sealed selector even when one prompt ends in the chosen pad ID. Both checks reproduced. [Checker](check_d26_sealed_input525.py) [Certificate](D26_SEALED_INPUT_525.json)

| Public bucket | Words per half | Data rows | Commitment rows | Half bit |
|---|---:|---:|---:|---|
| 32 | 128 | 1 | 7 | Column |
| 128 | 128 | 1 | 7 | Column |
| 512 | 512 | 4 | 10 | Row |

For each geometry the independent PCS evaluator reconstructs the whole-plane claim at a fixed leading half bit and compares the physical row and column contraction with direct evaluation of that half. Each ordinary claim uses its own adjacent mask pair with coefficients $c_m$ and $u c_m$. The two proximity rows are outside both claims. The check also reproduced the coset pad cancellation at 256 columns for two nonzero coefficient directions. These arithmetic controls use synthetic endpoint words under the D26 row dimensions and the W16R3 coefficient encoding. [PCS control](check_d26_sealed_input525.py#L57) [D26 geometry and binding conditions](../../zk60_token_io_design_20261017/DESIGN.md#L1081)

At T32 and T128 the fixed half bit belongs to the column weight. The two column keys differ at that bit for any shared tail assignment. At T512 the fixed bit belongs to the row weights and disappears from the column key. Equal eight-coordinate tails would merge the two groups. The control reproduced that merge, so the future implementation needs the existing exact group-count refusal even though its two reserved pairs stay distinct. [Native PCS group guard](source-d78-heldout-exact501/hashline/src/private_block/protocol.rs#L341)

The native integration must bind the variant and a dedicated two-site input specification into the header, carry the IN claim to OUT, add the sealed selector and selected-row relations, then consume that input owner in its sole opening after the final boundary. The input owner must check the reconstructed root, BOS, padded IDs, zero pad words and the selector for the true prompt length. D26 also requires captured receipt checks at the column-half and row-half geometries. The model may still refuse particular admitted-format padded inputs during pre-seal arithmetic checks, so these controls establish endpoint identities without asserting that all padded prompts pass the trained builder. [D26 C-a to C-e](../../zk60_token_io_design_20261017/DESIGN.md#L1173) [Existing input-owner check](source-d78-heldout-exact501/hashline/src/private_block/token_io/run.rs#L1237)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/check_d26_sealed_input525.py
```
