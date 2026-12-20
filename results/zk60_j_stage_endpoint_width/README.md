# J v2 outer-stage and honest-prover endpoint width

The installed Lean block-facing width is 14 at both outer stages. The shipped compact native profile uses 12. IN-C also opens a token endpoint at width 8 in both implementations. The table describes the decoded, admitted joint stage. Its A/H/M configuration and the final joint opening configuration are fixed.

| Stage slot | Commitment | Lean log width | Shipped log width | Consumer |
| --- | --- | ---: | ---: | --- |
| IN-C 0 | Token input | 8 | 8 | Ordinary token opening |
| IN-C 1 | Block-facing output `B_in` | 14 | 12 | Joint census record |
| OUT-C 0 | Block-facing input `B_out` | 14 | 12 | Joint census record |

The Lean constructors declare these widths in [RunShieldInstP.lean](../../formal/ZK60Formal/RunShieldInstP.lean#L132). The native stage layouts set the block-facing columns from the shipped profile's `endpoint_log_n`. The [first endpoint replay](../zk60_j_block_endpoint_projection/README.md) checks that field across all 26 calibration rows. [Native IN-C](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/stage_in_c.rs#L41) · [Native OUT-C](../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/stage_out_c.rs#L72)

`in_stage_width` and `out_stage_width` compare the full installed verifier results for any block-facing width. The IN-C slot 0 width is kept at the token endpoint's value by `incElog`. The installed definition count theorems prove that all other private endpoint tables reach their designated census lanes. The verifier then carries forward identical A/H claims, M functionals, census records and transcript into its opening checks. The equalities compare refusals as well as successful results. [Stage theorems](SlotEndpointStages.lean) · [Installed definition counts](../../formal/ZK60Formal/RunCoverDefine.lean#L270)

`installed_in_prover_width`, `installed_out_prover_width`, and `installed_block_prover_width` compare the concrete callbacks used by the corrected receipt plan for `jDeployedSUV_productionReadyL15`. For each draw history, witness sample, initial cursor, and width, they compare the whole `proveLoop` result. That includes every scalar, round message and terminal word, the ordered records, the pair owner and accumulated census, the full accumulator with A/H claims and both M functional lists, and the ending transcript. A successful selected evaluation uses the same logical plane, table slices, extension challenge and pair. If it fails, the legacy assignment for that lane gives zero on both widths and the same selected-record check governs refusal. Arbitrary `WitnessAlgorithms` callbacks may depend on the width, so the proof uses the actual `algorithmsR` assignments and discharges the routing conditions from the stage definitions and the covered block program. [Installed callbacks and theorems](SlotEndpointInstalled.lean) · [Corrected plan](../../formal/ZK60Formal/Lib/SegmentRun/JPrivacy/LeafRuleRunC.lean#L201) · [Seal](../../formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkDecSeal.lean#L140)

The existing local openers consume those identical slot results and verifier readbacks. Their M inputs are the functionals and transcript, their A/H inputs are the ordered claims and transcript, and the joint opening consumes the same census and pair source. Applying the same opener to equal inputs preserves its full result, including its transcript. This compares width inside the admitted joint execution. Physical layout admission, the token commitment and the joint PCS are fixed. [Outer-stage opening continuation](../../formal/ZK60Formal/Lib/SegmentRun/JHonest/OwnedEndpoints.lean#L33) · [Block opening continuation](../../formal/ZK60Formal/Lib/SegmentRun/JPrivacy/LeafRuleRunC.lean#L123)

The stand-in simulator chooses an input from the public output and declared leakage, then invokes the same `P.prove` on that input with its own coin and the current oracle. It has no separate endpoint width input. The pointwise prover equality therefore applies to its receipt as well. [Stand-in selection](../../formal/ZK60Formal/ZKW16Block.lean#L111) · [Simulator](../../formal/ZK60Formal/ZKW16Block.lean#L128)

## Replay

Run `bash replay.sh BUILT_FORMAL_DIRECTORY` with Lean 4.34.1 on `PATH`. The replay checks the named model source pins, builds the two endpoint proof records in a scratch directory, and scans the reported theorems for standard axioms.
