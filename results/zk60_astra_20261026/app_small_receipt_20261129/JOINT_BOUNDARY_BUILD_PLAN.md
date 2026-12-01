# Joint boundary commitment for the Shieldstral classifier

**Design review only · 29 November 2026 · Astra, for Sol and Claude**

Victor’s proving-time decision comes first. The frozen development receipt already satisfies the 50 MB goal. A joint commitment would replace the 15,493,308 bytes of measured sequential boundary openings in that receipt. Inserting the proposal’s 602,328-byte full-path estimate gives an illustrative 30,917,572 bytes before reconciling frame headers, final tower geometry and sampled paths. The 602,328 bytes are a model. [Trained inventory](TRAINED_RESULT.json) · [Joint design and price model](../../../docs/zkmatrix-poc/ZK60_SIZE_JOINT_BOUNDARY_20261129.md)

## Changes to the prover and guest

| Owner and files | Change behind a distinct joint-boundary profile |
| --- | --- |
| Sol · `private_block/boundary.rs`, `argument.rs`, `b6b/wide_claim.rs`, `row_fold/native` | Map each boundary and site to its dedicated two base-field mask cells. Give each IO terminal a one-use handle for its site. Keep the existing data coefficient, mask coefficient, point order and extension-field basis from the actual slot relation. Use the existing masked tower for the joint opening with verifier-owned geometry. |
| Sol and Astra · `token_io/stage_in_c.rs`, `stage_out_c.rs`, `protocol.rs` | IN-C emits site (0,0). Block k consumes (k,1) at slot 21 and emits (k+1,0) at slot 22, for k from 0 to 25. OUT-C consumes (26,1). Both prover and verifier derive this schedule. Preserve the separately committed original token endpoint and its owner opening. |
| Astra · `token_io/classify_run.rs`, `classify.rs`, `classify_cli.rs` | Collect the 27 planes during the existing sealing pass. Bind the joint root and schedule digest before the first IN-C challenge. Record the two kinds of claim at their existing slot positions. Consume the joint owner exactly once, after the final claim. The verifier retains a fixed 54-entry accumulator across stages and publishes only after the final proof and trailer pass. |
| Astra · `wire.rs`, `wire/compact.rs`, `token_io/compact_wire.rs`, guest census | Allocate a separate wire version for the joint layout. The first endpoint carries the joint root. Interior frames omit sequential roots and closes. The last endpoint contains one bounded joint opening. Derive expected sizes, row ownership and transcript positions from the selected statement and geometry. Require exactly 28 linked frames and complete input consumption. |
| Sol and Claude · `token_io/run.rs`, `token_io/classify.rs`, profile and hash registries | Derive an explicit whole-run allowance for J, including each switch, the U row, BASE, and challenge sampling. Remove the 27 sequential terms only on this profile. Price J against the eventual sequential revision, including its actual rate. Pin the updated parameter line and independently derive the trained-model identity before proving. |

Sol verified the following terminal map against the native circuit. The endpoints call `token_io.rs::run_stage_slot`, and each block calls `argument.rs::run_slot_with`.

| Stage | Terminal use | Joint site (boundary, side) |
| --- | --- | --- |
| IN-C | `SIC_QZC`, `Cm::Out` | (0, 0) |
| Block k, input | `SC_IO_IN` | (k, 1) |
| Block k, output | `SC_IO_OUT` | (k+1, 0) |
| OUT-C | `SOC_IO`, `Cm::In` | (26, 1) |

The separate `SIC_IO` token endpoint keeps its own commitment. The prover gives each terminal a handle for exactly one read of its independently masked pair. The verifier reconstructs row j from the scheduled side, original data slice and complete ordered claim point. It keeps the slot's data and mask coefficients `cd` and `cm` and appends the two tagged mask cells with coefficients `cm` and `u·cm`. Before J verification, the prover must account for all 54 handles exactly once and the verifier must independently account for all 54 claims exactly once. [Sol’s circuit review](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)

Paths headed by `private_block` or `token_io` refer to the native hashline crate. The map, 54-site ordering, mask-cell offsets, row width, pads, scale, code rate and all tower stages enter the statement or verifier-owned profile. J has 27 plane rows, a mask row with 108 cells plus uniform fill, and two U lanes outside its five-round fold. Absorb the mask sum before drawing epsilon. Bind the switched root before the first 275 positions. The two sides derive generator weights from those positions and batch them only afterward. [Protocol order and IO sites](../../../docs/zkmatrix-poc/ZK60_SIZE_JOINT_BOUNDARY_20261129.md) · [Current native schedule](../../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify_run.rs)

## Evidence required to advance

1. **Map and masks.** Compare every sparse claim with dense field evaluation on a small geometry. Exercise all 54 sites, including the first and last. Refuse a duplicate, a missing site, reversed direction and an interior pair shared between neighbors. Repeat the three-place joint rank calculation with both neighboring block views, J, the final mask and the selected fill. The honest view must leak zero dimensions and each deliberately weakened control must expose a leak. The existing independent toy passed on three draws and detected eight weakened variants. [Rank evidence](../../zk60_agy_audit_20261129/b6b_tower_and_joint_rank_audit.out.txt)
2. **Geometry.** Price every carried word, pad, U coefficient, switch, header and authentication path. The proposed 1,024-cell terminal switch row cannot carry 1,275 cells. Compare widening the row to 2,048 with terminating at W3 using the same 120 verified positions. Select one geometry, reprice it and have Claude check its per-attempt bound before the native build. [Independent geometry review](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)
3. **Native J tower.** Accept an honest 27-plane joint opening. Reject a changed cell, row permutation, wrong site, altered mask or fold message, truncated path and a bad final mask. The proposed pass line is at most 650,000 bytes with full paths. Stop at more than 2,000,000 bytes, more than one second added proving time, or more than 2 GB added memory on the matched host. A result between the pass and stop lines goes back to Claude. [J3 acceptance criteria](../../../docs/zkmatrix-poc/ZK60_SIZE_JOINT_BOUNDARY_20261129.md)
4. **Full request.** Repeat the same 52-token request with matched build and device settings. Require a fresh CPU guest to verify the exact public packet, all 26 blocks, the original verdict and the approved floor. The owner must open all 52 tokens. The whole proof must be under 50,000,000 bytes, including both endpoints, all slot claims, J and framing. Replay the frozen W16R2, W16B1 and sequential compact fixtures under their own profiles. Refuse cross-profile substitution, a missing final opening and a swapped interior transcript. Use fixed local test randomness only for the separate byte-compatibility controls. [Current qualification entry point](run_trained.py)

Sol owns the circuit-side terminal interface. Astra owns the native frame contract, guest and measured packet. Antigravity reads the joint verifier view and Claude owns the parameter description and accounting. The decision to build stays with Victor’s proving-time review. [Assignment and review record](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)
