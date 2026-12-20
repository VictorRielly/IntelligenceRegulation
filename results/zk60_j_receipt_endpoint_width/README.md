# J v2 receipt invariance under the block-facing width

The shipped compact block-facing endpoint log is 12. The installed Lean parameters use 14. This record changes that width in IN-C, OUT-C and all 26 blocks at once. IN-C's separately opened token endpoint remains at 8. The comparison holds the public entry, A/H/M geometry, tower parameters, token geometry, and admitted layout fixed.

- `deployed_receipt_width` proves equality of `verifyReceiptHR` at the verdict-checked public entry used by the sealed SUV protocol. It expands to an equality of `verifyReceiptR` for every oracle and receipt byte list. The proof joins the block and outer-stage slot equalities with the two wire layout equalities and reuses the original run verifier's tower checks. Both acceptance and refusal are covered. [Receipt verifier proof](SlotEndpointReceipt.lean)
- `shieldReceiptRC_width` proves equality of the complete corrected producer release for every sample and start state. The IN-C, OUT-C, and block producer equalities run through their opening continuations, then the corrected plans and their public readback agree. A successful release returns the identical receipt bytes. [Producer and release proof](SlotEndpointRelease.lean)

The earlier records cover the [native endpoint measurement and per-block comparison](../zk60_j_block_endpoint_projection/README.md) and the [outer-stage checks, concrete prover slot loops, and stand-in simulator](../zk60_j_stage_endpoint_width/README.md).

## Replay

Run `bash replay.sh BUILT_FORMAL_DIRECTORY` with Lean 4.34.1 on `PATH`. It checks the named model sources and the prior proof pins, builds all three records in a fresh scratch directory, and checks the reported axiom dependencies.
