# J v2 source claim batch

`ClaimBind.native_installed_claim_bind` relates the extracted Rust claim-binding prefix to the executable Lean model. The prefix starts with the prepared A and H claims and the transcript after the block’s slot checks. It ends with the updated outer transcript, the tower parent anchor, and the weighted source batch.

The theorem compares the ordered A and H root and value publications, the A weights followed by the H weights and the balance weight, the parent anchor, and the complete weighted terms. A term retains its row, column, span, coefficient, and optional point. The installed batch has 36 A rows, 40 H rows, padded extent 128, width 1,048,576, and 7 rounds. The H terms start at row 36. The installed policy permits a zero weight.

`ClaimBind.native_audit_exact` relates the native audit result to the executable schedule check, including the claim counts, layout, site range and uniqueness, and the last H balance. The installed theorem runs that check through `BlockSrc.auditOk`, which is the first guard of `firstBlockReplayR`. Native typed refusals project to the model’s `none`. The installed theorem takes `HashAgrees`, starting counter room for 156 draws, and `InstalledClaimInputs`. The latter records the prepared lengths of 111 A claims and 45 H claims including the balance, representability of the row additions and shifts, point arity, and representability of the total term count. Schedule acceptance is proved by executing the check. Construction of the prepared claims and the installed opening key belongs to the enclosing verifier composition.

The Rust slice follows `SourceClaims::bind_with_zero_policy` and `Batch::with_zero_policy` in the pinned production source. The installed union is represented by the two source layouts. The extractor uses separate owned claim and weight lists in place of borrowed publications and copies optional point coordinates in place of borrowing their slices. The comparison concerns the observable verifier result. The record contains no performance measurements.

## Replay

Run the following on Apple silicon with the pinned D102 tools, an already built Lean model, and Cargo’s cached registry data.

```sh
bash replay.sh D102_TOOLS BUILT_FORMAL OFFLINE_CARGO_HOME
```

`PINS.json` records the production Rust and reusable bridge sources. `model.sha256` records the model sources used by the proof, and `extraction.sha256` records the generated Lean inputs. The replay reports its temporary evidence directory and uses the project’s shared build guard. It runs four Rust fixtures, checks the generated file hashes, compiles the proof, and checks the axiom reports. Two source controls re-extract the Rust after setting the H row base to zero or omitting the H schedule audit. Each altered slice must fail the named Lean proof. Those logs are recorded separately from the proof evidence.
