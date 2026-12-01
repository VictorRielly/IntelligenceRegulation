# A36 classifier randomness and census review

I reviewed `3879c47190010c622e5520f4e5478db5b976f425`, the guarded census and the CPU G0 evidence. The source supports the ideal-coin split on the successful fixed-witness path. I accept the S25 census edit for this opt-in branch. The additional seed is created after the first segment sink call, so the entropy-failure boundary needs a separate check before enabling the option for a service.

## What the branch constructs

| Native path | Endpoint streams | Streams inside the run | Total per whole request |
| --- | ---: | ---: | ---: |
| Classifier with A36 off, or with a loading source | 1 | 1 | **2** |
| Classifier with A36 on and resident blocks | 1 | 2 | **3** |
| W16R3 token run covered by 488 and 489 | 2 | 1 | **3** |

The classifier seals only an input token endpoint and makes its verdict public. `classify_cli.rs:764` calls `seal_input`, whose only endpoint preparation is `EndpointRole::Input` in `classify.rs:921–924`. The installed server takes this path through the resident block source. A36 requires both the switch and `blocks.resident()`. In the token run, the separate input and output owners are both sealed by `seal_endpoints`. The three tapes counted in 488 are for that executable path.

Inside A36 the original `run_seed_domain` stream retains IN-C including `B₀`, every decoder H commitment and its masks, and OUT-C. The ahead stream covers `B₁` through `B_L` and each decoder's A and M commitments. PCS openings use the transcript and draw no `ZkRng` randomness. Each generator has a direct `from_os` construction. The new role is `0x04`, distinct from `0x03`, with an independent seed derivation input even though the two input lengths match. The ahead stream moves into one job and back into the caller after the scope joins. The main stream is used by the caller. I found no cloning, rekeying from the other generator, or concurrent owners of one generator.

## Census and privacy obligations

S25 still rejects every production `ZkRng` member other than `from_os`. Its count rises from nine to ten scanned sites and from eight to nine on-path sites, and requires exactly two sites in `classify_run.rs`. The edit accounts for the new guarded constructor without relaxing that predicate. The unchanged D55 assertions still require two sites in `run_fork.rs`. S26 adds distinct-domain and equal-length checks, and G0 records one added stream only for resident switch-on requests. The retained S25 guard `a1b23f87e892` exited 0 with 20 passes, and the retained CPU G0 log shows the switch and ownership controls passing. The G0 counters establish stream construction and job placement. The R-3 accounting of individual draws and cursor positions for this installed profile is still open.

Under independent ideal tapes, assigning each scheduled draw to its original commitment before interleaving preserves the joint law. Both per-stream orders follow the public schedule on a successful run. This argument assumes the witness is fixed before the first segment, as R-2 requires. The branch keeps the same transcript order and must still price transcript-dependent refusal, publication and the joint generator assumption. At `classify_run.rs:302` the prover calls `sink(0, bytes)` before it enters `prove_blocks_core_ahead`, where `core_ahead_stream` makes its entropy read. That adds a possible entropy failure after an IN-C frame has been handed to the sink. The reviewed CLI writes these frames to `.incomplete` and renames the directory only after successful completion. Moving the switch-gated construction before the header would recover the older fail-closed entropy boundary for general sink users. R-2 accepted the existing design on its stated conditions. A36's switch-on code needs its own affirmative privacy disposition.

The additive probability comparison from 489 applies to a fresh classifier census. Its joint-generator term covers two finite tapes in the off arm and three in the on arm, including the input endpoint. The lengths and raw-field reduction term must be derived for W16R2 Shieldstral. The 488 numbers and the exact-sampler cutoff apply to the trained W16R3 token path. This arithmetic gives no automatic equivalence of the two native CSPRNG experiments. [Run generator ruling R-2 and draw gate R-3](../../../docs/zkmatrix-poc/ZK60_JOINT_LAW_COMPOSITION_RUN_DISPOSITION.md#2-rulings) [W16R3 comparison 489](D78_GENERATOR_COIN_LIFT_489.md)
