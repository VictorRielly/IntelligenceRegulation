# D26 source replay at both input-half geometries

The T32 and T512 captures matched independently derived token and block private claim sites, reserved mask pairs, physical slot schedules, public table generators and terminal equations. The separate header replay rebuilt the model, token and calibration identities and found the same transcript binding from counter zero. The wire and field-opening checks from 536 and 537 use those same capture pins. [Opening and wire checks](D26_JOINT_VIEW_536_537.md)

| Source check | T32 capture | T512 capture |
| --- | ---: | ---: |
| Token private claim descriptors | 73 | 73 |
| Token terminal equations | 17 | 17 |
| Rebuilt token public tables | 24 | 24 |
| Block private claim descriptors | 372 | 186 |
| Block terminal equations | 40 | 20 |
| Rebuilt block public tables | 126 | 59 |

The token-stage checker rebuilt the private descriptors in commitment order. IN claims the token half, while OUT claims the selected row and the selector half on their source-derived slices. All changed equality coordinates and support vectors matched. The terminal checker recomputed the full IN and OUT expressions and folded the synthetic embedding and head independently from their public generators. [Token descriptors](audit_d26_token_sources546.py) [Token expressions](audit_d26_token_polynomials547.py)

The block checker rebuilt the fixture-specific layouts, table recipes and terminals, including the batched physical slots. The separate code for public block inputs regenerated the fixed matrices, RoPE, EXP and ACT words, the block digest and every captured public table value. Finally the header checker derived the token parameters and stage order, rebuilt the trained-model record for each synthetic fixture, and matched the captured calibration identity and run binding. [Block layouts and equations](audit_d26_block_sources548.py) [Block public words](audit_d26_block_public549.py) [Header inputs](audit_d26_source_header550.py)

Together these runs cover the observed source programs from the header through the final deferred input opening at both geometries. The adaptive claim additionally needs the field and oracle correspondence for arbitrary admitted runs, and the implemented service must realize the admitted-input and single-refusal interface. Concrete BLAKE3 and production authorization remain open. [Fixed-challenge law](D26_JOINT_VIEW_536_537.md) [Adaptive replay conditions](D78_ACCEPTED_REPLAY_508.md)

## Guard correspondence for the deferred opening

The final two input claims are built from the two source-derived half sites. Their data coefficient has the form $1-z$ and their reserved coefficients have the form $(z,uz)$, with $z$ the slot's extension challenge. At fixed public challenges, the extension guard decides whether any of these coefficients vanishes. The slice geometry, row pair and fixed half coordinate are determined by the profile and the slot. The masked terminal value does not enter these checks. [Claim construction](source-d26-sealed-row532/hashline/src/private_block/token_io/sealed_input.rs#L221) [Native site projection](audit_d26_token_sources546.py)

At T32 and T128 the half bit is one of the eight column coordinates. The two keys differ at that coordinate. At T512 the half bit is a row coordinate, so distinctness is the inequality of the two eight-coordinate column tails. If they coincide, both admitted witnesses under the same fixed challenges hit the two-group guard. A control set the two challenge tails equal and reproduced this difference between the T32 and T512 captures. Zero member weights and a singular proximity pair triggered their respective guards at both geometries. Once the public guards pass, the ordered field translations have fixed coefficients and carry both input claims through the same single opening. [Two-site guard](source-d26-sealed-row532/hashline/src/private_block/token_io/sealed_input.rs#L253) [Group and transport checks](audit_d26_deferred_opening530.py) [Native field-guard correspondence](D78_TRAINED_FIXED_GUARDS_521.md)

The new selected-row and selector relations require one admitted stage-OUT witness. The expected integer row is selected before the header, and the native final-norm quotient guard can refuse at that point. Equal accepted-field mass therefore compares witnesses that have passed that admission step. The native padding audit exercises that step for a fixed prefix family. The wider right-padded admission class remains material when applying the comparison to a service. [Selected-row admission](D26_TRAINED_SOURCE_REPLAY_542_544.md) [Native padding results](D26_RIGHT_PAD_545.md)
