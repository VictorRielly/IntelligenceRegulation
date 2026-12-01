# Llama-3-8B LowH24 development export

The isolated export contains 32 schema-v2 layer manifests, 704 block arrays and the three token payloads. It reuses the authenticated Llama-3-8B matrices and RoPE tables through copy-on-write files with separate inodes. It adds the seven explicit multiplier arrays, Standard group definitions and IDs, int12 SiLU tables and the EXP tables required by the adjusted score shifts. An independent disk audit reopened and hashed all 8,575,822,336 payload bytes, checked their shapes and recomputed the common `G=18` layout. [Candidate profile](d78-trained-8b-low-h24-candidate455/profile.json) [Disk audit](D78_TRAINED_8B_V2_CANDIDATE_AUDIT_456.json)

The 32-layer plan preserves the rational AO and down-projection gains using the public multipliers and preserves the continuous EXP slope by adjusting the exponent with the score shift. Four layers use base gate shift 7 and all layers use one Standard group selected from the archived range screen. The recovered embedding manifest matches the legacy embedding bytes and the head manifest's vocabulary, width and BOS. [Layout plan](D78_TRAINED_8B_WEIGHT_PRESERVING_LAYOUT_451.json) [Candidate provenance](D78_TRAINED_8B_V2_CANDIDATE_455.json)

The numerical replay covers all 30 archived input sequences at layers 1 and 30. Each implementation completed 31,457,280 final residual words with zero range violations. The input to each layer is the same archived float residual rounded to the legacy scale. The reference is the archived float result rounded to that scale. [Two-layer replay](D78_TRAINED_8B_CALIBRATION_REPLAY_454.json)

| Layer | Legacy mean absolute residual error | LowH24 mean absolute residual error | Reduction |
| --- | ---: | ---: | ---: |
| 1 | 7.43 | 5.72 | 23.1% |
| 30 | 28.48 | 17.14 | 39.8% |

On the same six-sequence subset at each layer, changing only the feature branch reduced error more than changing only the attention branch. With both branches on LowH24, retaining the legacy score scale and probability mass slightly improved the layer-30 subset and slightly worsened the layer-1 subset. These ablations concern local residual error, with 11,436 scalar dot controls across the replay and ablations. [Matched ablation rows](D78_TRAINED_8B_CALIBRATION_REPLAY_454.json)

The candidate still needs the native profile loader, a full integer run from token input through the final head, the held-out D32 fidelity gate, and a proof that verifies in a fresh process. The paired compact fixture is a separate native test with no recorded start. [Native profile entry](source-d78-363/hashline/src/private_block/token_io/cli.rs#L1057) [Paired compact scope](D78_COMPACT_ALIAS_BATCH_437_SPEC.json)
