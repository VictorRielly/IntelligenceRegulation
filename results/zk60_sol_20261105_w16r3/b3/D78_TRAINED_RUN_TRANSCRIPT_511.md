# Held-out W16R3 transcript replay

The independent replay rebuilt the run header from its public inputs and followed the live Fiat–Shamir transcript through all 34 verified frames. It matched the initial binding, both position tags on each frame, all 33 seams, and all 37,400 ordered sample indices. A second run reproduced the IN, block and OUT certificates. The replay used the public verified statement, public export and proof frames, with the pinned BLAKE3 worker as its hash primitive. [Native receipt](D78_TRAINED_8B_EXACT_DRAW_VALIDATION_502.md) [Whole-run certificate](D78_TRAINED_RUN_TRANSCRIPT_511.json)

The block checker rehashed 7,796,528,048 bytes of public block preimages across all 32 layers. It applied the native word padding, rebuilt the narrow accuracy encoding, and used the public RoPE and EXP bytes authenticated by the layer manifests. The header checker independently rendered the parameter text and schedule, selected the native run calibration from the layer manifests, and derived the context and endpoint statements. It used the model identity and two public token-table digests from the fresh-verified statement and parameters. Those three digests were supplied as header inputs. [Block replay](replay_trained_block_transcript510.py) [Block certificate](D78_TRAINED_BLOCK_TRANSCRIPTS_510.json) [Header and OUT replay](replay_trained_run_transcript511.py)

| Transcript operation | Count |
|---|---:|
| Initialization | 1 |
| Live absorbs, including the six in the header | 14,965 |
| Live field squeezes | 182,112 |
| Live index squeezes | 9,350 |
| Cloned PCS guard squeezes | 152,117 |
| Cloned position-tag squeezes | 136 |

Every regular PCS guard used the same ordered prefix addresses as the live opening. The two tag squeezes at each frame end recurred at the next frame start from the same state and counter. The upper bound from this replay is 206,498 distinct transcript addresses, counting one initialization, all live operations and 70 tag addresses. The accepted frame schedule can now be checked directly against a source proof of replay for arbitrary field tapes. [Input replay](D78_TRAINED_INPUT_TRANSCRIPT_509.md) [Adaptive replay lemma](D78_ACCEPTED_REPLAY_508.md)

The native verifier supplies receipt acceptance. This audit separately checks the transcript framing and sample selection, including the IN and OUT sumcheck recurrences. It uses the serialized masked scalars, rounds and terminals to replay block messages. The independent Merkle audit verifies their opening paths. The remaining proof needs trained fixed-challenge accepted-mass equality and executable correspondence for wire projection, PCS and mask equations, and refusal at the modeled observer boundary. [Merkle audit](D78_TRAINED_MERKLE_DISCLOSURE_506.md) [CLI observer boundary](D78_TOKEN_FIXED_INPUT_AND_OBSERVER_496.md)

Run the retained checks from the repository root.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/replay_trained_input_transcript509.py
python3 -B results/zk60_sol_20261105_w16r3/b3/replay_trained_block_transcript510.py
python3 -B results/zk60_sol_20261105_w16r3/b3/replay_trained_run_transcript511.py
```
