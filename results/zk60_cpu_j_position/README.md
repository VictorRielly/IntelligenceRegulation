# J verifier position tag and final checks

This proposed serial Rust slice computes the position tag used by
`token_io/classify_run.rs` at native revision
`a156784412119eb19ebdbed4b1b42abf9bb28bc7`. It changes no deployed code.

The caller's transcript is borrowed immutably. Its state, counter and optional
hash key are copied, two field challenges are drawn from that copy, and their
two 16-byte encodings are joined in order. The temporary transcript is discarded.
The two fixed draws correspond to the original `challenge_fp2_vec(2)` call;
`join` retains the original pair of slice copies.

`tag_refines` proves that the extracted Rust returns exactly
`ZK60.Exec.Block.posTag H (modelTr t)`. `join_refines` covers all 32 bytes, and
`pack_refines` uses the existing field serialization correspondence. The proof
requires `counter + 2 ≤ U64.max`, so the native checked increments cannot overflow.

`finish_computed_for_block` composes the extracted tag computation with the
published extracted `finish` function. Its `finishWithTag` definition is the
Lean sequencing of those two native calls, not a replacement final checker.
The resulting check accepts exactly when both sequential IO claim lists are
empty and the computed `posTag` equals the decoded trailer. **No actual digest
or actual-digest representation premise is supplied by the caller.**

## Remaining interfaces

| Interface | Requirement |
|---|---|
| Actual ending transcript | Supply the same transcript returned by the block's verified interior. Composing the entire block remains separate. |
| Hash backend | The existing `HashAgrees` interface relates native calls to `H`, including the optional key. |
| Verifier transcript | This slice represents the verifier state without a prover round masker. The shipped `clone_state` refuses an installed masker; proving that guard and its diagnostic is outside this slice. |
| Counter room | Two checked increments remain. This is a functional bound, not a randomness claim. |
| Claim-list counts | The supplied native lengths represent the same final IO lists. |
| Expected trailer | `DigestRep expected fin` connects the 32 decoded trailer bytes to the frame's model digest. Frame decoding is separate. |

This proves the computed position digest and its comparison. Equality of position
tags is not a proof that full transcript states are equal. This record adds no
cryptographic security or performance claim.

## Replay

Use the pinned D102 tools, built Lean 4.34.1 formal tree, and successful scratch
directories from the published header and fixed-check replays:

```sh
bash results/zk60_cpu_j_position/replay.sh D102_TOOLS BUILT_FORMAL HEADER FIXED_CHECKS
```

The replay verifies all source pins, regenerates and hashes the enlarged
extraction, recompiles the retained header and fixed-check proof sources, and
checks all three new proof modules. Two native fixtures cover every byte of the
join, both hash modes, draw order and preservation of the caller's transcript.
All fixture states and keys are public synthetic constants.

The `second-half` control copies the first 16 bytes into both output halves;
`second-draw` returns the first field challenge twice. Each must fail the intended
Lean theorem, not merely fail extraction, a hash check or a resource limit.
Their logs stay in separate named directories with the standard `CONTROL ...
rejected` receipt in the positive replay log.

## Retained replay

Replay `cff3fca42238` completed with exit 0 on 2026-12-20: 132 seconds,
3.44 GiB peak process RSS, both extraction digests matched, 32 standard-axiom
reports and both native fixtures passed. The changed second-half copy failed
`join_refines` at `PositionBytes.lean:116`; the repeated first draw failed
`tag_refines` at `PositionTag.lean:31`. Neither rejection was a resource failure.
All retained Rust and new Lean source bytes matched the successful replay.
The 32 axiom reports refer only to the successful positive compilation.
The deliberately broken controls have failed compilations and `sorryAx` in
their diagnostic reports; those reports are not accepted proof evidence.
