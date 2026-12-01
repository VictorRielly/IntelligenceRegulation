# Held-out 32-layer exact sampler validation

The guarded CPU run passed all 32 layer comparisons. The frozen earlier verifier accepted all 34 frames and reported a 97-bit whole-run floor. Both owner checks passed, including the exact held-out prompt and independently computed next token. The receipt contains 772,144,912 bytes. I rehashed all published frames and confirmed the verified statement's trained identity, profile and geometry. [Run result](d78-trained-8b-exact-draw502/RESULT.json) [Terminal record](d78-trained-8b-exact-draw502/attempt-000/terminal.json)

The native audit matched all 137 expected commitment intervals. The three streams consumed **237,211,244 field draws and 3,387,392 salts**. The run stream's 135 intervals form a continuous sequence with no overlaps or gaps, and there are two single-commitment endpoint streams. Every frame-end cursor matched the last commitment in its frame. The natural run recorded zero rejections. The separate primitive test forced a rejection and checked that scalar and bulk sampling gave the same results and counts. [Draw intervals](d78-trained-8b-exact-draw502/attempt-000/draw-intervals.json) [Primitive test log](d78-trained-8b-exact-draw502/attempt-000/primitive.log)

| Guarded stage | Run | Outcome |
| --- | --- | --- |
| Primitive tests | `6c1f47b8550e` | Passed, including forced rejection and cursor accounting |
| Offline optimized build | `aa9c58b1cb1c` | Passed |
| Held-out trained proof | `c810b24f0415` | 32 layers, 34 frames |
| Fresh verification | `cb7e4f6a6ceb` | Prior verifier accepted the complete receipt |
| Input owner | `9ba5546a3420` | 128 input tokens checked |
| Output owner | `4b2fe8e9a64c` | Independent next token matched |

I stopped two preparatory checksum passes while diagnosing delays from inherited evidence and repeated import traversal. The completed preflight pinned the files used by this batch, traversed each local dependency once, and sealed 1,252 hashes. The controller rehashed that scope before the first guarded stage. [Sealed batch](D78_TRAINED_8B_EXACT_DRAW_502_SPEC.json)

## Instrumentation scope

The isolated `d78-heldout-exact-audit` feature selects exact field sampling for the held-out 32-layer W16R3 token proof. The CLI starts the audit after witness sealing and before preparing the two token endpoints. Each endpoint and the run construct their own OS-seeded generator and enable the sampler before their first draw. The feature requires the full trained token profile and the ordered layer list from 0 through 31. [CLI preparation](source-d78-heldout-exact501/hashline/src/private_block/token_io/cli.rs) [Audit session](source-d78-heldout-exact501/hashline/src/private_block/token_io/run.rs)

The audit records cumulative accepted base-field draws, salts, rejected candidates and logical 64-bit words at stream starts, commitment boundaries and frame ends. Scalar draws count every candidate. Bulk draws count the retained prefix, then let the scalar recovery count from the first rejection. The private trace carries counts and cursor positions. The test controller checks every interval against the independently derived `B`, `A`, `M` and `H` geometry, verifies that the cursor accounts for every draw, and requires the frame end to match the last commitment's cursor. [RNG accounting](source-d78-heldout-exact501/zkp-core/src/rng.rs) [Trace and receipt checker](run_8b_exact_draw_validation502.py) [Earlier source census](D78_TRAINED_8B_WHOLE_RUN_DRAW_CENSUS_488.md)

The earlier run authenticates the D32-passing refit and the held-out input. The audit covers this one trained profile and its exact-sampler CPU execution. The concrete generator comparison and full executable privacy proof remain open. [Earlier held-out validation](D78_TRAINED_8B_HELDOUT_VALIDATION_484.md) [Accepted-residue law](D78_ACCEPTED_SAMPLER_FIBERS_503.md) [Ideal generator accounting](D78_TRAINED_IDEAL_GENERATOR_ADDRESSES_504.md)
