# W16R3 finite generator comparison

The isolated Lean lemmas establish an additive budget for replacing the W16R3 prover's private generator by ideal coins. If the finite joint generator comparison costs `η` and the ideal sampling cap has tail probability `δ`, the uncapped comparison costs `η + δ`. The same simulator then gives the native event bound `εideal + η + δ`. The proof uses the established M-3 route and leaves the generator's cryptographic security as a premise. [Lean source](GeneratorCoinLift489.lean) [Axiom audit](GeneratorCoinLift489.log) [Project ruling L-2](../../../docs/zkmatrix-poc/ZK60_HASH_LAYER_AND_FS_LIFT_DISPOSITION.md#2-rulings)

## The finite generator premise

The source has three OS-seeded streams. The two endpoint seeds have distinct public role bytes and the run seed names the run profile. A seed is 32 OS bytes. The code derives a key with keyed BLAKE3 on the public seed label and domain, then expands each counter with unkeyed BLAKE3 XOF over the 32-byte key and the eight-byte counter. A comparison for this code must cover the joint finite tapes together with the public hash and transcript interface used in the proof experiment. It must price distinguishers with the time to run the prefix experiment and the declared public query budget. An adaptive caller may choose later admitted inputs using earlier results. We count requests even if a proof eventually refuses. [Frozen generator](source-d78-363/zkp-core/src/rng.rs) [Seed domain builders](source-d78-363/hashline/src/private_block/hash_domain.rs)

The 488 census gives the three prefix caps below. Each block expands to 8,192 bytes. The candidate column allows up to three 128-bit words for a field draw. Salts use four 64-bit words in either accounting. This bounds distinct logical counter blocks, including blocks that bulk generation visits speculatively. [Source and wire census](D78_TRAINED_8B_WHOLE_RUN_DRAW_CENSUS_488.md)

| Stream | Current sampler blocks | Exact sampler cap |
| --- | ---: | ---: |
| Input endpoint | 14 | 25 |
| Output endpoint | 14 | 25 |
| Run | 476,509 | 1,403,093 |
| **All three** | **476,537** | **1,403,143** |

For `R` requests, `η` can be a joint bound for all those finite tapes. A per-stream hybrid can supply it by summing individual bounds where each replacement holds in the shared oracle and adaptive context. The numerical value of `η` remains a premise.

## Comparing the uncapped experiments

In the finite experiment, stop at the first field draw whose three candidates all fall in the rejected tail. Keep the flag for this stop separate from the protocol's own refusal outcome. The finite program has two Boolean decisions:

- The lower decision returns success only if the observer outputs true before a stop.
- The upper decision also returns success when the finite program stops at the sampling cap.

On all tapes that stay within the cap, the finite and uncapped decisions agree. For the other tapes, the two finite decisions bracket any uncapped result. `cap_events` proves these inclusions and bounds the width of the ideal bracket by the ideal probability of stopping at the cap. `uncapped_gap` uses the finite generator bound on the lower decision in one direction and on the upper decision in the other. In either direction the error is `η + δ`, even though the native cap probability is unspecified. This avoids a separate generator comparison to bound the native cap event.

For independent ideal stream bytes, the chance that one field draw reaches the cap is `(t / 2^128)^3`, where `t = 2^128 mod p`. The accepted residues are uniform, independently of the number of retries. Fresh independent words after the accepted draw also preserve the ideal salt distribution. Union over the source count of at most `237,211,244` field draws per request. `eightB_cap_mass_lt` verifies the exact integer comparison, so `δ ≤ R·2^-164` is valid for this run shape. The arithmetic and bracket apply even on traces that return an ordinary protocol refusal. For those traces the observer's event can include the refusal outcome. [Exact sampling prototype](D78_EXACT_FIELD_SAMPLER_487.md)

## What transfers to the privacy statement

Apply the bracket to each observer's output event and then apply `simulator_gap`. The resulting upper bound on either probability difference to the same simulator is

\[
\varepsilon_{\mathrm{ideal}}(q,R)+\eta(q,R)+R\,2^{-164}.
\]

This compares one real execution with the leakage simulator. Comparing two real inputs by triangle inequality would charge the two relevant distances. The formal D76 statement is quantified over a random oracle and uniform coins. The native transfer is computational and depends on the finite generator premise and correspondence between the executable prover and the ideal coin program. It also needs a residual budget for the additional terms before asserting the same numerical target for the executable. [Approved formal definition](../../../formal/ZK60Formal/Statements.lean#L329)

For the current 128-bit reduction, its raw-field union bound of about `2^-68.1784` per run still enters the simple data-processing argument. The isolated exact sampler identifies a way to remove that reduction term in the ideal stream. Native whole-view correspondence and the generator assumption remain separate obligations.
