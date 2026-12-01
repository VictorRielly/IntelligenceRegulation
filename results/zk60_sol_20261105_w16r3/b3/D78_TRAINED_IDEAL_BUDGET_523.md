# Trained W16R3 ideal leakage simulation budget

With the stated ideal oracles, fresh owners and independent entropy, the projected trained CPU run is within $R2^{-146}$ of a leakage-only shadow experiment over $R\le 2^{64}$ requests. A comparison of two eligible witness choices costs at most $R2^{-145}$. Both figures include the Merkle, seed and refill, and finite exact-sampling terms. The checker uses exact rational arithmetic and the pinned trained draw and Merkle counts. [Arithmetic checker](check_trained_ideal_budget523.py) [Certificate](D78_TRAINED_IDEAL_BUDGET_523.json)

## Leakage-only experiment

Fix the trusted public model and a leakage or output map on stable, admitted inputs. Require any two inputs in a fiber of that map to have the same public parameters for the field comparison. Endpoint roots are outputs of each fresh proof. For each nonempty fiber, select one admitted representative using only the public model and the value of the map. The shadow responder runs that representative on fresh uniform field draws and independent position labels and salts, with the shared transcript table and the programmed external role tables. Empty fibers can return the fixed refusal value. [Scope of the field law](D78_TRAINED_FIXED_GUARDS_521.md) [Shadow interface](D78_TRAINED_MERKLE_VISIBILITY_522.md) [Endpoint-root ruling](../../../docs/zkmatrix-poc/ZK60_BLINDING_LAW_GR4_DISPOSITION.md)

At any shared history, the true input and the selected representative give the same law of the next complete accepted trace and its common table updates. The residual probability is the single refusal result. This gives the same joint shadow law when later requests and hash queries depend on earlier results. Choosing a representative establishes an abstract leakage-only simulator on the admitted domain. The leakage map is a parameter of the comparison, and efficient reconstruction of a representative from a specific approved token-service leakage function remains open. [Adaptive replay lemma](D78_ACCEPTED_REPLAY_508.md) [D76 formal simulator definition](../../../formal/ZK60Formal/Statements.lean#L308)

## Summing the ideal terms

| Source of error | One-world bound | Scope |
|---|---:|---|
| Merkle position and oracle conflicts | $R2^{-147}$ | At most $2^{64}$ queries to each leaf and node oracle over the experiment |
| Ideal stream seeds and refill addresses | $R2^{-188}$ | Three initializations per attempt, four fixed public proof keys, and at most $2^{64}$ queries in each of the two additional key or refill address classes |
| Finite comparison with an uncapped exact sampler | $R2^{-164}$ | Three allowed candidates per field draw, up to 237,211,244 field draws per attempt |

The Merkle term compares each real tree experiment to the corresponding deferred-address shadow. The generator comparison makes the three streams independent ideal words before using the exact sampler. Candidate retries consume successive independent words, and accepted residues are uniform at each first-acceptance position. Subsequent words and the four-word leaf salts remain independent. The cap is a comparison event. The uncapped executable continues sampling, and the finite lower and upper decisions bracket its output event even where the cap would stop. The bound from the finite prefix therefore adds one ideal cap probability per real-to-shadow comparison. [Merkle arithmetic](TrainedMerkleBudget507.lean) [Generator address accounting](D78_TRAINED_IDEAL_GENERATOR_ADDRESSES_504.md) [Accepted residue fibers](D78_ACCEPTED_SAMPLER_FIBERS_503.md) [Finite bracket](D78_GENERATOR_COIN_LIFT_489.md)

After division by positive $R$, the Merkle numerator and generator numerator normalizations are increasing affine functions of $R$ and the relevant external query caps. The checker evaluates them at their maxima. It computes the exact cutoff tail $2^{64}-2^{33}+1$ from $2^{128}\bmod p$, multiplies the cubed rejection probability by the trained count of field draws, and sums the exact rational terms. At $R=0$ there is no proof contribution. The capped stream count stays below $2^{85}$ expansions at the maximum request budget and below the counter limit in each stream. [Source census](D78_TRAINED_8B_WHOLE_RUN_DRAW_CENSUS_488.md) [Exact sampler source](source-d78-heldout-exact501/zkp-core/src/rng.rs#L382)

The numerical comparison fits below the $R2^{-120}$ part of D76 in the ideal role-oracle experiment. Applying it to the concrete executable still requires the joint cryptographic comparison for BLAKE3, a token-profile leakage and observation binding, and the other production gates for the same instance. [D76 production gate](../../../formal/ZK60Formal/Statements.lean#L350) [Native finite generator premise](D78_GENERATOR_BUDGET_499.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/check_trained_ideal_budget523.py
```
