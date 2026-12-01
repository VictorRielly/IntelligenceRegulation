# Native W16R3 exact sampler integration

An isolated CPU build exercised the ordinary W16R3 token prover with the exact field sampler. The public two-block rung called all three OS-seeded stream constructors in the expected order, produced four correctly sized frames, verified them and passed both owner checks. Its next token also matched the independent reference. The same test binary passed an existing honest token-run control using the default constructor. [Sealed scope](D78_EXACT_TOKEN_BATCH_490_SPEC.json) [Guarded result](d78-exact-token-validation490/RESULT.json)

| Guard leaf | Run | Result |
| --- | --- | --- |
| Offline optimized CPU build | `19ac2e959ddb` | Exit 0, peak 4.38 GiB |
| Existing default token test | `5649d2585666` | One passed |
| W16R3 exact-sampler token test | `c2ea2d8d3bbf` | One passed, three streams and four verified frames |

The 490 experiment used a constructor callback. Inspection found that this conflicts with two current source checks. S25 requires the direct mutable stream to reach consumers inside `prove_token_run_with`. S26 requires the endpoint constructor line to name its seed-domain builder. The successful 490 tests exercise integration and verifier compatibility. The source gates still matter for subsequent candidates.

The separate 491 source uses the original direct OS constructors and opts the newly constructed streams into exact mode through test-only hooks. Removing the two hooks recovers the byte-identical endpoint and run modules from the baseline. Each hook changes only the field sampling mode of an already constructed generator. Rustfmt parsed all four changed modules. The 491 candidate's native test and full source-gate execution are pending. [491 source seal](SOURCE-d78-exact-token491.json)

The tested scope is CPU and public synthetic inputs. The trained 8B proof, deployed profiles, and runtime benchmark records remain separate. The generator and whole-view assumptions from 489 still apply to any privacy claim. [Generator lift](D78_GENERATOR_COIN_LIFT_489.md)
