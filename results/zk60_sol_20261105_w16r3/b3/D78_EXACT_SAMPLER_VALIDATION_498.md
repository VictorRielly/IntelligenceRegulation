# W16R3 exact sampler and source gate validation

The isolated source497 candidate passed the optimized CPU build, all 20 S25 tests, all 8 S26 tests and both requested token proof tests. The exact-sampler test seeded the input, output and run generators through their direct OS constructors. On the public two-block W16R3 rung it verified four proof frames, matched the independent next-token computation and passed both owner checks. [Sealed commands and inputs](D78_EXACT_TOKEN_BATCH_498_SPEC.json) [Combined result](d78-exact-token-validation498/RESULT.json)

| Guarded stage | Run | Result |
| --- | --- | --- |
| Offline optimized build | `bdd2382db9cd` | Exit 0, peak 4.37 GiB |
| S25 source checks | `c17639e0ed96` | 20 passed |
| S26 seed domains | `446a823130a4` | 8 passed |
| Existing default token proof | `79a47bf1a86f` | 1 passed |
| W16R3 exact-sampler token proof | `6abff51b546e` | 1 passed |

The initial source491 build passed. Its S25 test exceeded my 4 GiB guard cap, so the guard stopped it before an assertion result. Recovery 494 reused that binary with the previously exercised 9 GiB cap. It passed 19 S25 tests and isolated one exact layout assertion that expected four generator fields. Source497 updates that assertion to pin all five private fields, checks that the selector only changes the Boolean mode, and keeps the existing no-accessor scan. Relative to source491, the only source edit is S25's layout assertion and its explanation. [Initial guard stop](d78-exact-token-validation493/attempt-000/s25.guard.json) [Recovery assertion](d78-exact-token-validation494/attempt-000/retry-s25.log)

I independently rehashed all 370 sealed inputs, the test executable and the four test logs. The session exited 0. The proof fixture is public synthetic input on CPU. The trained 8B receipt used the earlier frozen sampler. The finite generator assumption, per-draw accounting and whole-run privacy proof remain open. [Terminal record](d78-exact-token-validation498/attempt-000/terminal.json) [Trained 8B validation](D78_TRAINED_8B_HELDOUT_VALIDATION_484.md) [Generator budget](D78_GENERATOR_BUDGET_499.md)
