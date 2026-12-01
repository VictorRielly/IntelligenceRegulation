# W16R3 trained 8B whole-run randomness census

The D32-passing W16R3 refit in native run 480 schedules **237,211,244 field draws and 3,387,392 salts** per complete T128 token run, including both token endpoints. The census uses frozen prover source and the admitted 32-layer calibration. I independently reproduced the counted lengths and headers of all 34 verified frames and rehashed their 772,144,912 bytes. [Census and pins](D78_TRAINED_8B_WHOLE_RUN_DRAW_CENSUS_488.json) [Reproduction](count_8b_run_draws488.py)

| Component | Field draws | 32-byte salts |
| --- | ---: | ---: |
| Input endpoint | 2,816 | 2,048 |
| Output endpoint | 2,816 | 2,048 |
| Stage IN, including B₀ | 219,136 | 69,632 |
| 32 blocks, each with its outgoing boundary | 236,270,208 | 3,276,800 |
| Stage OUT | 716,268 | 36,864 |
| **Total** | **237,211,244** | **3,387,392** |

The stream has 137 commitments. Each of the 33 boundaries contributes its draws once at commitment time, even though the next segment reads its opening. Each H commitment draws `n−1` words for each of its two zero-sum rows. The M blinding coordinates overwritten after drawing still consume randomness and are included. The transport check covers shape and provenance, while the earlier native check supplies proof verification. [Native held-out validation](D78_TRAINED_8B_HELDOUT_VALIDATION_484.md)

## Finite generator budget

The source creates three OS-seeded generators, one for each endpoint role and one for the run. It reads 32 OS bytes per generator, derives a stream key and expands each logical counter block to 8,192 bytes. Counting distinct logical blocks separately by stream gives 476,537 total for the existing sampler. The same draw schedule with a budget of three 128-bit candidates per field draw needs at most 1,403,143 distinct logical blocks. The count permits repeated computation of a block by the parallel fill path.

Under independent ideal stream bytes, the existing reduction's raw field-tape union bound is about `2^-68.1784`. Under the exact sampler prototype, truncating the ideal experiment after three rejected candidates on one draw costs at most `2^-164.1784` per world here, using `237,211,244 · (t / 2^128)^3` for `t = 2^128 mod p`. In the exact prototype the retry loop itself is unbounded. The truncation is a coupling device for bounding the number of generator queries. [Exact sampler prototype](D78_EXACT_FIELD_SAMPLER_487.md)

These inputs give a finite stream length for the computational generator argument on the trained profile. The generator assumption and the proof that the whole accepted view has the required law remain open. The counts are source-derived for the qualified CPU run. The R13 classifier and other W16R3 calibrations require their own census.
