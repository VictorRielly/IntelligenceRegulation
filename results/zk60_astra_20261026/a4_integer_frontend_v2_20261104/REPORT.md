# Mean-centered integer image frontend

The previous candidate quantized folded convolution weights but kept a bias
computed from the unquantized weights. Their normalization-mean cancellation
therefore drifted. This successor computes the public bias from the quantized
weights and the fixed processor mean. Raw RGB8 input, int8 weights, execution
relations, range bounds and downstream FP32 model remain unchanged.

A new exact-rational control fails on the old calibration and passes on this one.
All seven arithmetic/layout/range controls pass. The trained-profile audit checks
every bias/gain and 8,192 fixed weight samples. The independent integer execution
audit checks 1,572,864 normalized outputs and 786,432 vocabulary entries. All six
inputs, prompts, float convolution/norm/projector outputs and complete baseline
vocabulary logits are byte-identical to the predecessor; only the bias array
changed among the quantized parameters. All source pins remain intact.

| Synthetic input | Norm RMS error before | After | Verdict-margin error before | After |
|---|---:|---:|---:|---:|
| square_checker | 0.000761 | 0.000538 | 0.032555 | 0.038124 |
| landscape_ramp | 0.029992 | 0.000937 | 0.219791 | 0.006441 |
| portrait_ramp | 0.038709 | 0.001117 | 0.180553 | 0.219009 |
| black | 0.000323 | 0.000607 | 0.011127 | 0.014791 |
| white | 0.000990 | 0.000596 | 0.000025 | 0.000769 |
| uniform_seed_29 | 0.001518 | 0.000855 | 0.023199 | 0.023771 |

The worst landscape/portrait normalization error falls from 0.396692 to 0.007718
(about 51 times smaller). Nevertheless, portrait verdict-margin error grows from
0.180553 to 0.219009, and black normalization error grows. All six easy negative
verdicts still agree, with no arithmetic refusal. These mixed downstream results
are retained; they do not establish a general fidelity improvement or quality pass.

This is a partial integer frontend followed by the unchanged FP32 vision encoder,
projector and text decoder. It is not a native image proof or adopted model profile.
Full encoder/projector integer calibration, fixed image quality evaluation and the
earlier 448px intermediate mismatch remain open. Both candidates are retained.
The next calibration must be judged on the full image path and fixed data.

Evidence: bias-comparison.json, final-audit.json, profile-rational-audit.json,
source-plan.json, candidate.patch, tests.log and the guarded attempt records.
