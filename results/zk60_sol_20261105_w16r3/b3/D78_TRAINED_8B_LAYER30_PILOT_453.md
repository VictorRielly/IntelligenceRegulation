# Llama-3-8B layer-30 LowH24 pilot

One shared `G=18` layout retains the legacy output and down-projection matrix words by allowing only decreases in their base shifts. The resulting multipliers preserve the two rational projection gains at the LowH24 word scales. The score shift and EXP exponent move together to preserve the real score slope before rounding. The lowest-change option in that search changes 59 shift fields across the 32 layers. It uses 2,293 A rows and 2,098 H rows per block. This makes it possible to run a numerical pilot with the existing matrices. [Shared layout and multiplier plan](D78_TRAINED_8B_WEIGHT_PRESERVING_LAYOUT_451.json)

Layer 30 uses base score, AO and down shifts of 6, 4 and 5, with multipliers 256 at AO and 8 at down. The EXP exponent becomes 2. Its base gate shift is 7, its gate multiplier is 32 and all features use Standard group `(-1,-10)`. The source fold gives `G=18` and an activation factor of 1,024 before the 16-bit product shift. The pilot checks the folds against the source-derived parameter implementation and rehashes the reused matrix words and small tables. [Pilot configuration](D78_TRAINED_8B_LAYER30_PILOT_452.json) [LowH24 alignment](source-d78-363/hashline/src/private_block/accuracy_aligned.rs#L19)

Both implementations completed the full layer on the same 128-token input. The input is sequence 0 of the archived float calibration, rounded to the pinned legacy residual scale. The pilot checked all 524,288 score and final residual words and all 1,835,008 gate, up and product words per implementation. The LowH24 gates were in `[-278, 586]` within the signed int12 class. The two implementations' 170 scalar cross-checks cover matrix, score and probability-value products. The matrix code uses binary64 operations with an integer partial-sum bound below $2^{53}$. [Pilot code](check_8b_layer30_pilot452.py) [Native witness formulas](source-d78-363/hashline/src/private_block/witness_accuracy.rs#L943)

| Arithmetic | Mean absolute error against the rounded archived float output | Maximum absolute error |
| --- | ---: | ---: |
| Legacy | 31.27 words | 204 words |
| LowH24 pilot | 19.48 words | 129 words |

On this input the pilot reduced mean absolute residual error by 37.7%. The two integer outputs differ at 517,820 coordinates, so preserving the rational gains still changes the quantized forward. This is one layer driven by rounded float residuals. The remaining archived sequences, a full integer run from token input, D32 held-out metrics and native proof verification are still outstanding. [Numerical results](D78_TRAINED_8B_LAYER30_PILOT_452.json)
