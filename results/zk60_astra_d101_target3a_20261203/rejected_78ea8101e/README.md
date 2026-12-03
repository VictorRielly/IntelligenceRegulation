# Target 3a activation failure on the first candidate

The optimized Metal download ran **zero times** on all four compact profiles. Claude rejected this revision before timing. Both ordinary and sentinel binaries matched the parent on all 146 ordered proof frames, five intact verifications and 15 damaged-frame refusal errors.

| Profile | A/H sentinel calls | Independent Metal evidence |
| --- | ---: | --- |
| W16R2 | 0 | Expected negative control |
| /1, /2, trained J | 0 in each | Each profile made 26 calls at 36 physical rows and 26 at 42 physical rows, all at depth 21 |
| Public synthetic J31 | 0 | The native fixture recorded 96 Metal commitments, 224 chunks and 4,672 physical rows, with zero fallbacks |

The selector in `78ea8101e` required one extra row on both source commitments. The caller uses zero extra rows for A and two for H, including the two extension-field mask lanes on H. Consequently, the five-profile parity result exercised the existing download path. This finding prompted a corrected selector, a test for the observed caller geometry and a new activation gate. [Native log identities and counts](ACTIVATION.json) · [Ordinary parity](PARITY.json) · [Sentinel parity](SENTINEL_PARITY.json)
