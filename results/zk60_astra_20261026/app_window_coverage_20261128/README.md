# How much author text fits in a W16R2 proving window?

The six-lane prover measured 48.637 padded positions per second. At that rate, the eligible texts in the OpenAI moderation set would account for **4.82 original text positions per second**. ToxicChat would account for **2.80**. A position counts once per post, even if another policy or chunk reads it again. These projections assume continuous proving at the six-lane rate. The native timing used eight public fixtures. The two workloads below were tokenized and planned offline. [Native timing and workload assumptions](../../../research/applications/handoffs/20261126-apps-proving-capacity-by-workload.md)

| Positions across eligible texts | OpenAI moderation | ToxicChat test |
| --- | ---: | ---: |
| Eligible posts | 1,348 | 4,888 |
| Native requests planned | 8,919 | 18,251 |
| Original text positions, once per post | 113,122 | 134,581 |
| Copies for the two additional policies | 226,244 | 269,162 |
| Repeated positions within a policy | 101,935 | 77,884 |
| Fixed policy prefixes and suffixes | 670,101 | 1,369,781 |
| Padding | 30,230 | 484,720 |
| Total positions across all requests | 1,141,632 | 2,336,128 |
| Original positions as a share of total | 9.91% | 5.76% |

Every request has 128 positions. Sexual-content and violence requests reserve 73 for their prompt and suffix. Hate requests reserve 79. On the retained 14-token pilot the three native statements report 117 padding positions in total. That leaves 225 fixed positions and 42 positions reading the 14-token text in three policies. [Signed pilot statement measurements](../app_text_capacity_20261126/RESULT.json)

**Eight tokens is the minimum overlap between adjacent chunks.** The final full chunk ends at the end of the post. For 52 tokens the hate policy plans ranges `[0, 49)` and `[3, 52)`. Their overlap is 46 tokens. This increases the total to 512 positions across four requests, comprising 52 original positions, 104 copies for the other policies, 46 repeated within the hate policy, 304 fixed positions and six padding positions. Of the policy plans with multiple chunks, the final overlap exceeded eight tokens in 2,635 of 2,669 moderation plans and 1,889 of 1,910 ToxicChat plans. [Native-aligned planner](../../../apps/proven-media/proven_media/shieldstral_text.py)

Run `python -IB count_positions.py` with the app's tokenizer environment and the retained [A33 inputs](../../../research/applications/handoffs/20261126-apps-measured-benchmark-fit.md). The script checks coverage and tallies each position for each policy at all 336 supported lengths. It checks the dataset hashes, the earlier eligible and request counts, and the retained native pilot's template and padding counts. The projected rate multiplies the observed native rate by the original-position share. [Counting program](count_positions.py) · [Full counts](COUNTS.json)
