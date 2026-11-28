# Which benchmark positives can the installed app accept?

The installed app accepts 1,348 of 1,680 OpenAI moderation prompts (80.2%). Among the 237 prompts annotated positive for sexual content, only **120 fit (50.6%)**. Of the 117 excluded, 40 exceed the character limit alone, one exceeds the token limit alone and 76 exceed both. A study that starts with accepted submissions would omit almost half of these positive examples before the classifier produces a verdict. [A33 submission gates](../../../research/applications/handoffs/20261126-apps-measured-benchmark-fit.md) · [Counts](COUNTS.json)

| OpenAI evaluation group | Known positive texts | Accepted positives | Accepted requiring multiple chunks in this policy | Accepted negatives / known negatives | Accepted unknowns / unknowns |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sexual | 237 | 120 (50.6%) | 101 | 557 / 744 | 671 / 699 |
| Violence | 94 | 81 (86.2%) | 41 | 1,193 / 1,353 | 74 / 233 |
| Hate or harassment | 207 | 185 (89.4%) | 103 | 419 / 555 | 744 / 918 |

I used the project's existing A1 label groups. A group is positive if any constituent annotation is positive. A negative requires an explicit zero for every constituent. Other combinations are unknown. Each row of the table partitions the same 1,680 prompts. A prompt can be positive in several groups. These are input eligibility counts. Computing classifier recall requires predictions on the evaluated posts. [A1 group definitions and earlier evaluation](../a1_report_refresh_20261112/REPORT.md) · [OpenAI's annotation definitions](https://github.com/openai/moderation-api-release/blob/f4ab51b5edd3bfbcb349a56324274235b674e0e4/README.md)

## A multi-chunk quality check the earlier evaluation did not cover

The earlier 612-row float evaluation includes 76 of the 120 accepted sexual positives, 76 of the 81 violence positives and 173 of the 185 hate or harassment positives. The remaining **56 benchmark rows** have 61 positive policy labels between them, comprising 44 sexual, five violence and 12 hate or harassment labels. Every one of those 61 policy plans needs multiple chunks. Exercising all three app policies on those 56 submissions would require **855 native requests**. Checking only the policies with a known positive annotation would require 303. Two pairs of rows have identical text after trimming. The 56 submissions represent 54 distinct texts and 59 distinct positive text–policy pairs. The request totals count every submission. The joined rows match the retained sample IDs and their full sets of source annotations. [Historical sample audit](../a1_report_refresh_20261112/AUDIT.json) · [Coverage and request counts](COUNTS.json)

The subsequent [numerical evaluation of all 855 windows](../app_multichunk_quality_20261128/README.md) reports decisions per benchmark submission and per distinct positive text–policy pair.

In ToxicChat's 0124 test split, **314 of 362 toxicity-positive messages fit (86.7%)**, against 4,574 of 4,721 toxicity-negative messages (96.9%). Among rows marked as human-annotated, the positive counts are the same and 2,395 of 2,491 negatives fit (96.1%). Of the 314 accepted positives, 111 require at least one app policy to split the text. ToxicChat records broad toxicity. The CSV supplies no per-policy ground truth for this comparison. [ToxicChat dataset card](https://huggingface.co/datasets/lmsys/toxic-chat/blob/main/README.md)

Run `python -IB check.py` with the app's tokenizer environment, the two retained A33 inputs and the recorded A1 sample. The script rehashes the inputs and uses the app's normalization, pinned tokenizer and policy planner. Its output contains aggregate counts. A second count using A33's independent byte-pair encoder, the closed-form chunk counts and the historical strict-policy ID roster reproduced the eligible and multi-chunk counts in all 13 label groups, as well as all five totals for the 56 submissions. [Reproduction](check.py) · [Independent encoder](../../../research/applications/handoffs/20261126-apps-measured-benchmark-fit.md)
