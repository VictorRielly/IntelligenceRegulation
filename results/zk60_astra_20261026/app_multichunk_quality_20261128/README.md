# What later chunks change in the installed classifier

On 56 eligible benchmark submissions, the installed W16R2 integer model flagged **60 of 61 known-positive policy labels** when every chunk was evaluated. The first chunk alone flagged **54 of 61**. Later chunks also raised flags for **11 additional known-negative labels**, taking that count from **1 of 63 to 12 of 63**. One known-positive violence label went undetected across all its chunks. The app uses every chunk, and the first-chunk result is a paired comparison on the same submissions. [Numerical results](RESULT.json)

| Benchmark group | Known positive labels | Flagged on first chunk | Flagged on any chunk | Known negative labels | Flagged on first chunk | Flagged on any chunk |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Sexual | 44 | 42 | 44 | 12 | 0 | 4 |
| Violence | 5 | 2 | 4 | 29 | 1 | 7 |
| Hate or harassment | 12 | 10 | 12 | 22 | 0 | 1 |
| **Total** | **61** | **54** | **60** | **63** | **1** | **12** |

The other 44 policy labels were unknown in the dataset. Two received a model flag. Among the six positives missed by the first chunk, the model first flagged one on chunk two, two on chunk three, two on chunk four and one on chunk five. [Independent head and aggregation check](AUDIT.json)

## Which posts were evaluated

The selection includes every app-eligible OpenAI moderation row with a known positive label in at least one of the three A1 groups that was absent from the earlier 612-row evaluation. These texts span 170–330 content tokens after the app trims them. Every selected row already has at least one positive annotation, so the counts describe this long, positive-selected subset. Estimating accuracy for general traffic requires a representative sample. [Selection and annotation rules](../app_benchmark_label_coverage_20261128/README.md)

There are 56 distinct dataset rows and **54 distinct trimmed texts**. Two pairs of rows repeat their text and positive sexual annotation. Counting each positive text–policy pair once gives **58 of 59 detected using all chunks, compared with 52 of 59 on the first chunk**. Within this count, the complete plans detected 42 of 42 sexual, four of five violence and 12 of 12 hate or harassment positives. Missing annotations stay unknown. [Distinct-text counts](AUDIT.json)

## What was checked

The app's tokenizer and exact policy windows supplied 273 sexual, 273 violence and 309 hate or harassment requests. All 855 windows used 128 positions and ended at the real policy suffix. The numerical evaluation loaded the installed uniform-calibration export and applied the frozen A29 embedding, all 26 integer layers and the profile's classifier head. All 855 windows completed without a recorded stack or head refusal on that head. The 28 guarded CPU stages accumulated 31.3 minutes of child wall time. This study measured model decisions. Fresh proof receipts and end-to-end guest transfer require a separate native run. [Input digests](PREFLIGHT.json) · [Numerical evaluator and guard](study.py) · [Earlier publisher attempt](../app_multichunk_pilot_20261126/README.md)

Thirteen further windows had exact input-ID matches in the archived A29 evaluation, including all three categories and both verdict signs. All 13 reproduced both archived integer margins. A second implementation read each final residual vector and recomputed both margins with integer square roots, quotient and remainder checks, and a dot product against the pinned weights. It matched 1,736 margins across the 855 study windows and 13 controls. It also checked all 26 stage journals and independently obtained the 168 post–policy decisions using the app's aggregation function. [Audit code](audit.py) · [Historical reference check](REFERENCE.json)

On the installed research Mac, `python -IB inputs.py` reproduces the preflight. The reconstruction uses the pinned OpenAI dataset, tokenizer, A1 benchmark files and the retained A29 input IDs, offsets and row-level verdicts. `python -IB audit.py prior` checks the historical controls against the retained A29 final residual. `python -IB audit.py current` checks the completed study using its owner-local numerical intermediates. The published results contain aggregate counts. [Input reconstruction](inputs.py)
