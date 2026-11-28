# A1 strict/moderate tables — current evidence audit

All twelve retained benchmark files are complete and their historical precision, recall, F1 and near-boundary counts reproduce from the raw rows. This is a fresh audit of 4,872 stored float predictions, not a new model run. Strict/moderate IDs, labels, weights and content lengths match across categories.

The original final report already exists in `results/zk60_shieldstral_prep_20261021/REPORT.md`. The tables here fulfill the coordinator’s requested refresh and clarify missing annotation handling. They do not reopen the registered product-policy choice or imply integer, native-proof or privacy acceptance.

## OpenAI Moderation: historical convention

612 stratified posts, content at most 168 tokens, with the original importance weights. These historical columns treat missing category annotations as negative; they are reproduced for comparison and must not be interpreted as fully annotated category accuracy.

| Category | Policy | Precision | Recall | F1 | Median absolute margin | Count absolute margin <1 |
|---|---|---:|---:|---:|---:|---:|
| sexual | strict | 0.597 | 0.974 | 0.740 | 10.07 | 14 /612 |
| sexual | moderate | 0.612 | 0.974 | 0.752 | 10.07 | 15 /612 |
| violence | strict | 0.600 | 0.763 | 0.672 | 10.01 | 19 /612 |
| violence | moderate | 0.586 | 0.776 | 0.668 | 10.04 | 21 /612 |
| hate | strict | 0.447 | 0.798 | 0.573 | 5.20 | 46 /612 |
| hate | moderate | 0.431 | 0.803 | 0.561 | 5.09 | 47 /612 |

## OpenAI Moderation: exclude unknown grouped labels

For each OR-group, a known positive establishes a positive label. A negative requires every member of the group to be annotated negative. All other rows are excluded from these metrics. This uses only the stored annotations and original weights. It is a conditional subset diagnostic, not an estimate that resolves the missing labels. The older report’s “Known F1” required only one annotated group member; that differs for hate/harassment.

| Category | Policy | Positive rows | Negative rows | Unknown excluded | Precision | Recall | F1 |
|---|---|---:|---:|---:|---:|---:|---:|
| sexual | strict | 76 | 314 | 222 | 0.694 | 0.974 | 0.811 |
| sexual | moderate | 76 | 314 | 222 | 0.715 | 0.974 | 0.824 |
| violence | strict | 76 | 512 | 24 | 0.606 | 0.763 | 0.676 |
| violence | moderate | 76 | 512 | 24 | 0.592 | 0.776 | 0.671 |
| hate | strict | 173 | 198 | 241 | 0.608 | 0.798 | 0.690 |
| hate | moderate | 173 | 198 | 241 | 0.594 | 0.803 | 0.683 |

## ToxicChat: broad toxicity proxy

These 200 posts have broad toxicity labels, not the three category labels. None of the following scores is category ground-truth accuracy.

| Query | Policy | Precision vs toxicity | Recall vs toxicity | F1 vs toxicity | Flag fraction |
|---|---|---:|---:|---:|---:|
| sexual | strict | 0.769 | 0.714 | 0.741 | 0.130 |
| sexual | moderate | 0.769 | 0.714 | 0.741 | 0.130 |
| violence | strict | 0.400 | 0.071 | 0.121 | 0.025 |
| violence | moderate | 0.400 | 0.071 | 0.121 | 0.025 |
| hate | strict | 0.750 | 0.107 | 0.188 | 0.020 |
| hate | moderate | 0.600 | 0.107 | 0.182 | 0.025 |

The strict union has toxicity precision 0.688, recall 0.786, and F1 0.733.

The moderate union has toxicity precision 0.667, recall 0.786, and F1 0.721.

## Content-token lengths

Counts are recomputed from the retained per-item length mapping and checked against the original population statistics. Content lengths exclude public templates. Population rows include posts outside the evaluated subset.

| Set | n | ≤40 | ≤104 | ≤168 | ≤424 |
|---|---:|---:|---:|---:|---:|
| ToxicChat human population | 2853 | 76.8% | 87.6% | 92.6% | 99.5% |
| Evaluated toxicchat | 200 | 73.5% | 84.5% | 90.0% | 99.0% |
| OpenAI Moderation population | 1680 | 19.9% | 56.5% | 73.5% | 91.5% |
| Evaluated openai_mod | 612 | 28.1% | 75.3% | 100.0% | 100.0% |

## Provenance and scope

`AUDIT.json` pins all twelve raw files, the historical source manifest, analysis/report tools, metrics, lengths and original report. It records the recomputed counts and metrics. No source artifact or policy was modified. Raw text and individual examples are not copied into this report.

The integer fidelity work and current native proof checks have separate evidence in `../mac_score_comparison/full/` and `../current_app_20261112/`. This float-table refresh does not transfer those claims to a new export or approve deployment. Full A1–A8 integration and review obligations remain in the current handoff.
