# T5 baseline diagnostic (not the candidate)

`stage_baseline_census.py <pristine native/bat.rs> <new diagnostic bat.rs>` authenticates the exact BAT file before adding two calls. Use the generated file only in Astra's separate census tree. Do not run the diagnostic as a timing binary or replace the ordinary checkout. The Rust helper obtains `terms` immediately before the paired first-W2 `add_terms` call, after the same draw and row-weight computation on both sides. It never changes the input, weights or return path. The separate `batch_from_source` reports off-path use only. A zero activation field is appropriate for **every** row in a baseline executable that has no new kernel.

Each line is `D101_T5_BASELINE` followed by whitespace-delimited `name=value` scalars. Join to a specific prove/check request and block from the existing native harness context, not `encoder.is_some()` or the order of concurrently interleaved stderr lines. Keep fixed-coin proof/check processes or phase markers distinct. Verify the file and run identities outside the counters.

| Field | Definition |
| --- | --- |
| `path`, `eligible` | `paired` with `1` exactly at A=36 H=40 data rows, both widths `2^20`, extent 128, 7 row variables. Other paired geometry and `unpaired` are `0`. W16R2 must have no eligible paired call. |
| `terms`, `evals`, `short`, `long` | Total weighted terms, terms with a point, then the partition of eval terms into depth `<8` and `≥8`. Constants are `terms-evals`. Only on eligible rows. |
| `bad` | Long terms with invalid range, width, depth or dyadic alignment. Nonzero invalidates the counted support claim and is a proposed whole-call decline. |
| `keys` | Number of distinct exact arrays of sixteen raw canonical limbs of the last eight coordinates, among geometrically valid long terms. No hashes or coordinates are emitted. |
| `visits` | `Σ (term.len/256)` over the valid aligned long terms. Count before testing whether a coefficient is zero. |
| `occupied` | Number of distinct exact `(suffix key, absolute column interval [256b,256b+256))` cells. The diagnostic uses a bitset union per raw key and counts set bits. It does not count values or group coefficient sums. |
| `redundant`, `removed_products` | `visits-occupied` and `(visits-occupied)×255`. A structural opportunity, not measured eliminated work. Candidate parity needs actual low-tree flushes and separate zero-scale skips. |
| `candidate_preflight`, `activation` | `candidate_preflight=1` when `bad=0` and `keys≤32` on the admitted geometry, otherwise no support claim. This is not activation. Baseline always prints `activation=0`. |

Independent cross-check suggestion: for each exact suffix, sort the half-open microtile-index intervals by start, merge overlaps and touching intervals, then sum interval lengths. Compare that separately implemented interval-union count to `occupied`; don't merely subtract the counters or reconstruct the same bitsets. Fixed and fresh compact rows should both be checked against the original `visits` geometry, with any differences preserved. Fixed expected `bad=0`, `terms=3267`, `evals=1681`, `short=24`, `long=1657`, `keys=27`, `visits=347040`, `occupied≤110592`, `redundant≥236448`, `candidate_preflight=1`. W16R2's negative is the absence of eligible rows in its independently verified log. Keep exact ordered-frame and refusal parity on the baseline overlay. No build or launch was done when drafting the overlay during the T4 reservation.
