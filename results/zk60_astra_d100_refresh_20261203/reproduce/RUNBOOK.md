# Reproduce the compute refresh

Run from the repository root with the project Python used by D100. The required Python modules come from the checked-in D100 and D101 result packages. The two commands below only read the supplied benchmark records and write the named JSON files. The measured native first parent is `932d6a828d7eb31f3738592c922eb299dd495413`. The production checkpoint used for the tree comparison is `dac2da98be133aadf088433c244395676adf8709`.

Use the original private Target 4 work directory for byte-for-byte replay. It has `pinned/{parent,candidate}/study`, the two staging manifests, and a sibling `timing` directory containing serial run indices and stream records. Keep receipt bodies and request material in private storage. The archived public report supplies the admitted guard IDs and digests for the native phase, device and exclusive opening clocks.

```sh
set -eu
tools_dir=results/zk60_astra_d100_refresh_20261203/reproduce
checkpoint=dac2da98be133aadf088433c244395676adf8709
out_dir=$(mktemp -d)
"$PY" -B "$tools_dir/refresh.py" "$work_dir" "$checkpoint" "$out_dir/COMPUTE.json"
"$PY" -B "$tools_dir/commit_attribution.py" "$work_dir" "$out_dir/COMMIT_ATTRIBUTION.json"
cmp "$out_dir/COMPUTE.json" "$tools_dir/../COMPUTE.json"
cmp "$out_dir/COMMIT_ATTRIBUTION.json" "$tools_dir/../COMMIT_ATTRIBUTION.json"
```

For a new scientific replication, follow the Target 4 runbook, setting its `stage` variable to `$work_dir/pinned`. Finish its metrics package, then pass `--report "$work_dir/report"` to both readers. Fresh runs have new guard IDs, native timestamps, receipts and timings. The original, separately acquired trained and synthetic serving headline remains pinned in `refresh.py`. [Target 4 staging, control and measurement commands](../../zk60_astra_d101_target4_candidate_20261203/reproduce/RUNBOOK.md)

## Boundaries and checks

- The production refresh uses the two first-parent arms from each of four crossovers. Trained W16R2/J each contribute 12 verified receipts, synthetic J31 serial contributes 16, and the two-lane J31 stream contributes 16. Serial native medians pool the six timed repetitions, with the warmups excluded. Release baselines pool two timed trained requests or six timed synthetic requests. The stream uses the existing two lanes, six workers per lane and eight shared fork slots.
- Every serial request reconciles wall, process CPU and traced device union to the sum of its allocated native phases. Each resource gets an independent rank. The opening observer encloses wire as well as the tower call. Exclusive times sum to the direct opening total on every block, and the reader matches each enclosing total to the original Target 4 report. Trained serial proving uses eight lane threads and checking uses four. Synthetic J31 uses the same Rayon configuration for both sides.
- The stream reader unions all command execution intervals and all intervals from host submission to GPU completion, clipped to the steady queue-to-last-proof window. It checks for missing device timestamps intersecting the window and cross-checks execution union against the original independent reader. The whole-device utilization samples include other GPU activity. The difference between submitted time and executing time is a queue observation. The interval without any outstanding command can include necessary host work.
- The A/H reader uses all four arms on trained J and serial J31. Each commitment contains exactly three synchronous wide-commit buffers. For each native A or H phase it partitions elapsed time into pre-first-submit, gaps between completions and subsequent submissions, submit-through-completion and the post-last-completion tail. Each buffer's submission stamp is sampled immediately before Metal commit. Its completion stamp follows the synchronous host wait. The reader checks each first A/H pair closes before that request's first traced fold and checks the four reduced whole-phase medians against the original phase report. The first warmup pair additionally precedes any earlier request in that fresh prover process.
- The `savings` arrays in the JSON follow the D101 convention of parent minus candidate. The regression table in the report uses the opposite sign so positive numbers read as additional time. Process CPU uses core-seconds. The timing overlays and release binaries have separate hashes in the original source manifest.
