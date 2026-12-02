# Reproduce the D100 Mac compute study

The native baseline is `07b1fefac36408d5a42721d4c09207073bdcb5cb`. The stager applies the committed two-file J resident selector, adds the public J31 test to the reference tree, then overlays the native phase clocks and Metal observations on the instrumented tree. Four separate test trees supply the fixed-coin comparisons. Each portable patch identifies its parent in `patches/manifest.json`. The stager checks the SHA-256 of each patch and the complete six-crate file inventory after applying it.

## Stage the sources

Use a macOS Metal host with the project Rust toolchain, its locked offline Cargo dependencies, `patch`, and the project's classifier Python environment (Python 3.11 or newer). The recorded host had 32 logical CPUs. Use the pinned checkout for the guard, protocol readers and model helpers. The regeneration package can live outside that checkout.

Set `D100_REPO` to the absolute checkout path, `D100_PACKAGE` to the directory containing this runbook, and `D100_OUTPUT` to a private output directory with space for the native builds, regular receipts and traces. From the same shell:

```sh
set -eu
umask 077
export D100_REPO D100_PACKAGE D100_OUTPUT
mkdir -p "$D100_OUTPUT"
pin=07b1fefac36408d5a42721d4c09207073bdcb5cb
native=ops/zkp-mvp/gpu-metal
test "$(git -C "$D100_REPO" rev-parse HEAD)" = "$pin"
git -C "$D100_REPO" archive -o "$D100_OUTPUT/native.tar" "$pin" -- \
  "$native/hashline" "$native/multiproof" "$native/wide" "$native/zkp-core" \
  "$native/private-block-kernel" "$native/private-block-kernel-shaped"
r="$D100_OUTPUT/work"
python3 -B "$D100_PACKAGE/stage.py" stage --archive "$D100_OUTPUT/native.tar" \
  --repo "$D100_REPO" --out "$r"
export ZK60_GUARD_HISTORY="$r/guard-history.jsonl"
```

The archive retains Git's commit comment. `stage.py` accepts a new output path. It installs the runnable scripts beside the source trees and writes `source-manifest.json`.

## Supply the trained classifier inputs

Set `D100_PROVE_EXPORT` to the full Shieldstral 3B A29 `export_u1` with its token tables and `D100_VERIFY_EXPORT` to the independently provisioned public verifier export. Both profiles must hash to `9464388091d8095f8491f2990fde54e3b1f2b06f2a5c6ad1e72eff09cd4ce20a`. The export construction is in `results/zk60_a29_uniform_calibration_20261110/build_uniform.py` (`--out DIR`) and its README. Provision the project's native models via `PM_FAST_MODELS` or its repository default. Generating activations also needs the authenticated native/evaluation model assets and tokenizer used by the project's resident writer.

The public input is the 52-token garden text reconstructed from `results/zk60_a24_app_20261107/posts/long.json`. The following guarded leaf calls the repository's `boundary_run.fixture(work, export)`. To use an already prepared fixture, set `D100_CLASSIFIER_FIXTURE` to its directory before the same command. The reader retokenizes the text and checks the inventory of all 52 activation planes. The default destination is `$r/fixture`. The J31 workload itself generates its D90 public synthetic block stack in Rust.

```sh
export D100_PROVE_EXPORT D100_VERIFY_EXPORT
guard="$D100_REPO/scripts/zk60_resource_guard.py"
VECLIB_MAXIMUM_THREADS=2 OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 \
  python3 -B "$guard" run --class cpu --label d100-fixture --need-gib 32 --cap-gib 48 \
    --wait-secs 900 --max-secs 3600 --result-json "$r/fixture.guard.json" \
    --log "$r/fixture.log" -- python3 -B "$r/inputs.py"
```

`fixture-pin.json` must report IDs digest `cf37c7a269936c015c568effa5d3058a9951be34822438ef05adb80fd5144136` and activation inventory `8558a181a336bee9eafae00ca5b62096f478abaa52951ba03f0f5ec523d9b83c`.

## Build and measure

The 3B release examples predate the J31 fork orchestration clocks. For both CPU and Metal, `build.py ARM examples` prepares a temporary copy of the arm's six crates, removes the J31 test registration and module, and builds from that copy. For the instrumented example it also restores `private_block/run_fork.rs` from the reference tree. The test and parity commands build directly from their respective archived trees.

Each example binary's entry in `study/example-binaries.json` records its 366-file source inventory alongside the binary digest. The expected source SHA-256 values are `c0553af73ee12f478b7a4ec4736b18f6ec6c4ca36785fac778b15da111c6d5c2` for reference and `c126cc65ac2b0e80c1456b2bb0a796c43d7afab2539c25a2681aeaa3dcbcfe20` for instrumented.

Reserve and announce the timing windows under the shared host schedule. The following wrappers each acquire their own guard. Run sequentially. Each timing window requires at least 90% host CPU idle, at most 10% GPU busy and no reported CPU throttle at admission. A foreign heavy process, a HOLD, or outside CPU above 320 one-core percent invalidates the set. Each accepted run records its guard, admission, process samples, device activity and an accepted-window pointer in `study/`.

```sh
for arm in reference instrumented; do
  python3 -B "$r/build.py" "$arm" examples
  python3 -B "$r/build.py" "$arm" tests
done
python3 -B "$r/control.py" build "$r/controls"
python3 -B "$r/control.py" compute "$r/controls"
for arm in W16R2 J J31 stream; do
  python3 -B "$r/run_window.py" "$arm"
done
python3 -B "$r/assemble.py" "$r" "$r/D100_COMPUTE.json"
python3 -B "$r/tables.py" "$r/D100_COMPUTE.json" > "$r/D100_RANKINGS.md"
```

| Window | Work and acceptance |
| --- | --- |
| W16R2 and J | One resident lane on the same trained 3B fixture. Each build runs Metal proving and a separate CPU-only guest. The instrumented series excludes its first request and retains three. The driver checks 28 ordered frame files, the statement identity and native service verdict. |
| J31 | The ignored `private_block::run::fork::tests::d100_j31::d100_j31_study` runs reference and instrumented series at one active request and one fork worker. Each sees one warmup and three measured fresh proofs. Its verifier rereads all 34 frames in the Metal-enabled process. |
| stream | Two persistent J31 lanes share a six-worker fork turn. Both warmups verify before six measured requests are queued. Every completion has an independent receipt ID and a successful disk readback. Report queue-to-last-proof, first-to-last completion and queue-through-last-check windows. A27 gives the traced GPU interval union. The external sampler gives whole-device and host busy fractions. |
| fixed-coin controls | Dedicated test packages compare all 28 ordered frame digests for each trained selector and all 34 for J31. The 3B test deliberately stops publication after capturing the frame markers and checks them against the committed oracle. The J31 test verifies before handing frames to the private reader. The normal study builds use fresh coins. |

`D100_COMPUTE.json` joins the accepted windows, binary and source identities, guard IDs, per-side native phase medians and individual repetitions, steady host/device measurements and parity evidence. Raw receipts, decommitments, activation files, traces and host logs stay in the private work directory. The J31 result measures a public 8B-shaped block workload. The trained token-to-token D86 numerator belongs to a separate workload.

## Capture or rebuild the comparison overlays

A collaborator who has frozen all six source snapshots can regenerate every patch from those snapshots. Point `snapshots` at the parent of `reference`, `instrumented`, `parity3-reference`, `parity3-instrumented`, `parity8-reference` and `parity8-instrumented`. A normal reproduction already has all six under `$r`.

```sh
snapshots="$r"
captured="$D100_OUTPUT/recaptured-patches"
python3 -B "$D100_PACKAGE/stage.py" capture --archive "$D100_OUTPUT/native.tar" \
  --repo "$D100_REPO" --snapshots "$snapshots" --out "$captured"
diff -r "$D100_PACKAGE/patches" "$captured"
rebuilt="$D100_OUTPUT/rebuilt"
python3 -B "$D100_PACKAGE/stage.py" stage --archive "$D100_OUTPUT/native.tar" \
  --repo "$D100_REPO" --patches "$captured" --out "$rebuilt"
export D100_CLASSIFIER_FIXTURE="${D100_CLASSIFIER_FIXTURE:-$r/fixture}"
python3 -B "$rebuilt/control.py" build "$rebuilt/controls"
python3 -B "$rebuilt/control.py" compute "$rebuilt/controls"
```

Capture compares each fixed-coin snapshot directly with its corresponding final reference or diagnostic tree. This retains the actual J31 fork observers in the 8B instrumented control and the earlier fork source in the 3B instrumented control, whose classifier calls a separate driver. The control builder places each test in its own Cargo target directory. Compare the two runs' `controls/parity.json` for the ordered frame evidence.
