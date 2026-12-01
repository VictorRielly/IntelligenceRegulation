"""Render the measured 3B stream and inference comparisons for the test report."""
from pathlib import Path
import statistics


def report_q8_disagreements(root):
    from collect_batch2_gate import record
    from d86_inference import digest, read, require

    result = read(root/"D86_Q8_RESULT.json")
    reference = root/"D86_BF16_RESULT.json"
    require(not result["all_54_verdicts_match"] and digest(reference) == result["reference_bf16_sha256"],
            "Q8 disagreements against the qualified BF16 reference")
    indices = result["verdict_mismatch_indices"]
    windows = result["measurements"]["windows"]
    lane = Path(__file__).resolve().parent
    text = (f"# Shieldstral 3B Q8 inference comparison\n\n"
            f"The Q8 run differed from the original-model reference on {len(indices)} of 54 requests "
            f"across {len({i % 8 for i in indices})} of the eight unique posts. "
            f"The differing request indices were {', '.join(map(str, indices))}.\n\n"
            f"Raw Q8 inference processed {windows['steady']['padded_positions_per_second']:,.2f} padded positions/s "
            f"over the 48 timed arrivals and {windows['amortized']['padded_positions_per_second']:,.2f} from cold. "
            f"The qualified overhead comparison uses the original BF16 model. "
            f"[Q8 decisions and clocks](D86_Q8_RESULT.json) · [BF16 stream comparison](D65_D86_STREAM_REPORT.md)\n")
    for directory in (root, lane):
        record(directory/"D86_Q8_COMPARISON.md", text.encode())


def generate(root,stream,precision):
    from collect_batch2_gate import record
    from d86_inference import digest,read,require

    lane=Path(__file__).resolve().parent
    q8=precision=="q8"
    baseline_name="D86_Q8_RESULT.json" if q8 else "D86_BF16_RESULT.json"
    factor_name="D86_3B_OVERHEAD_Q8.json" if q8 else "D86_3B_OVERHEAD.json"
    inference=read(root/baseline_name)
    proof=read(stream/"D65_MATCHED_STREAM.json")
    factors=read(root/factor_name)
    require(factors["stream_sha256"]==digest(stream/"D65_MATCHED_STREAM.json") and
            factors["baseline_sha256"]==digest(root/baseline_name) and
            inference["all_54_verdicts_match"],"qualified proof and inference records belong together")
    for filename in (baseline_name,factor_name):
        record(lane/filename,(root/filename).read_bytes())
    record(lane/"D65_MATCHED_STREAM.json",(stream/"D65_MATCHED_STREAM.json").read_bytes())
    name="Q8_0" if q8 else "BF16"
    engine="llama.cpp 8680" if q8 else "mlx-lm "+inference["engine_details"]["mlx_lm_version"]
    raw=inference["measurements"]["windows"]
    a=proof["arms"]
    numbers=factors["proof_profiles"]
    title=f"# Shieldstral 3B stream results with the {name} inference baseline"
    compact=numbers["small"]["windows"]["steady"]["raw_over_proved"]
    installed=numbers["installed"]["windows"]["steady"]["raw_over_proved"]
    if compact>=10:
        compact_readout="reaches the project's 10× too-slow threshold"
    elif compact>=5:
        compact_readout="reaches the project's 5× concern threshold"
    elif compact>1:
        compact_readout="falls between parity and the 5× concern threshold"
    else:
        compact_readout="meets the project's parity target"
    summary=(f"**Raw {name} inference ran {compact:.2f}× as fast as compact /2 and {installed:.2f}× as fast as "
             f"installed W16R2** over the 48 steady-state requests. At 3B, the compact profile {compact_readout}.")
    intro=(f"Measured on the Apple M3 Ultra through {inference['guard']['ts_end']}. "
           f"The proof engine ran commit `{proof['source']['commit']}` with the two-file resident profile selector. "
           f"The raw comparison used {engine} and the original Shieldstral weights at {name}. "
           "The proof profiles use the registered integer export. The comparison covers eight public posts "
           "under the sexual-content policy at 128 padded positions per arrival.")
    if "qualified_merge" in proof["source"]:
        intro+=f" Both executables use the complete native tree of merge `{proof['source']['qualified_merge']}`."
    parts=[title,summary,intro,
        "## Matched throughput",
        "The six warm arrivals and 48 timed arrivals cover 6,912 padded positions and 927 content tokens. "
        "Each proof profile generated 54 fresh witnesses and receipts. A separate CPU-only verifier checked every receipt "
        "and input opening. The steady window covers 6,144 padded positions and 822 content tokens. "
        "The cold-service clock starts before tokenization and initialization. It ends at the last completed proof "
        "or raw inference output. The through-verification column includes the subsequent verification of every receipt.",
        "| Engine or proof profile | Amortized positions/s | Steady positions/s | Amortized content tokens/s | Positions/s through all checks |",
        "| --- | ---: | ---: | ---: | ---: |",
        f"| Raw {name} inference | {raw['amortized']['padded_positions_per_second']:.2f} | {raw['steady']['padded_positions_per_second']:.2f} | {raw['amortized']['content_positions_per_second']:.2f} | — |"]
    for arm,label in (("installed","Installed W16R2"),("small","Compact /2")):
        w=a[arm]["windows"]
        parts.append(f"| {label} | {w['amortized']['proved_positions_per_second']:.2f} | {w['steady']['proved_positions_per_second']:.2f} | {w['amortized']['content_positions_per_second']:.2f} | {w['through_all_checks']['proved_positions_per_second']:.2f} |")
    parts.extend(["## Inference overhead",
        "The factor is raw inference throughput divided by proved throughput on the same workload and clock. "
        "The project targets 1×, treats 5× as a concern and 10× as too slow. Its 110 proved positions/s absolute target "
        "is for a private 8B model on one GPU. These measurements concern the 3B development classifier.",
        "| Proof profile | Amortized factor | Steady factor | Factor through all checks |",
        "| --- | ---: | ---: | ---: |"])
    for arm,label in (("installed","Installed W16R2"),("small","Compact /2")):
        f=numbers[arm]
        parts.append(f"| {label} | {f['windows']['amortized']['raw_over_proved']:.2f}× | {f['windows']['steady']['raw_over_proved']:.2f}× | {f['raw_over_through_all_separate_checks']:.2f}× |")
    parts.extend(["## Request latency and proof size",
        "All 48 timed arrivals entered as one wave. Arrival-to-proof latency includes waiting for witness writers and prover lanes. "
        "Native service time starts when a prover lane takes the request. Verification began after the complete proof stream.",
        "| Proof profile | Arrival to proof p50 / p95 | Proving service p50 / p95 | Arrival to verified p50 / p95 | Median proof bytes |",
        "| --- | ---: | ---: | ---: | ---: |"])
    for arm,label in (("installed","Installed W16R2"),("small","Compact /2")):
        d=a[arm]["steady_latency"]
        def pair(key):
            return f"{d[key]['p50_s']:.2f} / {d[key]['p95_s']:.2f} s"
        median=statistics.median(row["proof_bytes"] for row in a[arm]["requests"][6:])
        parts.append(f"| {label} | {pair('arrival_to_proved')} | {pair('native_prover_service')} | {pair('arrival_to_verified')} | {median:,.0f} |")
    parts.extend(["## Machine use",
        "CPU busy is the time-weighted busy fraction across the host's cores. GPU busy uses the device utilization counter. "
        "The table shows the amortized window's busy fractions, plus the resource guard's peak process-tree RSS and device memory "
        "for the complete arm. Both proof profiles used six prover lanes with eight threads each, two witness writers, and three CPU "
        "verification lanes with four threads each. Raw inference used batches of six and held the exclusive compute slot.",
        "| Engine or proof profile | Host CPU busy | GPU busy | Peak RSS (GiB) | Peak GPU memory (MiB) |",
        "| --- | ---: | ---: | ---: | ---: |"])
    for label,window,guard in [(f"Raw {name}",raw["amortized"],inference["guard"]),
                ("Installed W16R2",a["installed"]["windows"]["amortized"],a["installed"]["guard"]),
                ("Compact /2",a["small"]["windows"]["amortized"],a["small"]["guard"])]:
        peak=guard["peak_vram_mib"]
        gpu_text=f"{peak:,}" if peak is not None else "Unrecorded"
        parts.append(f"| {label} | {100*window['host_cpu_busy_fraction']:.1f}% | {100*window['device_gpu_busy_fraction']:.1f}% | {guard['peak_rss_gib']:.2f} | {gpu_text} |")
    qualification="D84_BATCH2_INTEGRATION_REPORT.md" if proof["source"]["commit"]=="806a0d64124d854cf018e0e58009fd701baf4ec3" else "REVISION2_QUALIFICATION_REPORT.md"
    parts.extend(["## Verification and measurement scope",
        f"Both proof profiles agreed on all 54 checked verdicts. All 54 {name} outputs agreed with a separately run "
        "reference on the original model's eight unique inputs. Every raw batch processed all 128 positions, with the language head "
        "read at the end of each real prompt. The OS file cache kept its ordinary state. The worker checked model digests after "
        "timing. Each row represents one matched stream on this machine.",
        f"[Proof stream records](D65_MATCHED_STREAM.json) · [Raw {name} measurements]({baseline_name}) · "
        f"[Factor calculations]({factor_name}) · [Qualification of the measured sources]({qualification}) · "
        "[Tagged regression history](TEST_REPORT_REVISION2.md) · "
        "[Classifier quality](../app_multichunk_quality_20261128/README.md)"])
    for attempt in proof.get("excluded_attempts",[]):
        parts.insert(-1,f"An earlier warm wave refused all {attempt['refused_warmups']} requests before proving. "
                     f"{attempt['reason']} Both measured arms restarted from cold service startup after the directory layout was corrected. "
                     f"The excluded attempt produced {attempt['completed_proofs']} proofs. Its resource-guard ID was `{attempt['guard_id']}`.")
    if not q8:
        for attempt in inference.get("excluded_attempts",[]):
            parts.insert(-1,f"The first BF16 attempt produced {attempt['completed_outputs']} outputs and failed clock validation. "
                         f"{attempt['reason']} The accepted measurement used the shared POSIX monotonic clock in both processes. "
                         f"The excluded guard was `{attempt['guard_id']}`.")
    else:
        for attempt in inference.get("excluded_attempts",[]):
            parts.insert(-1,f"An earlier Q8 attempt failed device-log validation. {attempt['reason']} "
                         f"The accepted run parsed the GPU offload count from the native log bytes. "
                         f"The excluded guard was `{attempt['guard_id']}`.")
    # Keep consecutive Markdown table rows together, with blank lines around sections.
    out=[]
    for item in parts:
        if out and not (out[-1].startswith("|") and item.startswith("|")):
            out.append("")
        out.append(item)
    filename="D86_Q8_COMPARISON.md" if q8 else "D65_D86_STREAM_REPORT.md"
    data=("\n".join(out)+"\n").encode()
    record(root/filename,data)
    record(lane/filename,data)
