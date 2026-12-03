# Target 3a Metal A/H commitment output prefill

**Keep the existing source commitment implementation.** Corrected integration `b945ca707ba2518f18ac80fb007231ca94fb881e` saved 164 and 133 ms on trained J. The reversed comparison missed the required 150 ms. Synthetic J31 saved 298 and 383 ms. At the same two-lane serving capacity, throughput fell 1.07% and 4.98%. The reverse-order slowdown exceeded the observed order spread. The native baseline was first parent `2d9fc0644771f0a3346992bebe7fb9bf561a91e7`. [Crossover comparisons](COMPARISON.json) · [Source, fixture and binary identities](SOURCE_EVIDENCE.json)

## Actual calls and returned outputs

The baseline logged each validated Metal commitment input before dispatch. At width 1,048,576, code log 21 and 275 pads per row, A had 36 base rows, zero extra rows and a zero-length extra prefix. H had 40 base rows, two extra rows and an extra prefix of 15. The physical row counts were 36 and 42. The corrected path retains initialized storage for the respective 4-row and 10-row final chunks. The independent capture used compute guard `3d426cfbfe5f` on a native source inventory identical to the integration's first parent. [Baseline caller fields and log identities](PARENT_GEOMETRY.json)

The diagnostic candidate filled output capacity with a sentinel pattern and checked all returned encoded words and Merkle digests. The number of completed scans matched the independently observed baseline calls on every profile. [Sentinel coverage](SENTINEL_COVERAGE.json)

| Profile | A scans | H scans | Encoded words checked | Merkle digests checked |
| --- | ---: | ---: | ---: | ---: |
| Trained W16R2 | 0 | 0 | 0 | 0 |
| Trained `/1` | 26 | 26 | 4,253,024,256 | 218,103,756 |
| Trained `/2` | 26 | 26 | 4,253,024,256 | 218,103,756 |
| Trained J | 26 | 26 | 4,253,024,256 | 218,103,756 |
| Synthetic J31 | 32 | 32 | 5,234,491,392 | 268,435,392 |

Each comparison matched 146 ordered frame lengths and digests and 15 damaged-frame digests and exact verifier errors. Every intact proof verified. The corrected ordinary build and compute guards were `2619adfddf13` and `1ec976dfe4c2`. The sentinel guards were `15b5ad79016d` and `46e697cfa1c1`. The ordinary parent reused `e825546dfb95` after checking its native sources, fixed-coin and refusal harnesses, binaries and all five native logs against the staged baseline. [Parent and corrected candidate](PARITY.json) · [Ordinary and sentinel candidate](SENTINEL_PARITY.json)

The earlier integration `78ea8101e` produced matching proofs but missed every compact call. Claude rejected that revision before timing. [Rejected revision and activation evidence](rejected_78ea8101e/README.md)

## Serial proving and verification

Each profile ran in baseline, candidate, candidate, baseline order. The table gives baseline minus candidate in milliseconds. A positive value means the candidate took less time. Spread is the larger of the two within-build differences across orders. The source-commit gate requires at least 150 ms in each comparison on both compact profiles, with both gains exceeding the corresponding spread.

| Profile | Source commit forward / reverse (ms) | Source spread (ms) | Whole prove forward / reverse, reference (ms) | Whole check forward / reverse, reference (ms) |
| --- | ---: | ---: | ---: | ---: |
| Trained J | +164.24 / +132.70 | 16.45 | +76.52 / +71.48 | −7.70 / −10.15 |
| Synthetic J31 | +297.87 / +383.09 | 99.39 | +96.21 / +271.63 | −295.81 / +41.18 |
| Legacy W16R2 | +3.58 / +4.90 | 4.53 | +7.09 / −53.80 | +13.47 / +18.89 |

The reference binaries ran without the added timing observers. Neither compact profile showed a whole-prove regression in either order. The J31 reference verifier took 296 ms longer in the forward comparison, outside its 221 ms spread, and 41 ms less in reverse. The verifier has the same native implementation on both revisions. The instrumented trained J verifier also took 22 ms longer in the forward comparison against a 15 ms spread. Legacy W16R2 recorded zero optimized calls. Its instrumented forward whole prove took 53 ms longer against a 48 ms spread, while both reference whole-prove comparisons lay within their 97 ms spread. [Trained J](J.json) · [Synthetic J31](J31.json) · [Legacy W16R2](W16R2.json)

## Host stores, copies and first-touch effects

Removing full-chunk encoded prefill and Merkle prefill avoided 32.50 GiB of logical zero stores per trained J request and 40.00 GiB per J31 request. The output downloads still copy every returned byte. Each cell below gives the two crossover-order medians in milliseconds per request. The clocks for each subphase and for the lease are reported independently.

| Profile and clock | Baseline forward / reverse (ms) | Candidate forward / reverse (ms) |
| --- | ---: | ---: |
| J encoded prefill | 168.50 / 168.21 | 32.44 / 32.32 |
| J Merkle prefill | 65.13 / 64.47 | 0 / 0 |
| J encoded download copy | 176.74 / 177.25 | 210.18 / 207.41 |
| J Merkle download copy | 211.85 / 209.32 | 215.08 / 215.52 |
| J session held | 1,843.81 / 1,836.80 | 1,857.48 / 1,870.39 |
| J31 encoded prefill | 373.11 / 374.03 | 69.57 / 69.60 |
| J31 Merkle prefill | 77.81 / 77.82 | 0 / 0 |
| J31 encoded download copy | 224.60 / 225.80 | 259.06 / 260.72 |
| J31 Merkle download copy | 266.79 / 260.29 | 273.40 / 273.01 |
| J31 session held | 2,294.52 / 2,297.08 | 2,339.57 / 2,326.10 |

Both compact profiles had about 43,008 fewer task faults before acquiring the session and about 43,000 more during the lease. The serial wait medians were at most 0.21 ms. Median page-ins and copy-on-write faults were zero in the serial pre-acquisition and hold phases. These task-wide snapshots show the timing of faults within the process. They do not identify a faulting address or instruction. The stream counters in the linked record sum overlapping intervals across lanes. [Paired host and VM counters](COMPARISON.json)

## Two-lane serving and measurement quality

Each stream ran two warmups and six measured synthetic requests with two lanes, six workers per lane, early turn release and eight shared fork permits. The queue-to-last-proof span covers 768 proved positions. Throughput from queue entry through the final proof fell from 19.74 to 19.53 positions/s forward and from 20.47 to 19.45 in reverse. The latter comparison took 1.967 s longer against 1.392 s of wall-time spread. The span through the final independent check took 0.433 s longer forward and 1.863 s longer in reverse against 1.320 s of spread. [Stream measurements and schedule trace](STREAM.json)

The summed wait for Metal source-commit sessions per steady request rose from 1.86/1.71 s to 3.48/3.54 s. Summed lease hold rose from 3.77/3.73 s to 4.21/4.19 s. These are sums of individual lease intervals across concurrent work. The largest measured footprint was 34.36 GiB RSS and 9.16 GiB GPU under the same 64/32 GiB limits.

Across 16 admitted guards, 1,714 monitoring samples met the host contention limit. All 112 newly generated receipts passed native verification, including 64 distinct synthetic inventories across serial and stream runs. The first two stream runs each had one command buffer with a missing device timestamp. Wall-time endpoints and native readback were complete across all four. All serial measurements had complete device intervals. Two additional trained J candidate windows were excluded and repeated in the original order. Guard `9297b7db1de6` recorded eight samples above 320% external CPU, peaking at 710.8%. Guard `7c2a98b64149` recorded one at 323.6%. Both completed verification. Accepted replacement `341d7432f7d6` met the original admission rule. Other agents' two short builds both ended before the first measurement started.

[Reproduction instructions](reproduce/RUNBOOK.md)
