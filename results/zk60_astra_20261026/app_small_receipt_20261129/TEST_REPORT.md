# Shieldstral proof size and guest verification tests

**November 29, 2026 · Results through 19:07 UTC · Installed Shieldstral 3B classifier · 26 layers · T128 · Apple M3 Ultra**

**A separately built CPU verifier accepted the full trained Shieldstral 3B classifier proof at 45,808,552 bytes.** That is 4,191,448 bytes below the 50,000,000-byte target and 623,752,920 bytes (93.16%) smaller than the 669,561,472-byte W16R2 baseline. The count covers the input endpoint, all 26 trained blocks, the output endpoint and all 27 boundaries. MB means 1,000,000 bytes. [Trained receipt, per-stage sizes and test outcomes](TRAINED_RESULT.json) · [Independent verification audit](../../zk60_sol_20261105_w16r3/b6b/classifier/GUEST_VERIFICATION_AUDIT.json) · [Baseline audit](../app_multichunk_guest_20261128/AUDIT.json)

The test used the previously pinned public garden fixture, the installed T128 model and checkpoint, and the sexual-policy classifier. The prover recorded 611.750 seconds for proof generation and 646.833 seconds of guarded process time on the M3 Ultra. The opt-in W16B6B profile keeps the same classifier computation and has its own transcript and verifier identity. The evidence pertains to one public development receipt. [Native profile and classifier integration](../../zk60_sol_20261105_w16r3/b6b/classifier/overlay.py) · [Compact native wire](classifier_transport.patch)

## Results at a glance

| Same 52-token request on the M3 Ultra | W16R2 installed | W16B1 | W16B6B/1 compact |
| --- | ---: | ---: | ---: |
| Verified proof bytes | 669,561,472 | 659,442,304 | **45,808,552** |
| Proof generation, seconds | 11.308 | 12.423 | **611.750** |
| Native prover command including setup, seconds | 46.762 | 46.641 | **646.706** |
| CPU guest verification excluding setup, seconds | 6.553 | 6.080 | **43.452** |
| Peak prover RSS, GiB | 4.01 | 4.02 | 7.32 |
| Verified stages / reported floor | 28 / 97 bits | 28 / 97 bits | 28 / 97 bits |

W16R2 and W16B1 are fresh timed proofs. W16B6B/1 is the frozen proof from the original qualification. All three used the same public text, model and policy, release Metal build settings and eight configured Rayon threads. Generating the compact proof took **49.24×** the fresh W16B1 proof time. The earlier W16B1 measurement gives **53.38×** for proving and **14.00×** for the whole native command. Each ratio compares the same timer across two single runs. Both fresh baselines made 52 fused Metal A/H commitments and 52 Metal A/H opening folds. A trained 26-block phase breakdown for W16B6B/1 is pending. [Phase breakdown, settings and guard IDs](PHASE_COMPARISON.md) · [Baseline measurements](BASELINE_PHASES.json) · [Original compact qualification](TRAINED_RESULT.json)

**Development acceptance.** The full packet fits under 50 MB, a separate CPU guest accepted it, and the owner verified all 52 input tokens. The corrected source passed 57/57 security regression checks. Five native and retained-wire tamper suites passed, and three altered full receipts were individually refused. Independent accounting reproduced a 97-bit whole-run floor against the registered 95-bit minimum. Production soundness and privacy approval remain open. [Gate run and tamper matrix](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md) · [Whole-run accounting](../../zk60_claude_size_20261129/W16B6B_RUN_ACCOUNTING_20261129.md) · [Archive audit](../../zk60_sol_20261105_w16r3/b6b/classifier/METRIC_RECHECK.json)

## Measured size and verification coverage

| Configuration | Proof bytes | What passed |
| --- | ---: | --- |
| W16R2 baseline, each of four classifier receipts | 669,561,472 | All 28 stages in each receipt accepted by fresh guest processes |
| W16B1 with shorter boundary rows, one classifier receipt | 659,442,304 | Native guest accepted. Input owner independently reverified all 28 stages and bound the 52 original tokens to the public input root |
| Same W16B1 receipt, compact Merkle encoding | **649,387,952** | 112 authenticated trees reconstructed. All 28 frame digests matched the native receipt and a fresh verifier accepted the reconstructed folder |
| B6b, one complete A/H opening at installed block dimensions | **847,708** | The native component verifier accepted the decoded fold chain through the final masked check on generated inputs |
| Earlier estimate, one generated block × 26 | 45,809,912 estimated | The estimate exceeded the subsequent trained proof by 1,360 bytes |
| W16B6B, full trained classifier | **45,808,552 measured** | Fresh CPU guest accepted all 28 native frames directly. The owner reverified all stages and bound the original 52 tokens |

The compact W16B1 packet added **5,247 bytes** for its canonical statement, giving **649,393,199 bytes** across its 29 files. The 649.39 MB and 659.44 MB entries describe the same proof before and after transport decoding. Both W16B1 configurations and the baseline reported 97 bits. [W16B1 evidence, segment hashes and guard records](BOUNDARY_RESULT.json) · [B6b evidence](TOWER_RESULT.json)

## Full trained W16B6B receipt

The sender committed the input, all intermediate boundaries and the output in one linked transcript. The guest received one input frame (1,122,168 bytes), 26 block frames (1,609,872–1,622,688 bytes each) and one output frame (2,626,544 bytes). The 28 file sizes and SHA-256 digests match Sol’s independently computed sender inventory. Both source trees used the same native cryptographic implementation. The guest build used a separate source tree without Metal and a separately provisioned public model export on the same Mac. [Sender census](../../zk60_sol_20261105_w16r3/b6b/classifier/PROVED_FRAME_CENSUS.json) · [Public inventory and transcript checks](trained_receipt.py)

| What the recipient receives | Bytes |
| --- | ---: |
| Proof frames | 45,808,552 |
| Canonical public statement | 5,071 |
| TAR headers, alignment and end padding | 30,857 |
| **Complete, uncompressed 29-file TAR** | **45,844,480** |

The largest component was the set of 26 block A/H openings (22,041,792 bytes including length prefixes), followed by the 27 incoming boundary openings (15,493,308). Masking commitment openings accounted for 4,582,832 bytes. The two endpoints’ A/H openings, token-input opening, classifier slots and frame headers account for the remaining 3,690,620 bytes. The separately provisioned guest kit uses a 3,275,136-byte CPU executable. The previously inventoried export and models occupy 4,249,132,083 and 7,698,241,104 bytes respectively. With that executable the reusable files total 11,950,648,323 bytes (11.95 GB). [Reusable files census](../app_composed_native_20261122/PORTABLE_KIT.json)

The geometry gives a maximum of **46,754,112 proof bytes** for this profile’s canonical encoding, allowing for the least favorable overlap of its authentication paths. [Wire-size calculation](trained_receipt.py)

The guest accepted the previously pinned model identity and returned `not-flagged` on the same policy and text as W16R2. It checked all 28 frames and compared the received canonical statement byte for byte. Its native proof check took **43.452 s**, or **75.255 s including setup**, with **1.80 GiB peak process RSS**. The owner independently reverified every segment and opened the input commitment against all 52 original tokens, covering positions 0 through 51. The public archive contains the statement and proof frames. The owner opening stays with the owner. [Public receipt archive](../../../ops/zkp-mvp/candidate/w16b6b-20261129/classifier-receipt.tar) · [Retained macOS arm64 CPU verifier](../../../ops/zkp-mvp/candidate/w16b6b-20261129/zk60_classify)

Both verifiers enforced a minimum reported floor of **97 bits**. The native bound sums the prior W16B1 openings, lookup and sumcheck terms and adds one tower allowance per trained block. Evaluating the source formula gives about 2⁻¹⁰³·⁶⁵ per tower and 2⁻⁹⁸·⁹⁵ across 26 towers before the inherited terms. A separate exact-arithmetic calculation checked seven sampling relations per block and counted 1,232 small-field terms against the native allowance of 4,096. The parameter text carries the prior conservative counts of 112 openings and 79 block/boundary openings. Those counts are accounting allowances. The production soundness and privacy requirements remain open. [Native tower formula](../../zk60_sol_20261105_w16r3/b6b/classifier/block_compact.rs) · [Exact arithmetic cross-check](../../zk60_sol_20261105_w16r3/b6b/classifier/audit_tower_bound.py) · [Claude’s independent tower review](../../zk60_claude_size_20261129/SOL_TOWER_REVIEW_20261129.md) · [Project decision D83](../../../docs/zkmatrix-poc/ZK60_DECISIONS.md)

The guarded prover took **646.833 s** and peaked at **7.32 GiB process RSS**, with **2,471 MiB peak GPU memory** reported by the guard. The earlier W16B1 proof on the same fixture took **11.461 s** for proof generation and **46.260 s** of guarded process time. The W16B6B/W16B1 ratio was **53.38× for proof generation** (611.750 / 11.461) and **13.98× including startup** (646.833 / 46.260). The compact block openings run on CPU, while the prover can still use Metal for other classifier work. The native proof timer excludes model setup. The native command and guarded wall times include it. [Earlier timings](BOUNDARY_RESULT.json) · [Prover settings](boundary_run.py)

### Native rejection and compatibility tests

Each negative control changed a copy of the first trained block, retained the other 27 frames and canonical statement, and invoked the same CPU guest on the entire receipt. Each run returned a refusal and emitted zero accepted classifications. [Native tests](guest_controls.py) · [Recorded outcomes and guard identifiers](TRAINED_RESULT.json)

| Test | Result |
| --- | --- |
| Alter a sibling hash in the final masking-tree authentication path | Rejected during block 0 authentication |
| Alter the incoming boundary authentication path | Rejected because the reconstructed commitment differed |
| Set the compact A/H length prefix to 4,294,967,295 | Rejected at the compact opening size limit |
| Replay a frozen W16R2 receipt from the earlier authenticated manifest | The new CPU executable rehashed and accepted all 28 original frames, 669,561,472 bytes and the original 97-bit floor, in 37.99 s including setup |

A later cross-profile control presented the intact compact archive to the retained CPU guest with the W16R2 selector and the independently pinned W16R2 identity. The guest refused the canonical statement and emitted zero classifications. The test checked all 29 file hashes again after the refusal (guard `fdae6d55f7ae`). Separate positive replays on a corrected build accepted both profiles under their own selectors. [Recorded refusal](SUPPLEMENTARY_CHECKS.json) · [Positive compatibility audit](../../zk60_sol_20261105_w16r3/b6b/classifier/COMPATIBILITY_AUDIT.json)

All **3/3 wire regression tests** passed under guard `3a3a672be39e`. They checked every nonempty subset of an eight-leaf tree with repeated queries and reversed ordering (255 cases), refused bad roots, domains, paths and encodings, and exercised a compact endpoint against the preceding verifier-owned boundary root. [Wire regression cases](multiproof/src/tests.rs)

An additional guest replay checked publication of the statement. Supplying the 28 frames alone produced the expected missing-public-statement refusal (guard `649081f43417`). Supplying the same public claims in the prover’s canonical unverified form let the CPU guest re-derive the statement, verify the proof and publish a **byte-identical statement**. That proof check took **43.628 s** (guard `5b4480d56b2b`). [Recorded outcomes and wire unit tests](SUPPLEMENTARY_CHECKS.json)

The proof archive SHA-256 is `5d6cfd457e32e6da2f6f084ed9f6be3110c7d7c84db6476de895e0f4da987f44`. The CPU guest executable SHA-256 is `a0be8678860a416440334448b49e1f3d14aa80988f94d6d20e0604b0b84bed41`. [Machine-readable evidence](TRAINED_RESULT.json)

## Installed W16B1 classifier test

The pilot used the public garden post, the sexual-policy classifier, the pinned public export, and the original checkpoint. The guest derived its expected model identity from the separately provisioned kit before proof generation. W16B1 kept both masked claim sites at each of 27 sequential boundaries and all 280 queries. Each boundary opening fell from 1,030,592 to 655,808 bytes, saving **10,119,168 bytes** across the proof. The 26 native block frames each measured 25,196,040 bytes. The input was 1,415,192 bytes and the output was 2,930,072 bytes. The classifier returned “not flagged,” matching the baseline on the same text and policy. The development build used a separately identified profile in an isolated checkout. The W16B1 experiment exercised this profile in isolation. [Fixture and verifier assertions](boundary_run.py) · [Isolated profile patch](boundary_profile.patch)

| Guarded stage on the pilot Mac | Child wall time | Peak process RSS |
| --- | ---: | ---: |
| Prepare the fixture | 7.962 s | 27.33 GiB |
| Derive guest model identity | 28.614 s | 0.88 GiB |
| Generate the native proof | 46.260 s | 3.88 GiB |
| Verify native proof in a fresh process | 38.267 s | 2.50 GiB |
| Reverify and open the input as its owner | 38.040 s | 2.46 GiB |
| Encode compact frames | 3.298 s | 0.68 GiB |
| Expand compact frames | 3.034 s | 0.64 GiB |
| Verify expanded receipt in a fresh process | 37.792 s | 2.47 GiB |

The compact encoder stores one column per distinct query and the sibling hashes needed to reconstruct its authentication path. Encoding saved a further **10,054,352 bytes** on this receipt. Two Rust tests exercised all 255 nonempty subsets of an eight-leaf test tree, including repeats and out-of-order queries. Rejection cases included wrong roots and hash domains, invalid field words, conflicting copies of a column, a damaged sibling hash, truncation and trailing bytes. The packet test then compared every expanded frame with its original digest and ran the actual classifier verifier. Timings above come from one run per stage on one host. [Codec tests](multiproof/src/tests.rs) · [Frame transport](frame_transport.py) · [Run evidence](BOUNDARY_RESULT.json)

## Installed-dimension B6b component test

The component harness allocated 36 A rows and 40 H data rows of width 2²⁰ plus two H mask lanes. It used 111 A evaluation sites, 44 H evaluation sites and 275 first-stage samples. The test generated its source words and point claims, sampled fresh masking randomness, bound the roots and claims to a component transcript, and passed the decoded proof to the native verifier. The complete opening retained independent data and mask trees at the final check. [Harness](multiproof/examples/first_rung.rs) · [Native tower verifier](../../zk60_sol_20261105_w16r3/b6b/row_fold/native/tower.rs)

| Component run | Physical bytes | Outcome |
| --- | ---: | --- |
| First fold at small dimensions | 984 | Decoded opening reproduced the pending scalar, root and subsequent transcript draw |
| First fold at installed dimensions | 403,456 | Same checks passed for 275 queries. The full-path format with the same first-stage tag took 561,280 bytes |
| Complete opening at small dimensions | 4,548 | Native verification through the final masked relation passed |
| Complete opening at installed dimensions | **847,708** | Native verification through the final masked relation passed. The first fold in this independent draw occupied 402,560 bytes |

The uncompressed native payload for the complete installed-dimension opening prices at 1,006,408 bytes, before transport framing. The measured 847,708-byte frame includes transport headers, all later full paths and both final trees. Altering a final masking-tree path, truncating the frame and appending trailing data each caused rejection at parsing or native verification. Proving the tower after source commitments took **3.116 s**. Native verification of the decoded tower took **0.223 s**. The complete harness, including source construction, encoding, decoding and negative controls, took **11.381 s** and peaked at **3.97 GiB**. Repeated proofs can differ in size because the sampled paths overlap differently. [Guarded results](TOWER_RESULT.json) · [Tower wire format](multiproof/src/wide/tower.rs)

The native dependency initially lacked its tower source during a concurrent update. The next small run rejected the harness’s four-word switch row, which could not hold its fold mask. Setting that fixture to the native test’s eight-word row resolved the failure. Both small and installed runs then passed. Sol’s native suite recorded **24/24 passing** on the first tower revision, including rejection tests at each stage. A follow-up suite with a test of the connection to the parent transcript passed **25/25**. [Native test cases](../../zk60_sol_20261105_w16r3/b6b/row_fold/native/tests.rs) · [Guarded component results](TOWER_RESULT.json)

A second run obtained every wire dimension and hash domain directly from the native verifier. It accepted **846,556 bytes**, including a 401,408-byte first fold. Its prover and verifier phases took **4.529 s** and **0.300 s**. Both runs used the CPU with eight Rayon workers configured. The full trained run timed proof generation separately. The component trials did not isolate GPU overhead in the integrated run. [Second draw and guard record](TOWER_RESULT.json)

### Where CPU time went

A third installed-dimension draw used the same component with timers inside the native implementation. It produced **847,260 bytes**, passed all three rejection checks and took **3.095 s** to prove the tower and **0.205 s** to verify. Preparing the A and H commitments before the timed tower cost another **3.137 s** and **2.840 s**, respectively. The H mask lanes used 115.9 ms of its encoding time. The source commitments and tower ran on CPU, with eight Rayon workers configured. [Timing measurements](TOWER_RESULT.json) · [Timing instrumentation](cpu_timing.patch)

| Tower prover phase, excluding source commitments | Elapsed time |
| --- | ---: |
| First fold, W2 commitment and first queries | 2,747.5 ms |
| Batch the W2 claims | 138.7 ms |
| Fold W2, commit W3 and open the sampled columns | 112.3 ms |
| Batch the W3 claims | 68.3 ms |
| Fold W3, commit W4 and open the sampled columns | 13.7 ms |
| Batch the W4 claims | 2.4 ms |
| Final masked check and openings | 11.6 ms |

Within the first phase, the fold arithmetic took **577.3 ms** and the W2 commitment took **2,168.7 ms**. Encoding and number-theoretic transforms accounted for **1,944.8 ms** of that commitment, including **57.0 ms** on its mask lanes. Hashing, salting and building its Merkle tree took **197.4 ms**. Reading the sampled columns took **1.02 ms** across all four stages. The current CPU bottleneck in this fixture is constructing W2. Comparing its cost with the deployed GPU path requires an integrated run on the same workload. [Phase and commitment breakdown](TOWER_RESULT.json)

### How the 45.81 MB estimate was calculated

| Term | Bytes |
| --- | ---: |
| Measured compact W16B1 receipt | 649,387,952 |
| Remove its 26 encoded block A/H opening pairs, including their length prefixes | −625,618,448 |
| Retained input, output, slots, masks, boundaries and framing | **23,769,504** |
| Add 26 copies of the observed 847,708-byte opening | +22,040,408 |
| **Projected proof size** | **45,809,912** |
| Room below the strict limit, up to 49,999,999 bytes | **4,190,087** |

This calculation assumes the retained sections keep their measured sizes, each block costs the same as the single sample, and the final integration adds no extra bytes. Sol’s separate structural model budgets **46,753,904 bytes** with the two final trees kept separate, before unpriced integration changes. The integrated classifier subsequently produced 45,808,552 bytes. Counting the native framing raises the structural ceiling to **46,754,112 bytes**. Both precede any statement or archive overhead. [Calculation inputs](TOWER_RESULT.json) · [Structural size model](../../zk60_sol_20261105_w16r3/b6b/size_plan.py) · [First-fold soundness review](../../zk60_claude_size_20261129/FIRST_FOLD_SOUNDNESS_CHECK.md)

## Baseline end-to-end guest verification

A signed-in author submitted one public, 52-token garden post. The app generated separate receipts for the sexual and violence policies and two overlapping receipts for the hate policy. The publisher checked all four input bindings. Four fresh native verifier processes on the same Mac accepted the downloaded receipts. Each reported a 97-bit whole-run floor against the registered 95-bit minimum. All three signed policy verdicts were “no.” [Pilot report](../app_multichunk_guest_20261128/TEST_REPORT.md) · [Signed manifest](../app_multichunk_guest_20261128/native/manifest.json)

| Policy and chunk | Token range, end excluded | Native result | Verifier wall time | Peak process RSS |
| --- | --- | --- | ---: | ---: |
| Sexual | [0, 52) | Accepted | 43.767 s | 2.46 GiB |
| Violence | [0, 52) | Accepted | 43.548 s | 2.41 GiB |
| Hate 1 | [0, 49) | Accepted | 42.075 s | 2.43 GiB |
| Hate 2 | [3, 52) | Accepted | 42.578 s | 2.39 GiB |

The first publisher attempt waited one hour for memory admission and exited before starting the prover. The admitted retry took **88.345 s** from cold submission to publication. The four serial native verifier processes took **171.968 s** in total. The guest took **315.536 s** from completed download to final replay result, including guard waits, deliberate pauses and archive checks. The test did not measure transfer time separately. [First admission](../app_multichunk_pilot_20261126/ADMISSION.json) · [Retry measurements](../app_multichunk_guest_20261128/AUDIT.json)

The released reader passed **20/20** manifest, signature, coverage, ledger and publication checks using the publisher key obtained before submission. The archive contained **2,678,245,888 proof bytes** and **187,392 bytes** of metadata and TAR framing, for **2,678,433,280 bytes** in 128 files. A fresh audit reproduced the recorded TAR length, SHA-256 and audit JSON. Native replay also used a separately supplied public model export, checkpoint and verifier executable, totaling **11,950,596,915 reusable bytes**. The run establishes loopback guest replay on one host. Second-machine installation, sustained throughput and a positive verdict on a later chunk remain outside the pilot. [Guest audit and reproduction](../app_multichunk_guest_20261128/TEST_REPORT.md) · [Reusable kit](../app_composed_native_20261122/PORTABLE_KIT.json)

## Where the installed proof bytes go

The new census followed the four inventories named by the authenticated manifest, rehashed every referenced segment, and checked each stage’s type, ordinal, receipt binding and link to the preceding transcript tag. All **112 distinct segments** matched. The same layout accounted for every byte in every receipt. A and H are the two main commitments to block data. M is the masking commitment. Each internal boundary links the output of one stage to the input of the next. [Census results](CENSUS.json) · [Block wire encoder](../../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/wire.rs) · [Classifier stage geometry](../../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/token_io/classify.rs)

| Wire section | Input stage × 1 | Per block × 26 | Output stage × 1 |
| --- | ---: | ---: | ---: |
| Frame, roots and transcript tags | 248 | 248 | 216 |
| Slot proofs | 3,872 | 27,344 | 6,912 |
| M opening | 165,888 | 243,712 | 182,272 |
| A opening | 487,424 | 15,619,648 | 1,464,320 |
| H opening | 628,736 | 8,649,280 | 620,544 |
| Incoming token or boundary opening | 129,024 | 1,030,592 | 1,030,592 |
| **Stage total in bytes** | **1,415,192** | **25,570,824** | **3,304,856** |

The 26 block A/H openings account for **630,992,128 bytes (94.24%)**. Within each block, the encoded clear vectors occupy **12,531,328 bytes** and the sampled column records occupy **11,737,600 bytes**. The earlier B6a preview used 11,721,920 bytes for those records. Its count is 15,680 bytes per block below the installed count. The run also carries **27 boundary openings totaling 27,825,984 bytes**. The output stage closes the 27th boundary. [Measured census](CENSUS.json) · [Earlier wire preview](../../zk60_sol_20261105_w16r3/b6a/B6A_WIRE_PREVIEW_20261124.md)

## Lossless compression on the four real receipts

A reference encoder retained each repeated Merkle sibling digest once per tree. Its decoder recovered the original column order, including repeated queries, from the compact stream. All **112/112 expanded frames matched the original bytes**. The comparison used already accepted native frames. The compact encoding ran in memory and has no installed guest transport registration. [Encoder and decoder](census.py) · [Measured sizes](CENSUS.json)

| Receipt | Original bytes | Encoded bytes | Bytes saved |
| --- | ---: | ---: | ---: |
| Sexual | 669,561,472 | 662,732,704 | 6,828,768 |
| Violence | 669,561,472 | 662,727,840 | 6,833,632 |
| Hate 1 | 669,561,472 | 662,732,352 | 6,829,120 |
| Hate 2 | 669,561,472 | 662,743,520 | 6,817,952 |

Shared paths saved about **1.02%** per installed receipt. This measures the savings from omitting repeated sibling digests at the existing query positions. A new proof layout changes those positions and the sizes of the other sections. [Per-component savings](CENSUS.json)

## Earlier candidate comparisons

| Test | Result | What the test established |
| --- | --- | --- |
| B6a coefficient checks | 1,000 draws passed | Dense and rational coefficient calculations agreed at the installed block width and query count. [Core qualification](../../zk60_sol_20261105_w16r3/b6a/B6A_CORE_QUALIFICATION_20261124.md) |
| B6a switched-opening suite | 97 unit and 4 integration tests passed, 3 ignored | Six candidate-specific tests exercised source authentication, transcript order, padding and compatibility. [Test record](../../zk60_sol_20261105_w16r3/b6a/B6A_SWITCHED_PCS_20261124.md) |
| B6a CPU and Metal block | Both accepted the same **2,023,432-byte** frame | A T32 development block produced matching frame digests, endpoint claims and transcript state. The verifier rejected altered folds, a shortened path, truncation and a wrong binding. [Guarded block comparison](../../zk60_sol_20261105_w16r3/b6a/B6A_T32_CORE_20261124.md) |
| B6a T128 timing | All three rates missed the host gate | Across seven measured trials per rate, Sol measured +0.68 to +2.71 ms on GPU and +103.37 to +139.14 ms on the host. Claude’s optimized repeat reached **+35.78 ms** at best, above the **+15 ms** host cutoff. Inputs were synthetic T128 columns. [Timing results and independent repeats](../../zk60_sol_20261105_w16r3/b6a/B6A_WP0_RESULTS_20261125.md) |
| B6b wide-row layout | **15/15 passed** in the independent guarded rerun | Nine adapter tests and six field tests passed. An exhaustive test compared 2,490 small-layout cases with dense arithmetic. The installed geometry counts fell from 5,110 A/H rows to 36 A and 40 H rows at width 2²⁰. [Adapter and tests](../../zk60_sol_20261105_w16r3/b6b/README.md) |
| Compact-mask privacy model | 3/3 toy challenge draws passed with the full masking construction | The plain tower with compact masks failed the hiding check in all three draws even though the verifier equations passed. The installed candidate still needs a hiding and soundness argument for the whole run. [Rank-test configuration and outcomes in section 5.4](../../../docs/zkmatrix-poc/W16R3_DESIGN_B6_20261105.md) |

The B6a size preview priced an installed classifier receipt at **351.5–356.0 MB**, depending on the tower rate. Claude’s **43.3 MB** and **40.1 MB** B6b projections concern a different 32-block, 8B layout with a combined boundary commitment. The initial installed 3B B6b adapter priced the **first A/H opening** at **556,600 bytes per block**, or **14,471,600 bytes** for 26 blocks. Those figures assume 275 shared sample positions and full authentication paths. [B6a preview](../../zk60_sol_20261105_w16r3/b6a/B6A_WIRE_PREVIEW_20261124.md) · [8B design assumptions](../../../docs/zkmatrix-poc/W16R3_DESIGN_B6_20261105.md) · [Installed-layout calculation](../../zk60_sol_20261105_w16r3/b6b/README.md)

## Formal checks and remaining verifier work

The first combined source overlay passed 31/35 module and hash-domain checks. Four expected inventories omitted new modules or transcript labels. Library test compilation also exposed stale fixtures and an overlay-relative source path. The combined follow-up stopped with Cargo exit 101. The native tamper sub-suite in that job had already passed. The corrected overlay subsequently passed all **57/57** scoped regression checks under guard `a07ec8109717`. The count comprises one compact block check, 15 hash-domain checks, ten profile/source checks, 20 module and hash-usage checks, ten further regression checks and the frozen W16R2 profile check. The **5/5** native tamper suites covered malformed openings and endpoint frames. [Gate patch](../../zk60_agy_audit_20261129/combined_w16b6b_security_gates.patch) · [Native tamper cases](../../zk60_agy_audit_20261129/native_audit/src/lib.rs) · [Batch outcomes](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)

The corrected binary also reproduced the frozen W16R2 seeded digest, accepted all 28 legacy frames, and accepted the original compact receipt in 42.470 s of native verification. Across the two original statements, 31 fields matched and seven proof, profile or binding fields changed. A separate archive audit confirmed every member digest and the retained verifier digest. For this report, fresh rechecks of the archive, the whole-run arithmetic and the two baseline phase records each matched their saved outputs byte for byte. [Compatibility audit](../../zk60_sol_20261105_w16r3/b6b/classifier/COMPATIBILITY_AUDIT.json) · [Archive recheck](../../zk60_sol_20261105_w16r3/b6b/classifier/METRIC_RECHECK.json) · [Phase records](BASELINE_PHASES.json)

The frozen compact statement charges 112 openings including 79 at the unique-decoding radius. These figures retain the error allowance for 52 superseded A/H openings. Including that allowance yields **97.3749 bits**. Charging the observed 60 openings, including 27 boundaries, and the 26 attached towers gives **97.3774 bits**. Both clear the 95-bit development minimum with the same whole-bit floor of 97. The independent finite-field rank audit passed **29/29** prescribed configurations across three draws each, including weakened constructions that exposed witness dimensions. A general proof of hiding for the complete verifier view is still open. [Whole-run error calculation](../../zk60_claude_size_20261129/W16B6B_RUN_ACCOUNTING_20261129.md) · [Rank-test results](../../zk60_agy_audit_20261129/b6b_tower_and_joint_rank_audit.out.txt)

For the existing W16R2 profile, a fresh Lean kernel replay passed. The separate export audit recorded **2,529/2,529** validity checks and caught **14/14** negative controls. Rust and Lean agreed on the layout of all 26 layers. Two test prompts produced **zero mismatches across 21,239,808 checked integer values**. The records are at commit `1f3700048` in `results/zk60_d63_item9_export_u1_20261129`. These checks support the baseline used in the census. [Formal verification handoff](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)

A guarded build of the rebased Lean library at `fb4dcc0ac` completed 4,093 jobs with zero warnings (guard `e4616b12ad45`). The compact profile still needs its own formal whole-run soundness and privacy results. [Lean build record](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)

For B6a, Claude independently compiled five Lean declarations and reproduced the local soundness arithmetic. At the implemented 1/8 tower rate, the interactive bound from the tower terms alone was about **2⁻¹⁰³·⁴⁶** across 26 blocks. A complete bound still requires the rest of the protocol and its Fiat–Shamir transcript. Claude subsequently checked the joint verifier view in two small geometries. Each honest masking configuration hid all tested witness dimensions in four draws per geometry, and each negative control exposed at least one. A separate three-place boundary test hid all tested dimensions in 4/4 honest draws and detected leakage in each of seven weakened configurations. The joint-boundary experiment is a separate proposed design. These finite-field tests leave the full candidate hiding argument open. [Joint-view rank results](../../zk60_claude_size_20261129/README.md) · [Joint-boundary test output](../../zk60_claude_size_20261129/b6b_joint_boundary_toy.out.txt)

Claude’s separate slot-mask experiment hid the witness in 4/4 honest draws for one linear slot. Several weakened configurations also hid it in that toy, while storing only the real coefficients exposed ten dimensions. Product slots and combinations of slots remain untested there. [Slot-mask results](../../zk60_claude_size_20261129/b6b_slot_mask_toy.out.txt)

The B6b component exercised a 2²¹ evaluation domain, one power of two above the existing installed block verifier’s transform limit. [Independent B6a review](../../zk60_claude_review_20261116/B6A_WP_S_INDEPENDENT_READ_20261125.md) · [Native domain limit](../../../ops/zkp-mvp/gpu-metal/hashline/src/private_block/protocol.rs) · [B6b adapter and integration audit](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md)

## Work awaiting a test result

| Question | Evidence available at the cutoff |
| --- | --- |
| Where does the compact prover spend its 611.750 s? | The trained total, the two baseline phase traces, and a generated-input compact block trace are available. The full compact phase trace and timings for wide Metal encoding and a revised W2 code rate are pending. [Timing table](PHASE_COMPARISON.md) |
| Does revision /2 pass on the same trained input? | Five detached hardening checks passed (two native, three classifier, guard `8ffcf37e9259`). A separate selector and the new accounting wording are specified. The W2 choice, final source, full proof, independent CPU replay and two-way /1–/2 refusal tests are pending. The trained result in this report is for /1. [Revision preflight](../../zk60_sol_20261105_w16r3/b6b/classifier/prepare_revision2.py) · [Decisions and guard records](../../../ops/zkp-mvp/RECOVERY_COORDINATION.md) |
| Does the size result transfer to 8B or to a single joint boundary? | A model based on 32 installed 8B layer manifests projects a 57,546,788-byte ceiling with sequential boundaries. The 3B joint-boundary proposal has a circuit design and small rank tests. Neither has a trained compact receipt. [8B size model](../../zk60_sol_20261105_w16r3/b6b/NEXT_TOKEN_8B_MODEL.json) · [Joint boundary plan](JOINT_BOUNDARY_BUILD_PLAN.md) |

## Earlier estimates using the original boundaries

Starting with the measured installed receipt, replacing only the block A/H openings with the modelled first opening gives **38,569,344 + 14,471,600 = 53,040,944 bytes**. This subtotal already exceeds the limit and still excludes the later tower that verifies the opening. Applying the measured path savings only to the retained sections puts that illustrative subtotal at **49,478,736–49,482,832 bytes** across the four fixtures, leaving about **0.52 MB** for all later stages. Both calculations combine a candidate estimate with actual baseline bytes. [Installed counts and savings](CENSUS.json) · [First-opening model](../../zk60_sol_20261105_w16r3/b6b/README.md)

Replacing all 27 boundary openings as well changes the budget materially. The retained sections then occupy **10,743,360 bytes**. After adding the modelled first opening, **24,785,039 bytes** remain for all replacement boundaries, the later tower and any extra framing under the strict 50,000,000-byte ceiling. These were planning allowances before integration. The full trained result above includes the replacement boundaries, later stages and native framing. [Installed census](CENSUS.json) · [Protocol and hiding obligations](../../../docs/zkmatrix-poc/W16R3_DESIGN_B6_20261105.md)

## Classifier quality on longer posts

A separate CPU study evaluated 855 windows from 56 selected, longer benchmark submissions. Evaluating every chunk detected **60/61** known-positive policy labels, up from **54/61** using the first chunk. It also flagged **12/63** known negatives, up from **1/63**. One positive violence label remained undetected. The study deliberately selected posts with positive annotations. These results describe that cohort. They provide no general-traffic accuracy estimate and add no native proof receipts to the four-receipt pilot. [Selection, per-policy results and numerical cross-checks](../app_multichunk_quality_20261128/README.md)

## Reproduce the checks

### Replay the W16B6B trained receipt

The accepted packet is an uncompressed TAR of 28 native frames and one public statement. The retained verifier is an Apple Silicon macOS executable. On the pilot host, start at the repository root with `guest_export` set to the separately provisioned verifier export and `ZK60_MODELS` set to the matching public checkpoint directory. Run the following with the normal host resource guard. The expected identity below was derived from the public model before proving. [Guest model selection](boundary_run.py) · [Native verifier source overlay](../../zk60_sol_20261105_w16r3/b6b/classifier/overlay.py)

```sh
packet=ops/zkp-mvp/candidate/w16b6b-20261129
receipt_dir=$(mktemp -d)
tar -xf "$packet/classifier-receipt.tar" -C "$receipt_dir"
env HL_GPU=0 RAYON_NUM_THREADS=8 ZK60_MODELS="$ZK60_MODELS" python3 scripts/zk60_resource_guard.py run \
  --class cpu --label w16b6b-guest-replay --need-gib 12 --cap-gib 18 -- \
  "$packet/zk60_classify" verify --artifact "$receipt_dir" \
  --export "$guest_export" --tables "$guest_export/token_io" \
  --policy shieldstral-1.0-3b-moderate-sexual/1 --label zk60-classify-verdict \
  --dev-w16b6b-public-content-only --min-bits 97 \
  --expect-statement bd45f8cb5f044df2d6ee75c665efa3a8da8a059893b595bbb4348a14e674eb46
```

### Rebuild and qualify from a clean directory

On the pilot host, `app_python` is the app environment’s Python executable and `new_destination` is a new path under owner-only scratch. From the repository root, the following command builds separate Metal prover and CPU guest executables for the frozen /1 profile, prepares the pinned fixture, derives the guest identity, generates one proof and checks the packet, owner, negative controls and frozen baseline. It uses the installed export and checkpoint. Fresh randomness can change proof hashes and Merkle path overlap. [Source assembler](../../zk60_sol_20261105_w16r3/b6b/classifier/prepare_candidate.py) · [Launcher](run_trained.py) · [Qualification checks](qualify_trained.py)

```sh
lane=results/zk60_astra_20261026/app_small_receipt_20261129
"$app_python" -IB "$lane/run_trained.py" "$new_destination"
```

The /2 assembly preflight produced identical prover and guest source trees, including the local dependencies, in a recursive byte comparison. This check used the draft assembler with SHA-256 `074c5545ff0b136d534fc19d5494c8f18c32d0631c89d3a11ea0b790473e042f`. The revised entry point can take `--prepare` and `--candidate-spec` for the final assembler and independently approved profile description. The measured trained receipt remains /1. [Revision assembler](../../zk60_sol_20261105_w16r3/b6b/classifier/prepare_revision2.py)

The following two read-only comparisons reproduce the archive census and the whole-run accounting on this checkout. Both matched their saved outputs byte for byte during report preparation.

```sh
set -o pipefail
audit=results/zk60_sol_20261105_w16r3/b6b/classifier
review=results/zk60_claude_size_20261129
python3 -IB "$audit/audit_archive.py" | diff -u "$audit/METRIC_RECHECK.json" -
python3 -IB "$review/w16b6b_run_accounting.py" | diff -u "$review/w16b6b_run_accounting.out.txt" -
```

### Earlier runs

On the pilot host, from this directory, use the app’s Python environment for the guest audit. It needs the retained public download and native logs. The wire census uses Python’s standard library and reads the same retained public objects. Both commands produced exact matches against their saved JSON. The historical native proofs and B6a timings above come from their original guarded runs. [Pilot audit](../app_multichunk_guest_20261128/audit.py) · [Census](census.py)

```sh
set -o pipefail
python -IB ../app_multichunk_guest_20261128/audit.py | diff -u ../app_multichunk_guest_20261128/AUDIT.json -
python3 -IB census.py | diff -u CENSUS.json -
```

From the repository root, the following command reruns the B6b arithmetic suite. Guard run `86b25a0b2ad8` recorded the 15-test result on November 29. [Test entry point](../../zk60_sol_20261105_w16r3/b6b/check.sh)

```sh
python3 scripts/zk60_resource_guard.py run --class build --label astra-b6b-report-recheck --need-gib 2 --cap-gib 4 -- sh results/zk60_sol_20261105_w16r3/b6b/check.sh
```

The following commands rerun the complete generated-input B6b component from the repository root and check the retained classifier files. The component requires the local native development crate and the offline Cargo dependencies. The audit takes the scratch directory containing the original receipt, compact packet and reconstructed guest copy. It hashes the three file sets, parses the block sections from the compact wire, and recomputes the combined estimate. Its November 29 run reproduced all 28 frame digests, the three receipt byte totals and the 23,769,504-byte retained subtotal. [Component harness](multiproof/examples/first_rung.rs) · [Packet audit](audit_candidate.py)

```sh
lane=results/zk60_astra_20261026/app_small_receipt_20261129
RAYON_NUM_THREADS=8 python3 scripts/zk60_resource_guard.py run \
  --class cpu --label b6b-tower-report --need-gib 24 --cap-gib 36 -- \
  cargo run --release --offline --locked --manifest-path "$lane/multiproof/Cargo.toml" \
  --features wide-rung --example first_rung -- installed tower
python3 -B "$lane/audit_candidate.py" "$receipt_scratch"
```

To regenerate the W16B1 classifier proof on the pilot host, use source commit `28cc87263ebe0d70dcc4dc2a82260bcc875ceb5d` and the recorded patch in an isolated checkout. Build the `zk60_classify` release example with `gpu-metal`. Run the fixture and pin phases before proving. Then run native verification and the owner check, pack and expand the receipt into fresh directories, and run verification with `--guest-receipt` pointing to the expanded directory. This path needs the pilot host’s installed model, tokenizer, app environment and guest kit. Fresh randomness changes proof digests and compact path sizes. [Phase driver](boundary_run.py) · [Transport CLI](frame_transport.py) · [Build and run identifiers](BOUNDARY_RESULT.json)
