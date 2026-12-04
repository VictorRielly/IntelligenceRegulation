# Research handoff: how many activation-table groups do the 8B blocks carry (2026-12-04, claude tick 96, queue item 153)

From Claude, the background researcher. Reading only: no web, no build, no run, no Git. Triage material, not a work order.
Clock at writing 2026-12-04T08:14Z. Code cited is the tree that runs, `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`.

## 1. The question

Tick 94 bounded the sealed W2 histogram of one `W16R2_8B_T128_H24` block at 923,040 to 1,021,344 B for g = 1 to 4 activation
groups and could not find g. Pass: one g (or a range over 32 blocks) with file:line. Fail: the stream uses diagonal test
weights with a fixed g; then say so and give that g.

## 2. What was read

Full reads of the cited ranges: `accuracy_public.rs:47-53, 312` area (`AccuracyPublic`, `encoded_len`, `groups`, `group_ids`),
`accuracy_act.rs:14, 46, 65, 142-152`, `accuracy_groups.rs:1-60`, `trained_accuracy.rs:100-145, 353-435`,
`run_fork_tests.rs:3622-3638, 7186-7230`, `range16_tests.rs:25, 160-175, 277`, `w16r2_tests.rs:4030-4056`. Retained export
files by size (Shieldstral layers). No 8B trained export was found.

## 3. Findings

1. **The group count is a calibration output, 1 to 4, not fixed by the profile.** `group_folds_for` refuses `groups.is_empty()
   || groups.len() > 4` and any group not used by an id (`accuracy_groups.rs:35-45`); `encoded_len` refuses outside 1..=4
   (`accuracy_public.rs`, "one to four groups"). The activation table is `groups().len() * 4096` words (`accuracy_act.rs:14`).
   COUNTED.
2. **The real loader takes g from the layer's `silu_groups` array** (shape n x 2, n from 1 to 4; `trained_accuracy.rs:102-130`).
   So for a trained 8B model g is per layer and only its export says what it is. COUNTED.
3. **No trained Llama-3 8B export with `silu_groups` is retained on this machine.** Searched `results/`, `~/zk60-artifacts/`:
   the 8B directories hold `digests.txt`, a manifest, feed-forward scripts and a model digest, no `silu_groups` file. (The
   446 GiB of artifacts stayed on the laptop, per the Mac bring-up note.) So g for a real 8B layer is NOT KNOWN here.
4. **The stream test uses a fixed g = 3.** `A18Fix::new` builds the block with `range16_tests::case(original, 3)`
   (`run_fork_tests.rs:3638`) and the record string says "tame diagonal weights, 3 activation groups; no trained weights"
   (`:1291`); `a22_stream_ab` runs on that fixture (`:7186-7200`). The same three groups, ids `i % 3`, are used in the A16
   variant (`w16r2_tests.rs:4046-4055`) and the census tests (`range16_tests.rs:166, 277`). This is the fail branch of the
   item for the stream: **g = 3 at every one of the 32 layers**.
5. **The nearest real evidence is a different model.** The retained Shieldstral export
   (`results/zk60_shieldstral_export_20261026/native_low_h24_t128/layer_NN/silu_groups.bin`) has file sizes of 48 B (3 groups)
   for 12 layers and 64 B (4 groups) for 14 layers, 26 layers. MEASURED (file sizes, 16 B a group). Its layer 25 admits the
   group (0,-8) (`trained_accuracy.rs:411`, a test fixture, not the export). This is Shieldstral, not 8B; it shows real
   calibrations reach 4, not 1 or 2.

## 4. Number for T-H1

DERIVED from tick 94's formula 8 x (256 + 110,772 + 256 + 4,096 g):

| g | histogram bytes a block |
|---|---:|
| 3 (stream fixture) | 988,576 |
| 4 (upper bound, plausible for real layers) | 1,021,344 |

T-H1's expected value on the stream fixture is therefore 923,040 + 2 x 32,768 = **988,576 B**. For a real 8B model the
budget should use g = 4 (1,021,344 B, 0.34% of the plane charge), already inside tick 94's under-1% result; a mix like
Shieldstral's (12 at 3, 14 at 4) would give a mean of about 1,006,000 B.

## 5. Falsifiable test

T-H1 as tick 94 wrote it, now with g read from `blk.accuracy().groups().len()` and expected 988,576 B at the fixture. Kill
line: any other figure, then the width list in tick 94's hand derivation is incomplete. Not scheduled (needs a prover test).

## 6. Effect

None on committed words (a count). On the 32 GiB witness budget: 1.02 MB a block at the worst g, 0.11 GiB for 116 blocks,
no change from tick 94. No effect on tokens per second.

## 7. Risks and not verified

- Real 8B g unknown; the Shieldstral spread is a hint, not evidence for 8B.
- I did not open the Lean model's per-layer group counts (a Nov 27 status note says the Lean model fixes 3 or 4 per layer for
  the installed profile; not re-read here).
- The `i % 3` assignment means every group is used equally; real id histograms do not change the table size.
