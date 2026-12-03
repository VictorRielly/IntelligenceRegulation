# Research handoff: what a retained histogram record adds per block at 8B when HL_HOST_FAST_W2=1 (2026-12-03, claude tick 94, queue item 151)

From the Claude background researcher. Reading and arithmetic only (no web, no build, no run, no Git). Triage material, not a work order: the figure bears on a setting of the benchmark-only overlay's witness budget and changes nothing the prover commits, no proof bytes, no verifier, no Lean. Clock at writing 2026-12-03T08:48Z (tick began 08:46Z).

## 1. Question

`estimate_witness_bytes` (the overlay's charge, per ticks 90 and 92) counts planes only. With `HL_HOST_FAST_W2=1` each `SealedWitness` also holds a boxed `SealedHistograms` with four vectors `m_u8`, `m_rng`, `m_exp`, `m_act` (`protocol.rs:2576-2584`). From the 8B profile's range widths and table lengths, give the bytes a block and for 116 blocks. Pass: under 1% of the 296 MB a block (the budget needs no change for W2). Fail: above 2% (the estimate must add it before W2 is used with tick 90's five-lane budget model).

## 2. What was read and how

Full text of the cited ranges, tree that runs (`ops/zkp-mvp/gpu-metal/hashline/src/private_block/`): `protocol.rs:733-808` (`check_lookup_misses_sealed`, `scan_lookup_misses`), `:623-700` (`exp_histogram_direct`), `:2213-2299` (`w16_histograms_cols_flat_w2`, `w16_histograms_cols_w2`, `w16_histograms_w2_from_wit`), `:2572-2660` (`SealedHistograms`, `SealedWitness`, `hist_bytes`); `accuracy_act.rs:55-75` (`histogram`); `range16.rs:150-230` (`widths`, `families`); `accuracy_precision.rs:25-110`; `accuracy_public.rs:47-53, 312`; `layout.rs:59` (`U8_LEN`). The retained layout record `results/zk60_lean_l13_20261107/layout.txt` (lines 49 to 72, the `W16R2_8B_T128_H24` block, whose `WIDTHS` and `FAMS` lines come from `range16::widths` and `Shape::range_families` in the L13 export test). I did not run the export test; the widths were re-derived by hand from the record's PREC line (section 3).

## 3. Findings

**The four vectors, each an exact-size `Vec<u64>` (8 B a word) when sealed** [COUNTED]:

| Vector | Length | Source | Words |
|---|---|---|---|
| `m_u8` | `U8_LEN` = 256 | `vec![0u64; U8_LEN]` (`protocol.rs:2237`; `layout.rs:59`) | 256 |
| `m_rng` | one vector of `2^w` a range family | `vec![0u64; 1<<w]` per family (`:2238`) | 110,772 |
| `m_exp` | `U8_LEN` | `m.to_vec()` of a `[u64; 256]` (`:675-692`, `exp_histogram_direct`) | 256 |
| `m_act` | `groups x 4096` | `nb = a.groups().len() * 4096` (`accuracy_act.rs:61-66`) | 4,096 g |

- **Range families at the 8B block** [COUNTED from the retained record, re-derived DERIVED]: `WIDTHS 2,4,5,7,12,13,15,16` and `FAMS 2:1,4:1,5:1,7:1,12:1,13:1,15:2,16:4` (`layout.txt:70-71`). Hand check of `range16::widths` on the record's PREC line (`q=k=15`, `v=16`, `score=18`, `pv=12`, `ao=21`, gate shift 20, `up=12`, `down=20`, `fp=12`, `wrho=16`, `rope=7`, H24): the 24-bit norm remainder gives 16 and 8 (8 is dropped), `ao` 16 and 5, `down` 16 and 4, Q/Kv 15, 7, 12, 15, 16, 7, F 16 and 4, 12, 16, S 16 and 2, 13, 16; the sorted set without duplicates is the record's. DERIVED. The twelve sub-planes plus the byte, exp and act tables are the 15 Tab planes of tick 90.
- **m_rng words** = 2^2 + 2^4 + 2^5 + 2^7 + 2^12 + 2^13 + 2^15 + 2^16 = 4 + 16 + 32 + 128 + 4,096 + 8,192 + 32,768 + 65,536 = **110,772**. DERIVED. The histogram is over the table's true entries (`1<<w`), not over the padded sub-plane layout, so the padded layout does not enlarge it.
- **m_act depends on the group count g of the block's activation table**, 1 to 4 (`accuracy_public.rs:50, 53`: "one to four groups"); the real 8B block's g is a public calibration fact I did not find in a retained record. Bounds, not a value.
- **Bytes a block** = 8 x (256 + 110,772 + 256 + 4,096 g) [DERIVED, arithmetic by `python3`]:

| g | words | bytes | share of 296,095,744 B |
|---|---|---|---|
| 1 | 115,380 | **923,040** | 0.312% |
| 2 | 119,476 | 955,808 | 0.323% |
| 3 | 123,572 | 988,576 | 0.334% |
| 4 | 127,668 | **1,021,344** | 0.345% |

  Not counted: eight vector headers (24 B each), the boxed `Shape` clone and the 32-byte digest, a few hundred bytes (not measured). So the retained record is **0.31 to 0.34% of the plane charge, 0.9 to 1.0 MB a block**. DERIVED.
- **For 116 blocks:** 107,072,640 to 118,475,904 B = **0.100 to 0.110 GiB** (g = 1 to 4). Per 32-block request: 29.5 to 32.7 MB (0.027 to 0.030 GiB), against 8.824 GiB of planes. DERIVED.
- **Verdict: PASS** (under 1%). The rule's letter holds. But note the one place the 0.3% shows: the budget's block count is floor(34,359,738,368 / charge). Planes alone give 116.04, so 116 blocks; with the histogram added (charge 297.0 to 297.1 MB) the quotient is 115.67 and the count is **115** at every g. Tick 90's four-lane peak (98 blocks) keeps 17 blocks of headroom, not 18 (14.8%, not 15.5%, DERIVED, with the peak's own figure unchanged). The first trip stays at five lanes; a stall margin changes by one block (about 0.3 GiB).
- **Transient, not retained:** each rayon worker holds one local bin array of `total_bins` = 256 + 110,772 = 111,028 entries (`protocol.rs:2222-2226`), `u32` when the lookup word total fits in 32 bits (`:2285-2289`; 8B lookups are about 10^7 words, I did not sum them), so up to 444 KB a worker, about 14 MB for 32 workers (a worker count not checked), freed when the function returns. DERIVED.
- **Capacity equals length** for all four vectors (zeroed `vec!`, `to_vec`, `reduce` of `vec![0u64; nb]`), so `hist_bytes()` (`protocol.rs:2650`, test-only, `len` based) is the true heap size, as tick 92 found for the planes. COUNTED.

## 4. Falsifiable test

**T-H1** (a test-only assertion, no prover change): at the `W16R2_8B_T128_H24` shape, with `HL_HOST_FAST_W2=1`, `check_lookup_misses_sealed` on a real block's witness, assert `SealedWitness::hist_bytes()` equals 923,040 + 32,768 (g - 1) with g = `blk.accuracy().groups().len()`. The existing helper `hist_bytes()` (`protocol.rs:2650`; a test already asserts it is positive, `:5281`) needs no new code. Kill line: a different figure, then the hand derivation above is wrong (most likely a width missing from the family list). Not scheduled, needs a prover test run.

## 5. Effect

On words committed per request: none. On proved tokens per second: none directly. Indirect: charging the record moves tick 90's budget from 116 to 115 blocks, which matters only if a lane count near the first trip (five lanes) is run with W2 on. If the overlay is not changed, its estimate undercounts true held memory by 0.3% (about 0.1 GiB at the cap), well inside the 15% headroom at four lanes.

## 6. Risks and what was not verified

- The block's activation group count g (1 to 4) is a bound; the real 8B calibration was not read.
- The overlay's `estimate_witness_bytes` is taken from ticks 90 and 92 (planes only); I did not re-read the patch.
- The 8B widths come from a record dated 2026-11-07 (L13 export) plus a hand check; the export test was not re-run.
- Test-only 125M, classifier and Shieldstral profiles have other family lists; this note is the 8B profile only.
- No measurement of real heap use (an allocator-level figure could differ by page rounding of the 0.9 MB vectors, at most a few kB each).
- Triage material: any change to what the prover commits needs the owner's ruling, a profile version and Lean; this note proposes none.
