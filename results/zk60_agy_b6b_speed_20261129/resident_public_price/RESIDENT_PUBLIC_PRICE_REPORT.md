# Resident Public-Validation Reuse Pricing & Fixed-Coin Parity (`fd7b309b4`)

Measurement-only evaluation of Astra's `D65_RESIDENT_SEAL_PUBLIC_CHECK_V2.patch` (`1ed4db72c14c…`) on Batch 3 merge commit `fd7b309b4293ca6e4c34203a0175715996f34a84` (`ca51c5fc…`) against the qualified 52-token trained fixture (`cf37c7a2…`, 52 activation planes `8558a181…`).

## 1. Isolated 26-Block CPU-Second Pricing (`run_resident_price.py` UNCHANGED)

- **Guard:** `eb4b4af32ab4` (`--class cpu`, `RAYON_NUM_THREADS=8`, `HL_GPU=0`, exit `0`, `36 s`, peak `6.95 GiB` RSS).
- **Protocol:** 7 alternating pairs (`full=true` vs `full=false`, order flipped on odd repeats) across all 26 trained layers (`128 × 3072`), plus 7 independent reads of the first activation pair `L00` (`1,572,864 B`).
- **Median full 26-block `check_accuracy_for_shape`:** `1.544961 CPU-s` (range `1.542588–1.549228 CPU-s`).
- **Median retained check (`check_model` + 26× `record_for`):** `48.0 µs` (`0.000048 CPU-s`).
- **Median paired CPU-second saving:** **`1.544907 CPU-s`** (range `1.542530–1.549180 CPU-s`).
- **1% / `3.5 CPU-s` admission threshold (`02:04:52Z` rule):** **`clears_price_threshold = false`** (`44.1%` of the `3.5 CPU-s` bar).
- **Median first-layer activation pair read (`L00`):** `230.0 µs` (`0.000230 CPU-s`).

## 2. Refusal Comparison (`run_resident_price.py` UNCHANGED, all 6 PASS)

| Role | Test | Guard ID | Result |
| --- | --- | --- | --- |
| Reference (`6ef63f84…`) | `a24_a_refused_request_creates_nothing_and_the_stream_carries_on` | `c72563b1a267` | PASS |
| Reference (`6ef63f84…`) | `host_fast_w2_seal_chain_keeping_and_fast_planted_lookup_miss_refusal` | `f7e80cbc24ea` | PASS |
| Candidate (`b148b715…`) | `a24_a_refused_request_creates_nothing_and_the_stream_carries_on` | `98284051ecc1` | PASS |
| Candidate (`b148b715…`) | `host_fast_w2_seal_chain_keeping_and_fast_planted_lookup_miss_refusal` | `aa1d8945df62` | PASS |
| Candidate (`b148b715…`) | `resident_seal_preserves_witness_and_public_refusals` | `c13170abbf0a` | PASS |
| Candidate (`b148b715…`) | `resident_seal_refuses_changed_export_model_or_block_digest_before_witness` | `12b932f65f08` | PASS |

## 3. Real-Caller Fixed-Coin Full 26-Block Resident Parity (PASS)

- **Reference:** build `3ef0f4a5ed38`, parity `fd06d0f2856a` (`270.622 s`, peak `19.37 GiB` RSS, `0` reuse hits).
- **Candidate:** build `135a2c114104`, parity `2a400a2db749` (`268.341 s`, peak `19.37 GiB` RSS, **`26` reuse hits**).
- **Exact match verified:** all `28` full frame lengths & SHA-256 digests, all `26` H prefixes & both zero-sum rows (`J-CALLER-H`), all `26` transcript & RNG cursors (`RESIDENT-BLOCK`), in-memory CPU guest verification (`RESIDENT-VERIFIED|26|28|97`), invalid-chunk refusal before any frame, and `0` public/owner files written to disk.
- **Adaptation recorded:** Astra's unchanged `resident_fixed_parity.py` ran `prepare`, `reference-build`, and `reference-parity` (exit `0`), then hit `AttributeError` at line 160 because `classify-serve` emits `served.events` entries as JSON-encoded strings. Wrapper `finish_resident_fixed_parity.py` (`c1559b6e6825…`) decodes string entries in `read_case` and executes `candidate-build` + Astra's unchanged `resident_fixed_parity.py child`.
