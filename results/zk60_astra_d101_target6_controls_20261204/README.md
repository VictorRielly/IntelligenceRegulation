# Target 6 serial salt reader qualification

**Target 6 passed the fixed proof and fresh activation checks.** The fresh observer measured candidate `740bca7b5` against first parent `562f38edf`. All 146 fixed-coin frame digests matched in order across five native profiles, as did 272 public A/H commitment roots indexed by block. Each verifier accepted the intact proof and produced the same exact refusal and damaged-frame digest for the truncated head, modified block and damaged tail. The six measured crate trees of the first parent match the accepted Target 5 merge. [Pinned trees](PINS.json) · [Fixed proofs and refusals](PARITY.json) · [Source review](../zk60_astra_d101_target6_source_review_20261204/README.md)

| Fresh proof profile | Checked requests in the observed build | Bulk A/H source vectors per request | Salt payload per request | Successful compact source seed reads per request |
| --- | ---: | ---: | ---: | ---: |
| W16R2 | 1 | 0 | 0 GiB | 0 × 32 bytes |
| /1 | 1 | 52 | 3.25 GiB | 52 × 32 bytes |
| /2 | 1 | 52 | 3.25 GiB | 52 × 32 bytes |
| J | 1 | 52 | 3.25 GiB | 52 × 32 bytes |
| J31 | 4 | 64 | 4 GiB | 64 × 32 bytes |

At each admitted source, the real commitment boundary received 2,097,152 salts in a single vector of 67,108,864 bytes. The fresh observer measured successful reads immediately after `read_exact`, with the per-thread before/after count around the actual source constructor. It separately measured bytes reused from the RNG buffer, stock refill calls, final position and unread tail. The checker logs and every observed off-scope commitment recorded zero bulk use. The accepted W16R2 receipt supplies the negative profile control. [Counts, final buffer distributions and fixed roots](ACTIVATION.json)

The ordinary and observed builds each produced eight freshly randomized receipts. A separate CPU-only first-parent executable accepted every receipt, including each trained 52-token opening. A final frame reader checked all 496 files across 16 distinct inventories and reconstructed the synthetic receipt IDs. The minimum reported floor was 97 bits. Both W16R2 receipts exceeded 100 MB. Their 56 payload files were released after a second independent readback matched this record. The cross-check reports retain each frame size and SHA-256. This qualification covers correctness and activation. The performance decision uses the registered ordinary and matched diagnostic crossovers. [Fresh readback](FRESH.json) · [Ordinary receipts](ORDINARY-CROSS.json) · [Observed receipts](OBSERVED-CROSS.json) · [Binaries and guard records](SOURCES-AND-GUARDS.json) · [Reproduction](reproduce/RUNBOOK.md)

The fixed proofs and ordinary fresh receipts ran before the history rewrite. Their original revision identifiers are preserved in the raw records. After a test moved to its own test-only file, all 367 first-parent files and all 368 final-candidate files in the six measured crates matched the respective current Git archives byte for byte. The fresh observer ran on a new build from the rewritten candidate. [Current source inventories](REBASED-SOURCES.json) · [Test relocation](TEST-RELOCATION.json)
