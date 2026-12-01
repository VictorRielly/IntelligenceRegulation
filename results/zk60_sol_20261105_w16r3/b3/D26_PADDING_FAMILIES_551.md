# D26 native right-padding across three held-out corpora

All nine padded cases and all three unpadded controls passed native T128 admission. The batch used the default pad ID 0 and one held-out sequence each from FineWeb, WikiText and LAMBADA. The controller fixed the first eligible sequence in each corpus before the run, excluding the documented calibration overlaps and prefixes already used for the earlier padding audit. Each padded case had a suffix that differed from its unpadded counterpart. [Fixed validation scope](D26_PADDING_FAMILIES_551_SPEC.json) [Guarded result](d26-padding-families551/RESULT.json)

| Corpus | Admitted right-padded lengths | Admitted unpadded control |
| --- | --- | --- |
| FineWeb | 8, 64, 127 | 128 |
| WikiText | 8, 64, 127 | 128 |
| LAMBADA | 8, 64, 127 | 128 |

Each padded case's live residual matched its unpadded control bit for bit at each of the 32 layers. All three controls' final residual hashes matched the independently audited D32 archive. The native pre-header diagnostic exercised input embeddings and lookups, block sealing and boundary checks, and the selected row's final norm, head and output lookups. Prompts, residuals and detailed native diagnostics stayed in the owner-only workspace. [Native diagnostic](source-d26-padding-families551/hashline/src/private_block/token_io/padding_audit.rs) [Prior single-sequence audit](D26_RIGHT_PAD_545.md)

The original controller exited zero. A separate check rehashed the binary and all 343 source files, validated the four resource guard records, and matched all 12 published outcomes to the owner-only results. This extends F6 coverage to the three fixed sequences at the tested lengths and pad policy. General prompt admission and deployed behavior remain open. [Terminal record](d26-padding-families551/attempt-000/terminal.json)
