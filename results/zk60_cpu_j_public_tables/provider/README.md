# Installed J v2 public-table provider

The Rust implementation of `PublicTableProvider` supplies all 47 tables through the existing `StageDefinition`. It uses the seven published weight folds, fifteen arithmetic tables, and 25 slot-19 lookup tables. The provider puts each table at its scheduled public ordinal. The lookup compression uses the beta and gamma from the same history consumed by the stage. A rejected source generator returns an empty entry at its ordinal, which the builder reports as a malformed table when it needs that entry.

`InstalledTablesPlaced` is the loader interface. It includes validity of the model's public block, the seven weight and coefficient placements, the two gain rows, the cosine and sine rows, the group-ID row, the exp and activation layout with the active group centers, and the native group count. The table proof also uses the original stage geometry and hash correspondence.

- `shipped_public_ordinals` proves the complete public index range from the model's numbered tables for each scheduled slot. `shipped_public_count` sums the lengths to 47.
- `native_public_vectors` proves every vector entry and every field word against `pubsU1` at the actual history and draws.
- `installed_provider_calls` derives the needed provider result from the reached call's actual draw instruction, the fixed schedule and the single loader interface.
- `installed_public_table_stage_run` gives the installed 23-step loop result with verifier-owned table construction. Its run-time premise `StageCounterRoom` is the existing counter bound for each reached call.

Replay uses the published block-definition loop replay as the base crate and recompiles the builder and loop against one combined extraction. It checks both extraction digests, the native dispatch and lookup-history fixtures, and the theorem axioms.

```sh
bash replay.sh D102_TOOLS BUILT_FORMAL ROUTED INSTANCES ORDERED TABLES LOOP
```

The five replay directories are the successful routed-step, routed-instances, ordered-loop, table-adapter, and block-definition loop records. Use the same Lean and Rust pins as the block-definition loop replay.
