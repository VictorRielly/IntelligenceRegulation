# Installed J stage counter budget

This proof-only record replaces the installed provider theorem's counter
condition at every reached call with one bound at the start of the 23-step
stage: `initial.counter.val + 819 ≤ U64.max`. No deployed Rust changes.

`installed_public_table_stage_run_bounded` has the same result and other
interfaces as `installed_public_table_stage_run`. It derives the original
`StageCounterRoom` internally. The loader placements, geometry, decoded schedule
and proofs, starting accumulator/history, and hash correspondence remain the
existing interfaces.

The counter proof works directly from successful extracted native calls:

- absorbs preserve the counter;
- a field challenge advances it by one;
- successful definition draws advance by the entry's draw count;
- an accepted sumcheck advances by its declared round count;
- an accepted routed step advances by its definition draws, one slot challenge,
  and the two round counts fixed by the native builder;
- each successfully reached loop prefix has exactly the sum of those costs.

These accounting lemmas require no caller-supplied counter bounds or hash
correspondence. The starting bound then supplies the space required by the
existing functional correspondence theorem. A refused step does not create a
later reached prefix; refusal behavior remains that of the existing theorem.

The installed schedule contributes 426 definition draws, 23 slot challenges,
and 370 rounds, totaling 819. This is the **stage** budget. The header's three
draws, both opening phases, and the end marker's two temporary draws are
separate until their native phases are composed. This record does not claim a
complete block budget, a cryptographic security bound, or a performance result.

## Replay

Use Lean 4.34.1 and the retained successful baseline replay folders:

```sh
bash results/zk60_cpu_j_counter/replay.sh D102_TOOLS BUILT_FORMAL PROVIDER ORDERED INSTANCES ROUTED TABLES
```

`PROVIDER` is the saved replay of the published
[`public table provider`](../zk60_cpu_j_public_tables/provider/README.md).
The four remaining baseline folders are the same dependencies used there.
The replay verifies their completion records and pinned Lean sources, then
reuses their compiled artifacts and compiles only the seven new modules in a
fresh directory. This relies on the retained baseline build artifacts; it does
not claim to rebuild the native extraction or its earlier proofs.

Two deliberately wrong specifications must fail at the intended new theorem:
claiming that one native challenge advances by two, and supplying only 818
increments of initial space. Negative-control diagnostics are stored separately;
failed compilations and their `sorryAx` reports are never positive proof evidence.

Replay `7c3d184fe4d4` completed with exit 0 on 2026-12-20 in 27 seconds,
with 4.10 GiB peak process RSS. It ran with a clean environment and plain macOS
PATH, adding only the pinned Lean executable. All 19 positive axiom reports use
standard axioms; both wrong specifications were rejected. The final theorem's
signature was also compared with the provider theorem: only its name and counter
premise changed; every other binder and the complete result are identical.
