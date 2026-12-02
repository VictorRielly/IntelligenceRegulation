# Optional independent kernel verification with nanoda

This draft adapts the historical RLT external review at eee3eb57. Four top theorems were accepted by nanoda with a 256 MiB worker stack, with Classical.choice removal controls. Those results apply only to that audited source pin.

Build formal/ using its registered toolchain, then invoke from repository root:

    bash scripts/rlt_nanoda.sh TAG MODULE FULLY_QUALIFIED_DECL /tmp/nanoda-results

Select a current declaration that actually depends on Classical.choice, since the negative control deliberately requires refusal when this axiom is excluded. The script clones pinned lean4export and nanoda revisions into a fresh work directory per invocation (requires git, cargo, Lean/Lake and network access). It preserves the export and logs there. R7_WORK sets the parent work directory and R7_STACK_BYTES sets worker stack size. Requires Linux-compatible tools. The operator must inspect source identity, toolchain and results; not a deployment or cryptographic soundness certification.

Static syntax check: bash -n scripts/rlt_nanoda.sh

The adapted script has not been executed against the current upstream revision. Historical theorem names and populations are not asserted to be current. This draft requests maintainer feedback before further replay.
