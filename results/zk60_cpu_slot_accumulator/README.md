# Serial accumulator update for one J v2 slot

This package verifies the accumulator update after a slot has accepted. It receives the checked slot definition as data, including the ordered private tables and hosted coefficients. The enclosing 4-E1 slot refinement assumes `DefinitionMatches`, which relates the shipped definition builder to `P.define` on the same draws. The builder correspondence is a separate obligation.

`SlotVerify.Accumulate.apply_slot_refines` relates the extracted Rust accumulator to `ZK60.Exec.Block.slotAcc`. It compares the challenge and scalar appends, ordinary claims per commitment in terminal order, data parts followed by both reserved mask parts, evaluation functionals after standalone sum functionals, and the separate list of hosted sum functionals. The input checks provide in-range term, coordinate, schedule, and hosted indices and capacity for the computed widths and appended vectors.

The verifier caller supplies the accepted slot challenge, scalar, full challenge list, private terminals, and mask value. This update has no transcript operations. The installed joint wrapper's selective routing consumes these same inputs in the next refinement.

## Replay

Run `bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY OFFLINE_CARGO_HOME` from the repository. The inputs and tool pins match the [serial slot verification replay](../zk60_cpu_slot_step/README.md). This script reuses the slot verifier from its pinned commit, re-extracts both entry points, compares their generated Lean source byte for byte, and checks the axiom reports.

The accumulator fixtures cover the three slot kinds. One checks two private terms in order, including two data slices, fixed and complemented coordinates, and distinct extension mask coefficients. Another checks the hosted functional against the prior slot challenge and requires it to stay in the hosted list. The private-slot fixture checks that the only addition to the functional list is the evaluation functional.
