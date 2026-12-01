# D26 physical plan assembly and slot carry

The normalized verifier now composes B2 batches and B3 forests from
their ordered logical families. The B2 assembler replaces the first
zero equality, implements both coefficient placements and retains the
same private descriptors and host order. B3 builds the contiguous
local family ranges and applies the inverse power-of-two lift to each
local result. Lean proves that both compositions preserve the exact
private site order and consume their declared table ranges. It also
proves that the original B2 scalar index and the M host resolver agree
on a leading unchanged prefix when the referenced slot is an earlier
private singleton.
[Lean proof](D26NativePlan663.lean) · [Formal certificate](D26_NATIVE_PLAN_663.json)

The slot adapter now carries the same masked terminal words into the
ordinary and deferred claims and the recovered evaluation into M.
The cases for a standalone Gamma and a delayed host Gamma are
separate. The token IO-s guard selects exactly one input claim at the
sealed owner's row width. That claim is held outside the immediate
output accumulator. On a resolved host schedule, forgetting the
accumulator gives the existing checked verifier, including its refusal
and transcript state. With positive sumcheck degree the A26 switch
preserves the entire result, including the accumulator.
[Prior closure checker](D26_NATIVE_CLOSURE_661_662.md)

The replay reconstructed 96 B2 batches with 160 weighted families.
For each it compared explicit residual weights with equality scaling
on real challenge points and terms and sparse probe public tables.
It checked 384 block host references and all 96 local ranges of the
32 B3 forests. Omitting the lift changed every forest result. The
sealed OUT claim matched the single deferred terminal and the narrow
row width. Substituting the ordinary token-stage width changed that
claim. Across 34 retained frames the replay matched the order of all
992 M functionals and their 1,378 coefficient terms. A separate
zero-coefficient control retains its term rather than dropping it.
[Replay certificate](D26_NATIVE_PLAN_664.json)

The Lean adapter takes the logical family's public values and
expression as inputs. It requires the extent facts needed for the
source's slice reads. It does not prove that every Rust logical
family constructor supplies those facts or agrees with a fully typed
expression. The replay uses probes for the closed polynomial and its
derived M values. It does not recontract the trained public matrices
or generate new proofs. The earlier exact audit covers the same
pinned bytes. The next step is to derive the model-facing family
expressions, descriptors and extents from admitted constructors, then
use them in the reached two-world slot and release proofs.
[Exact trained terminal evidence](D26_TRAINED_TERMINALS_570.json) ·
[Reached-reader join](D26_SLOT_VERIFY_659_660.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_plan663.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_plan664.py
```
