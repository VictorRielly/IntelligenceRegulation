# D26 native evaluator and committed-row correspondence

The same flat message buffer supplies the prover's data and mask reads
and the opening's row matrix. Lean proves their equality for a packed
buffer and valid slice layout, including subrows, single rows and
multirow slices. The claim computation puts zero weight on the opening
pads. Preserving the ungrouped opening vector now preserves the
canonical terminal word without assuming separate equality of the data
or mask evaluator results. [Lean proof](D26NativeEvaluator647.lean) ·
[Formal certificate](D26_NATIVE_EVALUATOR_647.json)

The proof also checks why the slot cube can be evaluated at the native
claim point. A Boolean slot vertex selects exactly the matching live
bits, with flipped bits accounted for, and the remaining coefficient
comes from the fixed coordinates. When the live variable indices are
distinct, the resulting reference cube and direct packed evaluator
give the same word at arbitrary canonical challenges. A B3 prefix
restriction contributes its prefix selector times the restricted
evaluation. [Prior terminal and opening bridge](D26_TERMINAL_OPENING_643_644.md) ·
[Admitted row ownership](D26_ADMISSION_ROWS_645_646.md)

The source replay used 53,355 synthetic buffer words at all 5,900
retained terminal sites across 34 frames. It compared scatter and
broadcast with the direct slice evaluator, the packed data and mask
reads, and the emitted claim value through the extension recurrence.
There were 851 subrow, 1,185 single-row and 3,864 multirow sites. All
32 B3 fanouts recombined their three restricted pieces. Those pieces
cover 14,336 features per fanout, with the remaining 2,048 initialized
to zero by the source. The dense control checked every vertex of a
small cube with a fixed field coordinate, a flip and unused variables.
A separate control showed why repeated variable indices are excluded.
[Source and replay certificate](D26_NATIVE_EVALUATOR_648.json)

The replay does not recover private witness or mask rows. The universal
result is for the packed-message and reference evaluator models. The
remaining native argument must establish their premises for every
admitted builder path, including optimized execution, and connect them
to CFS, M and whole-run acceptance. Deployment and concrete BLAKE3
remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_evaluator647.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_evaluator648.py
```
