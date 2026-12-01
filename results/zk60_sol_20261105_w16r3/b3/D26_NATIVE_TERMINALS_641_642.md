# D26 native terminal words under mask translation

The native extension loop injects a site's mask at its designated
round and supplies zero at the other rounds. Five checked Lean declarations connect that
recurrence on canonical `Fp2` words to the two coefficients computed by
the native claim builder. It then identifies the exact change in the
second mask evaluation that preserves the terminal word when the
unmasked data evaluation changes. The zero and one challenge refusals
are the guards used in this comparison.
[Lean proof](D26NativeTerminal641.lean) ·
[Formal certificate](D26_NATIVE_TERMINAL_641.json)

The B3 extension step preserves the weighted relation between a
virtual factor and its separately updated restricted components.
The claim queue can consume sites with different active rounds.
When each site meets its correction equation and the descriptor
schedule and main challenges agree, the native queue emits identical
claim parts and terminal values. This supplies the word-level
connection between the earlier field correction and the claim
assembly proof. [Field update](D26SlotCoefficients568.lean) ·
[Native claim queue](D26_CLAIM_ASSEMBLY_639_640.md)

The replay used the full retained terminal list and selected challenges.
It modeled two different data evaluations for each of 5,900 terminals,
computed the required paired mask evaluations, and reproduced every
terminal through 6,028 extension updates per world. The 32 B3 fanouts
also agreed in both worlds at each modeled aggregate step. The
controls covered three different active rounds in one virtual factor,
refused zero and one challenges, and checked that an incorrect
correction changes the word.
[Source and correction certificate](D26_TERMINAL_SHIFT_642.json)

The modeled inputs are not reconstructions of the original private
data or masks. The correction equation still has to be realized by
the same whole native randomness translation that preserves the
other openings, CFS constraints and admission behavior for arbitrary
native prefixes. Deployment and the concrete BLAKE3 comparison
remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_native_terminal641.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_terminal_shift642.py
```
