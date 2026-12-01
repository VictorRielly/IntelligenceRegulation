# D26 compiled physical slot pairing

The corrected wire verifier no longer needs a caller-supplied equality for
every reached slot when both modes use the same compiled family source and
the same canonical wire. The new schedule derives the slot definitions
from the actual entering transcript and prior carry. Lean checks that
the two modes produce equal slot results, including errors, and pass the
same carry to the next slot. On the corrected 681 runner they return
the same optional receipt and keyed opening tape.
[Lean proof](D26SchedulePair685.lean) · [Formal certificate](D26_SCHEDULE_PAIR_685.json)

The compiler distinguishes four cases. Plain slots draw their ordered
family inputs. B2 batches absorb the layout descriptor, draw weights
before tau, then draw each member family's inputs. B3 forests use the
checked typed and direct piece constructors. The four sealed IN and OUT
arms draw their source-sized tau, and the OUT Boolean arm refuses zero
batch weights. Definition draws cannot be replaced by caller-supplied
transcript states. The proof uses the decoded slot's canonical words and
requires the supplied physical degrees to be positive.

The retained native replay checks 689 definition prefixes over 34 frames
and 17,015 transcript draws. That includes 557 plain slots, 96 B2 batches,
32 B3 forests, and four sealed slots. Each prefix is tied to the bytes
of its verified frame, the reached `pb-slot` absorb, and the terminal
state used by the next slot or M opening. The controls cover an altered
batch descriptor, the order of weights and tau, and a zero sealed Boolean
weight. The replay does not run a new prover or recompute private tables.
[Replay certificate](D26_SCHEDULE_PAIR_686.json)

The proof switches the A26 verifier mode and the checked B3 and sealed
typed/direct constructions. It shares the B2 scaling choice and the pure
family payload compiler. It does not yet derive all logical payloads or
earlier point registers from admitted model data, construct paired private
proofs across distinct receipts, or authenticate the mint and query histories
needed for deployed release.
[Corrected wire verifier](D26_WIRE_OPEN_681_682.md) · [Ideal release](D26_KEYED_RELEASE_683_684.md)

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_schedule_pair685.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_schedule_pair686.py
```
