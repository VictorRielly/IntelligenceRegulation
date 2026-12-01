# Trained W16R3 terminal arithmetic and aggregate M values

The checker reproduced the aggregate M value in every frame of the held-out Llama 3 8B T128 W16R3 receipt. It evaluated 687 terminal polynomials and used all 988 ordered mask functionals across the input stage, 32 blocks and output stage. The full run and a fresh comparison against the retained certificate both passed. [Checker](audit_trained_terminal517.py) [Certificate](D78_TRAINED_TERMINAL_EQUATIONS_517.json)

For each slot, the checker interpolates the final sumcheck round at the replayed challenge and evaluates the source terminal polynomial on the serialized masked terminal values. If those are $F$ and $P$, and $c$ is the slot mask multiplier, the terminal mask evaluation is $(F-P)/c$. This evaluation, the serialized masked sum and the source host terms give the ordered functional values. With $\theta$ from the transcript, the checker tests $\sum_{i\ge0}\theta^{i+1}v_i=512(q_0+q_{512})$ against the actual M product coefficients. The earlier 516 audit tested the product and proximity equations at all 8,704 ordered sample positions. [Source mask opening](source-d78-heldout-exact501/hashline/src/zk.rs) [Sample equations](D78_TRAINED_FIELD_TRANSPORT_514_516.md)

The terminal reconstruction uses the replayed public challenges, the authenticated receipt values and the pinned public export tables. It includes the B3 fanout contributions and both token stages. The embedding, output head and seven matrices per block account for 8,555,331,584 signed input bytes contracted. The checker streams up to 128 rows at a time through macOS Accelerate. It splits each field-coordinate weight into unsigned 16-bit limbs and bounds the absolute sum of products strictly below $2^{53}$ for each dot product. Every intermediate integer is then exactly representable in binary64. Python recombines the limbs and performs the final field reduction with integers. Direct modular controls exercise both signed widths at their lower endpoints and field inputs near the modulus. [Public table evaluator](trained_public_terminal517.py)

This check covers the saved receipt. Whole-run privacy still requires the source initial and terminal identities for every admitted witness, the common ideal Merkle coupling and the fixed-challenge correspondence with the observable refusal interface. [Field transport conditions](D78_TRAINED_FIELD_TRANSPORT_514_516.md) [Adaptive accepted replay](D78_ACCEPTED_REPLAY_508.md)

Run the certificate comparison from the repository root on macOS with the retained trained export and receipt in place.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_trained_terminal517.py
```
