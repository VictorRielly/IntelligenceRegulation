# D26 row ownership from successful native admission

Successful admission gives a bijection between evaluation claim
occurrences with a real or imaginary component and the declared terminal
mask rows. The proof reads the actual use counter, so a duplicate claim
does not evade the result. A claim's dense row fold is zero on every
other member's pair and on the proximity rows. The checked determinants
give base-field independence on the owned pairs, supplying the ownership
and rank premises of the ordinary and H opening transports.
[Lean proof](D26AdmissionRows645.lean) ·
[Formal certificate](D26_ADMISSION_ROWS_645.json) ·
[Opening transport](D26_TERMINAL_OPENING_643_644.md)

The H sum claim is last and touches no terminal pair. Its own two rows
are below proximity and outside the ordinary pairs. The output endpoint
uses a different guard. It checks one claim with three exact row ranges
and nonzero coefficients, then runs the shared challenge check on a
clone. Its two designated proximity rows are followed by one extra row,
so it cannot use the general guard's last-two-rows layout. The endpoint
shape proof does not infer pair independence from nonzero coefficients
alone. [Pinned endpoint check](source-d26-sealed-statement541/hashline/src/private_block/token_io.rs)

The retained replay checked 103 openings, 5,934 claims, 5,900 terminal
pairs and 34 H sum pairs. It joined the 103 designated proximity pairs
to their selected transcript replies. It tested 1,273,060 row weights
against the accepted ownership map, including all 11,800 reserved
terminal rows across the openings. Controls refused shared and unowned
pairs, a proximity-reaching part, a zero touched coefficient, and
dependent terminal and proximity weights.
[Source and replay certificate](D26_ADMISSION_ROWS_646.json)

The proof covers the row conditions of successful executable checks. It
does not yet derive shared descriptors and the two evaluator reads for
arbitrary admitted witness builders, or join native CFS/M execution and
acceptance. Deployment and concrete BLAKE3 remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_admission_rows645.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_admission_rows646.py
```
