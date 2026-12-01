# D82 per-block measurement

Arm A uses Wave-2 at `9fbc85292`, the installed W16R2 field dimensions and
the original 47 clear-vector absorbs. Arm B uses the same T128 source
dimensions and the switched core at W rates 1/8, 1/4 and 1/2. The five
installed prover switches are set on the device path. The isolated
test uses a five-thread prover pool and a one-thread verifier pool.
[Build plan](../../../docs/zkmatrix-poc/ZK60_SIZE_B6A_BUILD_PLAN_20261124.md#L399)

The general Metal schedule accepts all three domain widths in source.
The fused schedule covers 1/4 and 1/2. The device arm uses the existing
keyed coset encoder with one explicit zero pad per physical W row. At
each rate it checks every keyed leaf, three encoded columns and the
salted root against the CPU tower. A device refusal before a successful
trial leaves the rate untimed. A parity failure fails the test.

M1 emits GPU command-buffer time and enclosing commit wall time. The
host preparation covers W packing, component separation, coset powers
and conversion to evaluations. A separate host timer covers salt
generation and Merkle construction. M2 uses the original absorb calls
on one thread. M3 times the actual BAT and prover tower, including W2
commitment and BASE. M4 rebuilds BAT and verifies the tower on one
thread. The synthetic A/H columns satisfy the row-fold equations. They
are constructed outside the timed intervals. Common A/H authentication
and initial folding are outside the incremental comparison.
[Device and absorb test](source-wp0/complete/zk60_b6a_spike.rs) ·
[Native host fixture](source-wp0/complete/b6a_spike_host.rs)

Each arm has two warm-ups and seven recorded iterations. The GPU result
is the median command-buffer time. The host result is the median of
bridge, salt/tree, BAT and tower time, plus synchronous commit wall time
outside the GPU interval, minus the baseline absorb. The wall residual
can include device queue or driver time. Source reconstruction and the
CPU W reference are outside this total. The independent dense and
rational generator diagnostics use the same samples and coefficients
as BAT and are also outside the total.

The registered lines are 3.0 ms GPU and +5.0 ms host for pass, above
6.0 ms GPU or +15.0 ms host for kill. For passing arms, choose the
smallest total. Within 0.3 ms of that total, choose the arm with the
smaller receipt. The fixed eventual end-to-end comparison is A B B A
B A A B after a lead-in, with arm A from `9fbc85292`. Per-block results
apply to the synthetic measurements and the coded route.
[Fixed runner](run_wp0_spike.py)
