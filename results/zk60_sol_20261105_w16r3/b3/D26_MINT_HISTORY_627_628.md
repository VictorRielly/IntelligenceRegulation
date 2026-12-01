# D26 private Merkle registration history

The staged verifier no longer needs a separate assumption about which
calls are in the private mint table. In the ideal model, it is enough
that the tree's registration commands occurred before verification and
that the played history had no conflict. Lean proves that the native
level order and the older recursive catalog contain the same calls.
That order computes all salted leaves first and then hashes adjacent
left/right pairs one level at a time, up to the singleton root.
[Mint-history proof](D26MintHistory627.lean) ·
[Nine checked declarations](D26_MINT_HISTORY_627.json)

The proof uses the same no-conflict event as the earlier adaptive
real-to-shadow comparison. Mints remain in the history across additional
queries, releases and later registrations. A history can record two
conflicting labels for one address, so membership alone does not prove
that a cached label is correct. On a clean history, the oracle agreement
invariant gives that extra step. Each world can therefore use its own
history in the sampled-field bridge. The same ordered verifier batch
follows when their sampled field values and positional tape agree.
Publication still requires the external commit flag.
[Adaptive conflict proof](D26_DEFERRED_MERKLE_588_594.md) ·
[Sampled-field bridge](D26_FIELD_MERKLE_BRIDGE_625_626.md)

The source and retained-shape check matched 137 trees, 3,387,392 salted
leaves and 3,387,255 inner positions. Both endpoint trees are prepared
before frame 0. They and 33 previous-frame boundary trees are opened
after the frame in which they were prepared. The pinned regular PCS
host and device branches join before salting and private tree
construction. The M builder uses the same level schedule, and both
verifiers check the expected depth before folding the path.
[Source and schedule certificate](D26_MINT_SCHEDULE_628.json)

The executable controls checked all 63 paths of six small complete
trees after interleaving other commands. Omitting a requested leaf
lacked mint support. Reminting it at the same address with a different
label retained the old entry in the log but failed the clean-history
check.

The source check pins loop structure and owner handoffs. It does not
capture raw private hash inputs or prove that every admitted native
execution lowers to the required commands, including correct device
column output. Universal native field agreement, the deployed observer
and the concrete BLAKE3 comparison also remain open.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_mint_history627.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_mint_schedule628.py
```
