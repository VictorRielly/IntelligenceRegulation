# D26 whole-receipt owner schedule in the ideal model

The Lean proof assembles the regular and M owner rosters without moving
any registration deadline. In particular, a boundary commitment keeps
its predecessor epoch, and the two statement commitments stay in the
prelude. It derives clean execution when all private mint addresses are
fresh and distinct and the common external queries miss both private
catalogs. Under equal accepted output and rooted address footprint, the
two merged histories then have the same staged observer, including the
case when no external commit is granted.
[Lean proof](D26WholeOwner705.lean) · [Formal certificate](D26_WHOLE_OWNER_705.json)

The replay rechecks the accepted receipt and builds a shared positional
representation for all 137 regular and M owners across the 34 frames.
It keeps the actual archived salts and labels at visible positions.
Disjoint generated position tags represent the rest of each ideal
tape. The registration schedule represents 6,774,647 entries per
world. The replay reconstructs all 569,216 verified path calls and the
same 271,138 address-to-label entries at their original epochs. On
every regular owner it also evaluates an unopened column from both
compressed row tapes, checks the changed data row against a separate
full NTT, and finds different ideal leaf inputs. M uses the complete
field and catalog comparisons from step 702.
[Replay certificate](D26_WHOLE_OWNER_706.json) ·
[Absolute regular fits](D26_REGULAR_ABSOLUTE_703_704.md) ·
[M owner catalogs](D26_OWNED_CATALOG_701_702.md)

The symbolic schedule does not materialize or hash every private
regular column. The fitted row families are two modeled openings of
one retained receipt under a shared ideal tape. This is not a pair of
complete admitted native witnesses, a claim about real BLAKE3 on
hidden inputs, or a captured deployment history. The remaining join
must connect native witness construction and admission to the
complete receipt fibre, then establish the corresponding service
registration, query, and publication behavior.

```sh
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_whole_owner705.py
python3 -B results/zk60_sol_20261105_w16r3/b3/audit_d26_whole_owner706.py
```
