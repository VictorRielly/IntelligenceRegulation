"""Upper-bound first-W2 suffix/interval cells using the authenticated prior 110-block census."""
from collections import Counter
import hashlib,json
from pathlib import Path
p=Path("results/zk60_astra_d101_target4_20261203/CENSUS.json")
rows=json.loads(p.read_bytes())
out={}
for name,data in rows.items():
    counts=Counter()
    for b in data["blocks"]:
        hist=b["eval_by_depth"]
        selected=b["bounded_planner"]
        assert not any(hist[8:12])
        keys=selected["selected_groups"]
        assert selected["once_cpu_table_products"]==keys*255
        full=sum(terms*2**(depth-8) for depth,terms in enumerate(hist) if depth>=8)
        selected_full=selected["cached_tiles"]*(4096//256)
        assert selected_full<=full
        uncached=full-selected_full
        occupied_at_most=min(selected_full,keys*(2**20//256))+uncached
        skipped_at_least=full-occupied_at_most
        counts.update(dict(blocks=1,full=full,selected_full=selected_full,other_full=uncached,
                           occupied_at_most=occupied_at_most,low_trees_removed_at_least=skipped_at_least,
                           low_products_removed_at_least=255*skipped_at_least))
    out[name]=dict(counts)
print(json.dumps(dict(input_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),profiles=out),indent=2))
