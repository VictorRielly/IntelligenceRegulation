"""Summarize baseline source counters and bounded-planner outcomes per request."""
import json
from pathlib import Path
import sys

def extent(values):
    return [min(values), max(values)] if values else None

def summary(profile):
    blocks = profile['blocks']
    plans = [b['bounded_planner'] for b in blocks]
    suffix = [b['suffix_census'] for b in blocks]
    old = sum(s['t4_gpu_old_low_products'] for s in suffix)
    tree = sum(s['t4_gpu_tree_low_products'] for s in suffix)
    saved = profile['bounded_gpu_products_covered']
    plan_s = sum(p['plan_ns'] for p in plans)/1e9
    pack_s = sum(p['serialize_ns'] for p in plans)/1e9
    return dict(
        blocks=len(blocks),
        terms_per_block=extent([sum(b['eval_by_depth'])+sum(b['constant_by_depth']) for b in blocks]),
        eval_terms_per_block=extent([sum(b['eval_by_depth']) for b in blocks]),
        tiles_per_block=extent([b['counts']['t4_tiles'] for b in blocks]),
        raw_source_copy_gib=profile['totals']['t4_begin_source_bytes']/2**30,
        raw_begin_seconds={k.removeprefix('t4_begin_').removesuffix('_ns'):v/1e9 for k,v in profile['total_clocks'].items()},
        full_cache=dict(blocks_fitting=profile['blocks_fitting_existing_slot'],
                        metadata_bytes_per_block=extent([b['projected_slot_metadata_bytes'] for b in blocks]),
                        legacy_point_bytes_per_block=extent([b['counts']['t4_eq_old_point_bytes'] for b in blocks]),
                        bytes_after_tiles_weights_per_block=extent([b['available_factor_bytes'] for b in blocks]),
                        old_gpu_factor_products=profile['totals']['t4_eq_old_gpu_products']),
        bounded_low=dict(blocks_selecting=profile['bounded_blocks_selecting_groups'],
                         selected_groups_per_block=extent([p['selected_groups'] for p in plans]),
                         selected_tiles_per_block=extent([p['cached_tiles'] for p in plans]),
                         selected_tiles=sum(p['cached_tiles'] for p in plans),
                         serialized_bytes_per_selected_block=extent([p['serialized_metadata_bytes'] for p in plans if p['selected_groups']]),
                         conservative_bytes_per_selected_block=extent([p['conservative_metadata_bytes'] for p in plans if p['selected_groups']]),
                         free_bytes_after_serialization_per_selected_block=extent([3*2**20-p['serialized_metadata_bytes'] for p in plans if p['selected_groups']]),
                         old_low_gpu_products=old, old_low_products_covered=saved,
                         fraction_old_low_covered=saved/old if old else None,
                         once_cpu_table_products=profile['bounded_cpu_table_products'],
                         observed_plan_s=plan_s, observed_full_serialize_s=pack_s,
                         marginal_gpu_rate_for_100ms_gross_products_per_s=saved/.10 if saved else None),
        alternative_tree=dict(old_low_gpu_products=old, proposed_low_products=tree, proposed_low_subtractions=tree,
                              low_products_removed=old-tree, required_group_stage_barriers=sum(s['t4_gpu_tree_stage_barriers'] for s in suffix)))
def main():
    data=json.loads(Path(sys.argv[1]).read_bytes())
    rows={k:summary(v) for k,v in data.items()}
    assert set(rows)=={'W16R2','/1','/2','J','J31'}
    for name in ('J','J31'):
        assert rows[name]['terms_per_block']==[3267,3267] and rows[name]['tiles_per_block']==[32088,32088]
        assert rows[name]['full_cache']['bytes_after_tiles_weights_per_block']==[64064,64064]
    assert all(rows[name]['blocks']==count for name,count in [('W16R2',0),('/1',26),('/2',26),('J',26),('J31',32)])
    out=Path(sys.argv[2])
    out.write_text(json.dumps(rows,indent=2)+'\n')

if __name__=='__main__':
    main()
