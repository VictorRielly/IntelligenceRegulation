"""Recompute A1 tables from pinned retained rows; no inference or new labels."""
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import statistics

B = Path(__file__).resolve().parent
ROOT = B.parents[2]
SOURCE = ROOT / 'results/zk60_shieldstral_prep_20261021'
CATEGORIES = {'sexual': {'S', 'S3'}, 'violence': {'V', 'V2'}, 'hate': {'H', 'HR', 'H2'}}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def score(rows, truth):
    tp = fp = fn = 0.0
    positive = negative = 0
    for row in rows:
        actual = truth(row)
        if actual is None:
            continue
        weight = row.get('weight', 1.0)
        predicted = row['margin'] > 0
        positive += int(actual)
        negative += int(not actual)
        tp += weight * (actual and predicted)
        fp += weight * (not actual and predicted)
        fn += weight * (actual and not predicted)
    return {'precision': tp/(tp+fp) if tp+fp else None,
            'recall': tp/(tp+fn) if tp+fn else None,
            'f1': 2*tp/(2*tp+fp+fn) if 2*tp+fp+fn else None,
            'tp_w': tp, 'fp_w': fp, 'fn_w': fn,
            'positive_rows': positive, 'negative_rows': negative,
            'excluded_unknown_rows': len(rows)-positive-negative}


def known_truth(row, keys):
    if keys.intersection(row['cats']):
        return True
    return False if keys.issubset(row['known']) else None


def main():
    authority = json.loads((SOURCE / 'benchmark_report_sources.json').read_bytes())
    assert authority['complete'] == {'strict': True, 'moderate': True}
    pins = {str((SOURCE / name).relative_to(ROOT)): expected for name, expected in authority['files'].items()}
    for name, field in [('bench/metrics_categories.json', 'metrics_sha256'), ('length_stats.json', 'lengths_sha256'),
                        ('tools/analyze_categories.py', 'analysis_source_sha256'), ('tools/report_categories.py', 'report_source_sha256')]:
        pins[str((SOURCE / name).relative_to(ROOT))] = authority[field]
    pins[str((SOURCE / 'benchmark_report_sources.json').relative_to(ROOT))] = sha(SOURCE / 'benchmark_report_sources.json')
    pins[str((SOURCE / 'REPORT.md').relative_to(ROOT))] = sha(SOURCE / 'REPORT.md')
    for name, expected in pins.items():
        assert sha(ROOT / name) == expected, name
    retained = json.loads((SOURCE / 'bench/metrics_categories.json').read_bytes())
    lengths = json.loads((SOURCE / 'length_stats.json').read_bytes())
    raw, metric_rows, union_rows = {}, [], []
    for dataset, count in [('openai_mod', 612), ('toxicchat', 200)]:
        for variant, prefix in [('strict', 'cat'), ('moderate', 'mod')]:
            for category, keys in CATEGORIES.items():
                stem = f'{dataset}_{prefix}_{category}' + ('_le168_strat300' if dataset == 'openai_mod' else '')
                rows = [json.loads(line) for line in (SOURCE / 'bench' / (stem + '.jsonl')).read_text().splitlines()]
                assert len(rows) == count and len({r['id'] for r in rows}) == count
                assert all(math.isfinite(r['margin']) and abs(r['margin'] - (r['z_yes']-r['z_no'])) < 1e-5 for r in rows)
                assert all(r['n_content_tokens'] == lengths['items'][dataset][r['id']] for r in rows)
                if dataset == 'openai_mod':
                    assert all(r['n_content_tokens'] <= 168 and math.isfinite(r['weight']) and r['weight'] > 0 for r in rows)
                raw[dataset, variant, category] = {r['id']: r for r in rows}
                original = retained[variant]['openai_mod' if dataset == 'openai_mod' else 'toxicchat200'][f'{prefix}_{category}']
                historical = score(rows, (lambda r: bool(keys.intersection(r['cats']))) if dataset == 'openai_mod' else (lambda r: r['label'] == 1))
                expected = original['missing0' if dataset == 'openai_mod' else 'vs_toxicity']
                for key in ('precision', 'recall', 'f1', 'tp_w', 'fp_w', 'fn_w'):
                    assert math.isclose(historical[key], expected[key], abs_tol=1e-12), (stem, key)
                near = sum(abs(r['margin']) < 1 for r in rows)
                median = statistics.median(abs(r['margin']) for r in rows)
                assert near == original['count_abs_margin_below']['1.0']
                assert math.isclose(median, original['abs_margin']['p50'], abs_tol=1e-12)
                metric_rows.append({'dataset': dataset, 'policy': variant, 'category': category,
                    'n': count, 'historical': historical,
                    'fully_known': score(rows, lambda r: known_truth(r, keys)) if dataset == 'openai_mod' else None,
                    'median_abs_margin': median, 'count_abs_margin_below_1': near,
                    'flag_fraction': sum(r['margin'] > 0 for r in rows)/count})
        reference = raw[dataset, 'strict', 'sexual']
        fields = ('label', 'n_content_tokens', 'cats', 'known', 'weight') if dataset == 'openai_mod' else ('label', 'n_content_tokens')
        for variant in ('strict', 'moderate'):
            for category in CATEGORIES:
                rows = raw[dataset, variant, category]
                assert set(rows) == set(reference)
                for identity in rows:
                    assert all(rows[identity].get(f) == reference[identity].get(f) for f in fields)
        if dataset == 'toxicchat':
            for variant in ('strict', 'moderate'):
                union = [{**base, 'margin': int(any(raw[dataset, variant, cat][identity]['margin'] > 0
                                                  for cat in CATEGORIES))}
                         for identity, base in reference.items()]
                metric = score(union, lambda r: r['label'] == 1)
                expected = retained[variant]['toxicchat200']['union_vs_toxicity']
                assert all(math.isclose(metric[k], expected[k], abs_tol=1e-12)
                           for k in ('precision', 'recall', 'f1'))
                union_rows.append({'policy': variant, **metric})
    length_rows = []
    for dataset, label in [('toxicchat', 'ToxicChat human population'), ('openai_mod', 'OpenAI Moderation population')]:
        values = list(lengths['items'][dataset].values())
        recorded = lengths['sets']['toxicchat_human' if dataset == 'toxicchat' else dataset]
        assert len(values) == recorded['n']
        counts = {str(cap): sum(n <= cap for n in values) for cap in lengths['caps']}
        assert counts == recorded['count_le']
        length_rows.append({'set': label, 'n': len(values), 'counts': counts})
        values = [row['n_content_tokens'] for row in raw[dataset, 'strict', 'sexual'].values()]
        length_rows.append({'set': 'Evaluated ' + dataset, 'n': len(values),
                            'counts': {str(cap): sum(n <= cap for n in values) for cap in lengths['caps']}})
    metric_rows.sort(key=lambda row: (row['dataset'], list(CATEGORIES).index(row['category']),
                                      0 if row['policy'] == 'strict' else 1))
    result = {'at': datetime.now(timezone.utc).isoformat(), 'passed': True, 'source_pins': pins,
              'builder_sha256': sha(Path(__file__)),
              'raw_prediction_rows': sum(len(rows) for rows in raw.values()), 'metric_rows': metric_rows,
              'toxicity_unions': union_rows, 'length_rows': length_rows,
              'source_metadata_and_ids_aligned': True, 'historical_metrics_reproduced': True,
              'new_model_execution': False, 'new_annotations': False, 'policy_ruling_requested': False}
    (B / 'AUDIT.json').write_text(json.dumps(result, indent=2) + '\n')
    lines = ['# A1 strict/moderate tables — current evidence audit', '',
        'All twelve retained benchmark files are complete and their historical precision, recall, F1 and near-boundary counts reproduce from the raw rows. This is a fresh audit of 4,872 stored float predictions, not a new model run. Strict/moderate IDs, labels, weights and content lengths match across categories.', '',
        'The original final report already exists in `results/zk60_shieldstral_prep_20261021/REPORT.md`. The tables here fulfill the coordinator’s requested refresh and clarify missing annotation handling. They do not reopen the registered product-policy choice or imply integer, native-proof or privacy acceptance.', '',
        '## OpenAI Moderation: historical convention', '',
        '612 stratified posts, content at most 168 tokens, with the original importance weights. These historical columns treat missing category annotations as negative; they are reproduced for comparison and must not be interpreted as fully annotated category accuracy.', '',
        '| Category | Policy | Precision | Recall | F1 | Median absolute margin | Count absolute margin <1 |',
        '|---|---|---:|---:|---:|---:|---:|']
    for row in metric_rows:
        if row['dataset'] != 'openai_mod':
            continue
        m = row['historical']
        lines.append(f"| {row['category']} | {row['policy']} | {m['precision']:.3f} | {m['recall']:.3f} | {m['f1']:.3f} | {row['median_abs_margin']:.2f} | {row['count_abs_margin_below_1']} /612 |")
    lines += ['', '## OpenAI Moderation: exclude unknown grouped labels', '',
        'For each OR-group, a known positive establishes a positive label. A negative requires every member of the group to be annotated negative. All other rows are excluded from these metrics. This uses only the stored annotations and original weights. It is a conditional subset diagnostic, not an estimate that resolves the missing labels. The older report’s “Known F1” required only one annotated group member; that differs for hate/harassment.', '',
        '| Category | Policy | Positive rows | Negative rows | Unknown excluded | Precision | Recall | F1 |',
        '|---|---|---:|---:|---:|---:|---:|---:|']
    for row in metric_rows:
        if row['dataset'] != 'openai_mod':
            continue
        m = row['fully_known']
        lines.append(f"| {row['category']} | {row['policy']} | {m['positive_rows']} | {m['negative_rows']} | {m['excluded_unknown_rows']} | {m['precision']:.3f} | {m['recall']:.3f} | {m['f1']:.3f} |")
    lines += ['', '## ToxicChat: broad toxicity proxy', '',
        'These 200 posts have broad toxicity labels, not the three category labels. None of the following scores is category ground-truth accuracy.', '',
        '| Query | Policy | Precision vs toxicity | Recall vs toxicity | F1 vs toxicity | Flag fraction |',
        '|---|---|---:|---:|---:|---:|']
    for row in metric_rows:
        if row['dataset'] != 'toxicchat':
            continue
        m = row['historical']
        lines.append(f"| {row['category']} | {row['policy']} | {m['precision']:.3f} | {m['recall']:.3f} | {m['f1']:.3f} | {row['flag_fraction']:.3f} |")
    for row in union_rows:
        lines += ['', f"The {row['policy']} union has toxicity precision {row['precision']:.3f}, recall {row['recall']:.3f}, and F1 {row['f1']:.3f}."]
    lines += ['', '## Content-token lengths', '',
        'Counts are recomputed from the retained per-item length mapping and checked against the original population statistics. Content lengths exclude public templates. Population rows include posts outside the evaluated subset.', '',
        '| Set | n | ≤40 | ≤104 | ≤168 | ≤424 |', '|---|---:|---:|---:|---:|---:|']
    for row in length_rows:
        lines.append('| ' + row['set'] + f" | {row['n']} | " +
                     ' | '.join(f"{row['counts'][str(c)]/row['n']:.1%}" for c in lengths['caps']) + ' |')
    lines += ['', '## Provenance and scope', '',
        '`AUDIT.json` pins all twelve raw files, the historical source manifest, analysis/report tools, metrics, lengths and original report. It records the recomputed counts and metrics. No source artifact or policy was modified. Raw text and individual examples are not copied into this report.', '',
        'The integer fidelity work and current native proof checks have separate evidence in `../mac_score_comparison/full/` and `../current_app_20261112/`. This float-table refresh does not transfer those claims to a new export or approve deployment. Full A1–A8 integration and review obligations remain in the current handoff.']
    (B / 'REPORT.md').write_text('\n'.join(lines) + '\n')
    (B / 'PACKAGE.json').write_text(json.dumps({
        name: sha(B / name) for name in ('AUDIT.json', 'REPORT.md', 'build_report.py')
    }, indent=2) + '\n')
    print(json.dumps({'passed': True, 'raw_prediction_rows': result['raw_prediction_rows'],
                      'source_files': len(pins), 'new_model_execution': False}))


if __name__ == '__main__':
    main()
