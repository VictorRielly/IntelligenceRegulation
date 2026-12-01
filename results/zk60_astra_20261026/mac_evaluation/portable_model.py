"""Load the audited amended evaluator from restored native public arrays.

Native conversion changed representation, FP12 metadata and T128 RoPE extent.
This adapter restores the numerical evaluator's constants and small base tables,
uses its original integer kernel and cache, and verifies the retained equivalence
audit. It never changes canonical sources, calibration or a production profile.
"""
import sys
import common as C

sys.path.insert(0, str(C.EXPORT))
import numpy as np
import calibration_port as P
from accuracy_stack import BITS, MODS, group_tables
from cached_integer import prepare


def decode_groups(groups, ids):
    C.require(groups.ndim == 2 and groups.shape[1] == 2 and groups.dtype == np.dtype('<i8'),
              'invalid group member table')
    C.require(ids.shape == (9216,) and ids.dtype == np.dtype('<i8'), 'invalid group IDs')
    C.require(np.all(ids >= 0) and np.all(ids < len(groups)), 'group ID outside member table')
    values = groups[ids]
    return values[:, 0].copy(), values[:, 1].copy()


def array(parent, spec):
    C.require(spec['file'] == C.Path(spec['file']).name, 'nonlocal array path')
    path = parent / spec['file']
    C.checked(path, spec['sha256'])
    value = np.fromfile(path, dtype=np.dtype(spec['dtype']).newbyteorder('<'))
    C.require(value.size == int(np.prod(spec['shape'])), 'array size differs')
    return value.reshape(spec['shape'])


def layer(index):
    C.require(type(index) is int and 0 <= index < 26, 'invalid layer')
    C.checked(C.NATIVE / 'profile.json', C.PROFILE_SHA)
    profile = C.read(C.NATIVE / 'profile.json')
    parent = C.NATIVE / f'layer_{index:02d}'
    C.checked(parent / 'manifest.json', profile['layers'][index]['manifest_sha256'])
    manifest = C.read(parent / 'manifest.json')
    audit = C.read(C.EXPORT / 'native_export_equivalence.json')
    C.require(audit['all_payload_bytes_verified'] and audit['array_count'] == 572,
              'missing original evaluator/native equivalence')
    for name, spec in manifest['arrays'].items():
        if name not in ('rope_cos', 'rope_sin'):
            C.require(spec['sha256'] == audit['layers'][index]['arrays'][name],
                      'native array differs from audited evaluator: ' + name)
    meta_dir = C.EXPORT / 's2_evaluation_t256' / parent.name
    completion = C.read(meta_dir.parent / 'complete.json')
    C.checked(meta_dir / 'ready.json', completion['layers_sha256'][index])
    C.checked(meta_dir / 'arithmetic.json', C.read(meta_dir / 'ready.json')['files']['arithmetic.json'])
    meta = C.read(meta_dir / 'arithmetic.json')
    fix = C.read(C.EXPORT / 'layer25_fix_candidate/complete.json')
    constants = dict(fix['constants'] if index == 25 else meta['constants'])
    expected = {k: constants[k] for k in manifest['constants']}
    expected['f_p'] = 12
    C.require(manifest['constants'] == expected, 'native/evaluator constants differ')
    base = C.EXPORT / 'dg_base_t256' / parent.name
    base_profile = C.read(base.parent / 'profile.json')
    C.checked(base / 'manifest.json', base_profile['layers'][index]['manifest_sha256'])
    base_manifest = C.read(base / 'manifest.json')
    weights = {name: array(parent, manifest['arrays'][name]) for name in
               ('wq', 'wk', 'wv', 'wo', 'gamma_a', 'gamma_m', 'wg_t', 'wu_t', 'wd_t')}
    for name in ('act', 'exp', 'rope_cos', 'rope_sin'):
        weights[name] = array(base, base_manifest['arrays'][name])
    model = P.fl.LayerModel({'w': weights, 'c': constants}, 256, mods=MODS)
    model.mult = {site: (array(parent, manifest['arrays']['m_' + site]).astype(np.float64), bits)
                  for site, bits in BITS.items()}
    groups = array(parent, manifest['arrays']['silu_groups'])
    ids = array(parent, manifest['arrays']['silu_group_ids'])
    ein, eout = decode_groups(groups, ids)
    members, actual_ids, tables = group_tables(ein, eout)
    C.require(members == [tuple(g) for g in (fix if index == 25 else meta)['group_members']]
              and np.array_equal(ids, actual_ids)
              and np.array_equal(tables, array(parent, manifest['arrays']['act'])),
              'group reconstruction differs')
    model.gate_pc = (ein, eout, np.empty((0, 0)), False)
    return prepare(model)
