"""Authenticated Mac representation of the frozen amended numerical evaluator.

The original numerical NPZ archives are absent. This is a separately versioned
loader of the byte-authenticated native arrays, using the retained original
equivalence audit and unchanged numerical kernels. It does not claim to have
loaded those missing archives or edit their frozen Linux path metadata.
"""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
EXPORT = ROOT / 'results/zk60_shieldstral_export_20261026'
PORTABLE = HERE.parent / 'mac_evaluation'
PIN_SHA = 'ae9e06504d1cc07686123290f25df940d3968cdeb28e40d450730c7d48a668ef'
ORIGINAL_WRITER_SHA = '8d6ce81b74316ef36a7b5202376f465611436d980e4a46a51aa0f32e474d922d'


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def authenticate_sources():
    pinfile = HERE / 'source-pins.json'
    if sha(pinfile) != PIN_SHA:
        raise ValueError('Mac writer pin authority changed')
    pins = json.loads(pinfile.read_bytes())
    if pins['schema'] != 'zk60-mac-writer-source-pins/1':
        raise ValueError('unknown Mac writer source pins')
    for name, expected in pins['files'].items():
        path = ROOT / name
        if path.is_symlink() or not path.resolve().is_relative_to(ROOT) or sha(path) != expected:
            raise ValueError('Mac writer source or metadata changed: ' + name)
    return pins


# Authenticate before importing the portable adapter and its dependencies.
authenticate_sources()
sys.path.insert(0, str(PORTABLE))
sys.path.insert(0, str(EXPORT))
import numpy as np
import portable_model
from common import portable_read_exact
from evaluation_export import source_pins
from shieldstral_geometry import rope_tables


def provenance():
    return {'loader_sha256': sha(__file__), 'source_pin_manifest_sha256': PIN_SHA,
            'original_writer_sha256': ORIGINAL_WRITER_SHA,
            'representation': 'authenticated-native-arrays-plus-original-equivalence-audit',
            'missing_original_npz_loaded': False,
            'original_metadata_modified': False}


class MacEvaluationExport:
    def __init__(self):
        authenticate_sources()
        plan = json.loads((EXPORT / 's2_evaluation_t256/evaluation.json').read_bytes())
        done = json.loads((EXPORT / 's2_evaluation_t256/complete.json').read_bytes())
        if (plan['schema'] != 'zk60-shieldstral-s2-evaluation/1'
                or plan['sources'] != source_pins() or done['layers'] != 26
                or done['plan_sha256'] != sha(EXPORT / 's2_evaluation_t256/evaluation.json')
                or plan['base_profile_sha256'] != sha(EXPORT / 'dg_base_t256/profile.json')):
            raise ValueError('original evaluator authority changed')
        audit = json.loads((EXPORT / 'native_export_equivalence.json').read_bytes())
        candidate = audit['layer25_candidate']
        if (candidate['complete_sha256'] != sha(EXPORT / 'layer25_fix_candidate/complete.json')
                or candidate['loader_sha256'] != sha(EXPORT / 'amended_evaluator.py')
                or not audit['all_payload_bytes_verified'] or audit['array_count'] != 572):
            raise ValueError('original amended-evaluator equivalence changed')

    def layer(self, index, tokens):
        if type(tokens) is not int or tokens != 128:
            raise ValueError('Mac activation writer is qualified only for T128')
        model = portable_model.layer(index)
        model.rope_int = tuple(a.astype(np.float64) for a in
                               rope_tables(tokens, int(model.c['f_ro'])))
        # Authenticate the exact T128 tables independently of the old T256
        # base tables loaded by the adapter. No geometry metadata is rewritten.
        parent = EXPORT / 'native_low_h24_t128' / f'layer_{index:02d}'
        manifest = json.loads((parent / 'manifest.json').read_bytes())
        for name, value in zip(('rope_cos', 'rope_sin'), model.rope_int):
            native = portable_model.array(parent, manifest['arrays'][name])
            if not np.array_equal(value.reshape(-1), native.reshape(-1)):
                raise ValueError('native T128 rotary table differs')
        return model
