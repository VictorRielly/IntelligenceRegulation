"""Resident writer with explicit, authenticated native-export selection.

The default retains the qualified baseline representation. An explicit A29
selection changes the numerical export through its pinned loader; arithmetic,
matrix blocking and range checks remain shared. Retained arrays are read-only.
Requests remain bounded and private, with no activation values in IPC.
"""
import hashlib
import json
import os
from pathlib import Path
import sys
import time

from export_selection import select_export

B = Path(__file__).resolve().parent
ROOT = B.parents[2]
ORIGINAL = B.parent / 'a3_mac_writer_20261105'
ORIGINAL_SHA = '27a6742dbb3fdc8d47cd53406579379608b56cff6a2f8c334fdc54768d6388d5'
TOKENIZER = B.parent / 'app_decision_refresh_20261104/tokenizers/tekken.json'


def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def authenticated_module():
    if sha(ORIGINAL / 'write_item_activations.py') != ORIGINAL_SHA:
        raise ValueError('original activation writer changed')
    sys.path.insert(0, str(ORIGINAL))
    import write_item_activations as old
    if Path(old.__file__).resolve() != ORIGINAL / 'write_item_activations.py':
        raise ValueError('unexpected writer module')
    return old


def freeze_arrays(value, seen=None, arrays=None):
    """Freeze every owned/view ndarray, counting unique storage allocations."""
    import numpy as np
    seen = set() if seen is None else seen
    arrays = {} if arrays is None else arrays
    if id(value) in seen:
        return arrays
    seen.add(id(value))
    if isinstance(value, np.ndarray):
        value.flags.writeable = False
        base = value
        while isinstance(base.base, np.ndarray):
            base = base.base
        base.flags.writeable = False
        arrays[id(base)] = base.nbytes
    elif isinstance(value, dict):
        for child in value.values():
            freeze_arrays(child, seen, arrays)
    elif isinstance(value, (list, tuple)):
        for child in value:
            freeze_arrays(child, seen, arrays)
    elif hasattr(value, '__dict__') and type(value).__module__ != 'builtins':
        freeze_arrays(vars(value), seen, arrays)
    return arrays


class ResidentWriter:
    def __init__(self, export=None):
        started = time.monotonic()
        self.selection = select_export(export)
        self.old = old = authenticated_module()
        for path, expected in (
            (old.NATIVE / 'profile.json', old.PROFILE_SHA256),
            (old.NATIVE / 'complete.json', old.DERIVATION_SHA256),
            (old.HERE / 'native_export_equivalence.json', old.EQUIVALENCE_SHA256),
            (old.HERE / 's2_evaluation_t256/complete.json', old.EVALUATION_SHA256),
        ):
            if sha(path) != expected:
                raise ValueError('original numerical/native authority changed')
        # Both exports use the pinned tied embedding; consume the bytes hashed here.
        raw = self.selection.embedding_payload()
        self.embedding = old.np.frombuffer(raw, dtype='<i2').reshape(old.VOCABULARY, old.D)
        if self.selection.name == 'baseline':
            # Preserve the qualified default loader and numerical representation.
            baseline = old.MacEvaluationExport()
            self.models = tuple(baseline.layer(index, old.T) for index in range(old.LAYERS))
        else:
            self.models = tuple(self.selection.load_layer(index) for index in range(old.LAYERS))
        self.selection.recheck()
        self.array_bytes = sum(freeze_arrays((self.embedding, self.models)).values())
        from proven_media.shieldstral_text import ShieldstralTextEncoder, TEKKEN_SHA256
        self.encoder = ShieldstralTextEncoder(TOKENIZER)
        self.templates = old.policies()
        self.ready = {'profile_sha256': self.selection.profile_sha256, 'original_writer_sha256': ORIGINAL_SHA,
                      'writer_sha256': sha(__file__), 'tokenizer_sha256': TEKKEN_SHA256,
                      'layers_loaded': len(self.models), 'array_bytes_counted': self.array_bytes,
                      'numpy': old.np.__version__, 'startup_seconds': time.monotonic() - started,
                      'export': self.selection.provenance(),
                      'selection_sha256': sha(B / 'export_selection.py')}

    def provenance(self):
        if self.selection.name == 'baseline':
            return {'portable_source': self.old.provenance(),
                    'evaluation_export_sha256': self.old.EVALUATION_SHA256}
        return {'portable_source': self.selection.provenance(),
                'evaluation_export_sha256': None,
                'evaluation_export_note': 'A29 native-format export; baseline evaluation archive not used'}

    def tokenize(self, text_file, output):
        old = self.old
        text = old.private_read(text_file, 65536).decode('utf-8')
        ids = self.encoder.content_ids(text)
        rows = []
        for template in self.templates.values():
            for chunk in template.plan(len(ids)):
                rows.append({'name': f'{template.category}-c{chunk["index"]}',
                             'policy_id': template.policy_id, 'content_file': str(output / 'content.ids'),
                             'chunk_index': chunk['index']})
        output.mkdir(mode=0o700, exist_ok=False)
        old.private_write(output / 'content.ids', (','.join(map(str, ids)) + '\n').encode())
        old.private_write(output / 'request.json', old.json_bytes(rows))
        return {'tokens': len(ids), 'category_chunks': len(rows)}

    def write(self, request_file, output):
        old = self.old
        started = time.monotonic()
        self.selection.recheck()
        raw = old.private_read(request_file, 65536)
        prepared = old.prepare_requests(json.loads(raw))
        output.mkdir(mode=0o700, exist_ok=False)
        old.private_write(output / 'request.json', raw)
        for item in prepared:
            (output / item['name']).mkdir(mode=0o700)
            item['files'] = {}
            item['values'] = self.embedding[list(item.pop('prompt'))].copy()
        for layer, model in enumerate(self.models):
            for item in prepared:
                x = item['values']
                rec = old.S2RecPos(1)
                y = old.P.fl.rx_block(x.reshape(1, old.T, old.D).astype(old.np.float64),
                                      model, frozenset(old.P.fl.SITES), rec)[0]
                y = old.checked_words(y, rec, (old.T, old.D))
                for label, value in (('in', x), ('out', y)):
                    name = f'x_{label}_L{layer:02d}.bin'
                    data = value.astype('<i2', copy=False).tobytes()
                    old.private_write(output / item['name'] / name, data)
                    item['files'][name] = {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}
                item['values'] = y
        rows = [{k: v for k, v in item.items() if k != 'values'} for item in prepared]
        result = {'schema': 'zk60-private-item-activations/2', **self.provenance(),
                  'profile_sha256': self.selection.profile_sha256,
                  'selected_export': self.selection.provenance(),
                  'writer_sha256': sha(__file__), 'original_writer_sha256': ORIGINAL_SHA,
                  'resident': True, 'request_sha256': hashlib.sha256(raw).hexdigest(),
                  'dtype': 'int16-le', 'shape': [old.T, old.D], 'layers': old.LAYERS,
                  'refusals': 0, 'items': rows, 'seconds': time.monotonic() - started}
        old.private_write(output / 'complete.json', old.json_bytes(result))
        return {'category_chunks': len(rows), 'seconds': result['seconds']}
