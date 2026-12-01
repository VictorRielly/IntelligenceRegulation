"""Scope exact306test profile in both Python block/token metadata registries.

Explicit fixture support only,not a production registration or extension of
earlier198/230qualification. Both dictionaries restore on every exit. The
adapter is single-consumer;no concurrent registry users may run in this scope.
"""
import copy
from contextlib import contextmanager

from d78_compact_profile309 import public_compact_fixture, BLOCK, PROFILE
from d78_token_bindings198 import REGISTERED
from d78_public_transcript186 import require


@contextmanager
def compact_token_fixture():
    require(PROFILE not in REGISTERED and len(REGISTERED) == 2, "compact token adapter baseline registry")
    baseline = copy.deepcopy(REGISTERED)
    with public_compact_fixture():
        REGISTERED[PROFILE] = {"block_profile": BLOCK, "tokens": 32, "width": 384, "hidden": 3584,
                               "q_heads": 16, "kv_heads": 8, "head_dim": 64}
        try:
            yield
        finally:
            REGISTERED.clear()
            REGISTERED.update(baseline)
