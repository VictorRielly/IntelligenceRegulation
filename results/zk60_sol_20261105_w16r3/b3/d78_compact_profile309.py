"""Explicit in-process adapter for one frozen native test-only geometry.

The qualified230source is unchanged. Within this context only, its profile
table gains the exact cfg(test)ragged entry from188/306. This does not extend
earlier230qualification or register a production profile. Restore on all exits;
no concurrent consumers of the profile table are supported in this adapter.
"""
from contextlib import contextmanager

from d78_block_geometry230 import PROFILES
from d78_public_transcript186 import require

BLOCK = "hashline-zk-mr1/test-b3-ragged-t32-f3584-w16r3/1"
PROFILE = "hashline-zk-mr1/test-private-token-io-b3-ragged-t32-f3584-three-groups-development-only/1"
GEOMETRY = ("B3_TEST_RAGGED_T32_F3584", 32, 384, 3584, 16, 8, 64)


@contextmanager
def public_compact_fixture():
    require(BLOCK not in PROFILES and len(PROFILES) == 3, "compact fixture adapter baseline profile table")
    original = dict(PROFILES)
    PROFILES[BLOCK] = GEOMETRY
    try:
        yield
    finally:
        PROFILES.clear()
        PROFILES.update(original)
