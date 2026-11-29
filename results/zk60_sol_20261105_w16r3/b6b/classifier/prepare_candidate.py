"""Assemble the tested W16B6B source and gate overlays in a new work directory."""

import argparse
from pathlib import Path
import subprocess

from overlay import NATIVE, REPO, prepare


TRANSPORT = REPO / "results/zk60_astra_20261026/app_small_receipt_20261129/classifier_transport.patch"
GATES = REPO / "results/zk60_agy_audit_20261129/combined_w16b6b_security_gates.patch"


def assemble(work):
    work = work.resolve()
    work.mkdir(mode=0o700)
    # Several existing source-census tests resolve zkp-core from this
    # sibling path. Use the exact same source as the Cargo dependency.
    (work / "zkp-core").symlink_to(NATIVE / "zkp-core", target_is_directory=True)
    hashline = work / "hashline"
    prepare(hashline)
    for overlay in (TRANSPORT, GATES):
        subprocess.run(["git", "apply", "--check", str(overlay)], cwd=hashline, check=True)
        subprocess.run(["git", "apply", str(overlay)], cwd=hashline, check=True)
    return hashline


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path, help="new parent directory for hashline and its test fixture link")
    print(assemble(ap.parse_args().work))
