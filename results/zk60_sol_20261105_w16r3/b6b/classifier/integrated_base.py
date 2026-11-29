"""Materialize a detached copy of a hash-pinned, integrated W16B6B /1 input."""

from hashlib import file_digest
import json
from pathlib import Path
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from overlay import HERE, REPO


NATIVE_REL = Path("ops/zkp-mvp/gpu-metal")
CRATES = ("hashline", "wide", "multiproof", "zkp-core", "private-block-kernel", "private-block-kernel-shaped")
MANIFEST_PATH = (HERE / "W16B6B_V1_INTEGRATION.json").relative_to(REPO).as_posix()


def fixed_revision(value):
    if re.fullmatch(r"[a-f0-9]{40}", value) is None:
        raise ValueError("the integrated /1 base must be an immutable full commit ID")
    return value


def git(*args, stdout=subprocess.PIPE):
    return subprocess.run(["git", "-C", str(REPO), *args], stdout=stdout, check=True).stdout


def sha(path):
    with path.open("rb") as handle:
        return file_digest(handle, "sha256").hexdigest()


def materialize(work, revision):
    revision = fixed_revision(revision)
    if git("rev-parse", "--verify", f"{revision}^{{commit}}").decode().strip() != revision:
        raise ValueError("the requested revision is not itself a commit")
    manifest = json.loads(git("show", f"{revision}:{MANIFEST_PATH}"))
    v1_base = fixed_revision(manifest["integration_base_commit"])
    if not manifest["run_profile"].endswith("-w16b6b-dev-only/1"):
        raise ValueError("the integrated input must be W16B6B /1")
    changed = git("diff", "--name-only", "-z", v1_base, revision, "--", NATIVE_REL.as_posix())
    changed = set(changed.decode().split("\0")) - {""}
    digests = manifest["patched_source_digests"]
    if not digests or changed != set(digests):
        raise ValueError("the integration manifest must cover exactly the native files changed at /1")

    work = Path(work).absolute()
    with TemporaryDirectory(prefix="integrated-v1-", dir=work.parent) as tmp:
        scratch = Path(tmp)
        archive = scratch / "source.tar"
        with archive.open("wb") as handle:
            git("archive", revision, "--", *[(NATIVE_REL / name).as_posix() for name in CRATES], stdout=handle)
        with tarfile.open(archive) as handle:
            handle.extractall(scratch, filter="data")
        for path, expected in digests.items():
            relative = Path(path)
            if relative.is_absolute() or ".." in relative.parts or sha(scratch / relative) != expected:
                raise ValueError(f"integrated /1 source differs from the manifest at {path}")

        native = scratch / NATIVE_REL
        work.mkdir(mode=0o700)
        for name in CRATES:
            (native / name).rename(work / name)
    return work / "hashline"
