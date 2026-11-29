"""Independent public profile inputs for the native guest and the size audit."""

import argparse
from dataclasses import asdict, dataclass
from hashlib import sha256
import json
from pathlib import Path
import tarfile

STEM = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6b-dev-only/"
# Approved in RECOVERY_COORDINATION.md on 2026-11-29 at 19:02:04 UTC.
REVISION2_WORDS = (
    "whole-run-floor-97-bits-60-openings-column-plus-logup-derived-plus-pcs-field-and-sumcheck-"
    "plus-one-b6b-attached-tower-per-block-delta-half-bound-with-27-boundary-openings-"
    "at-the-unique-decoding-radius-d59"
)


@dataclass(frozen=True)
class Candidate:
    profile: str
    flag: str
    w2_depth: int
    w2_queries: int
    parameter_line: str | None = None


FROZEN = Candidate(STEM + "1", "--dev-w16b6b-public-content-only", 20, 120)


def validate_revision(value):
    if (value.profile != STEM + "2" or
            value.flag != "--dev-w16b6b-v2-public-content-only" or
            not isinstance(value.parameter_line, str) or
            not 15 < value.w2_depth <= 21 or not 0 < value.w2_queries <= 280):
        raise ValueError("expected independently supplied /2 profile, selector, parameter text and W2 geometry")
    clauses = [c for c in value.parameter_line.split("/") if c.startswith("whole-run-floor-")]
    if clauses != [REVISION2_WORDS] or value.profile not in value.parameter_line:
        raise ValueError("profile description differs from the approved /2 identity or whole-run clause")
    return value


def read_candidate(path):
    if path is None:
        return FROZEN
    return validate_revision(Candidate(**json.loads(Path(path).read_bytes())))


def revision_for_fixture(archive, w2_depth, w2_queries):
    # Only the registered profile and the reviewed allowance clause change in
    # this fixture's parameter text. The remaining bytes come from the frozen
    # canonical statement, independently of either newly built executable.
    with tarfile.open(archive, "r:") as packet:
        with packet.extractfile("statement/statement.json") as member:
            statement_bytes = member.read()
    old = json.loads((Path(__file__).with_name("TRAINED_RESULT.json")).read_bytes())
    if sha256(statement_bytes).hexdigest() != old["statement_sha256"]:
        raise ValueError("frozen public statement digest")
    parts = json.loads(statement_bytes)["parameter_line"].split("/")
    indices = [i for i, part in enumerate(parts) if part.startswith("whole-run-floor-")]
    if len(indices) != 1 or "/".join(parts).count(FROZEN.profile) != 1:
        raise ValueError("expected one frozen allowance clause and one profile identity")
    parts[indices[0]] = REVISION2_WORDS
    profile = STEM + "2"
    line = "/".join(parts).replace(FROZEN.profile, profile)
    return validate_revision(Candidate(profile, "--dev-w16b6b-v2-public-content-only", w2_depth, w2_queries, line))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Derive the trained fixture spec using the selected W2 geometry.")
    parser.add_argument("frozen_archive", type=Path)
    parser.add_argument("--w2-depth", type=int, required=True)
    parser.add_argument("--w2-queries", type=int, required=True)
    args = parser.parse_args()
    spec = revision_for_fixture(args.frozen_archive, args.w2_depth, args.w2_queries)
    print(json.dumps(asdict(spec), indent=2))
