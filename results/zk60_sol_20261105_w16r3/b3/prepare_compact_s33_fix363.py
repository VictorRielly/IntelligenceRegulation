#!/usr/bin/env python3
"""Preserve336and add its explicit test run to S33's built registry census."""
import datetime
import json
from pathlib import Path

from d78_public_transcript186 import require
from run_compact_batch329 import HERE, sha, write_new

FILE = "hashline/src/private_block/s33_tests.rs"
MARKER = "    built.extend(super::token_io::registered_token_runs().iter().map(|(p, _)| p.to_string()));"
ADDITION = "\n    // Cover the existing cfg(test) compact identity through the same typed census as S24/S25.\n    built.extend(super::s24_tests::explicit_test_token_runs336().into_iter().map(|(p,_)|p.to_string()));"


def main():
    parent_path = HERE / "SOURCE-d78-336.json"
    parent = json.loads(parent_path.read_text())
    root = HERE / parent["source_root"]
    output, manifest_path = HERE / "source-d78-363", HERE / "SOURCE-d78-363.json"
    require(not output.exists() and not manifest_path.exists(), "new S33 candidate paths exist")
    require(len(parent["files"]) == 341, "exact S33 parent source inventory")
    for name, expected in parent["files"].items():
        path = root / name
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected["bytes"] and sha(path) == expected["sha256"], "S33 parent input changed: " + name)
    original = (root / FILE).read_text()
    require(original.count(MARKER) == 1, "unique S33 built token-run insertion")
    changed = original.replace(MARKER, MARKER + ADDITION, 1)
    require(changed.replace(ADDITION, "", 1) == original, "only the S33 census addition may change")
    for name in parent["files"]:
        path = output / name
        path.parent.mkdir(parents=True, exist_ok=True)
        raw = changed.encode() if name == FILE else (root / name).read_bytes()
        with path.open("xb") as stream:
            stream.write(raw)
    result = {"utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), "kind": "UNBUILT_TEST_ONLY_COMPACT_S33_CENSUS_CORRECTION",
              "source_root": output.name, "parent": parent_path.name, "parent_sha256": sha(parent_path), "commit": parent["commit"],
              "files": {name: {"bytes": (output / name).stat().st_size, "sha256": sha(output / name)} for name in parent["files"]},
              "changed_files_relative_to_parent": [FILE], "test_profile": parent["test_profile"],
              "production_profile_array_unchanged": True, "raw_registry_scanner_unchanged": True,
              "registry_equality_and_ascii_refusals_unchanged": True, "native_compilation_or_test_executed": False,
              "generator": {Path(__file__).name: sha(Path(__file__))},
              "scope": "Preparation only. Source336nativeCPU/MetalbuildandS24H4/S25W2/W7passed,butitsfullsuiteobservedS33premisetestfailure. Newtest-onlycompactrunliteralinrun.rsisraw-scannedalongside106olderIDs;S33builtliststillenumeratesonlyproduction/test-shapeprovidersandmissestheoneexplicitcfgtesttokenrun. AddtheexistingtypedS24/S25explicit_test_token_runs336provider toS33builtprofiles. Rawprofile_literals/registry_profiles,exactbuilt-vs-sourceassert,ASCII/noNULchecks,alllength-separatorlemmasandproductionregistriesremainbyte-identical. Onlys33_tests.rschanges;no newtestname/profile/waiverorproductionbehavior. Parent336andalllive349/347inputs/evidenceimmutable. FreshnativeCPU/Metal/focusedS33andfullregression/same-binaryproof/replayvalidationstillrequired;no runtime/privacy/checkpoint/trained8B/formal/freezeclaim."}
    write_new(manifest_path, result)
    print(json.dumps({"status": result["kind"], "source_files": len(result["files"]), "changed_files": [FILE], "new_host_requests": 0}))


if __name__ == "__main__":
    main()
