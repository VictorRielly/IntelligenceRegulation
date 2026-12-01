"""Authenticate a D78 capture's files, pinned sources, arrays and receipt SHA.

Revision197 keeps model/calibration composition for the typed token binding
checker198; a token-run calibration hash is not the raw model identity.

This is an envelope component. It does not verify transcript challenges,
Merkle/PCS openings, public-table provenance, rank or privacy. The trusted
source manifest digest and expected profile/block count come from the caller,
never from the capture being checked.
"""
import argparse
from collections.abc import Sequence
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import struct

from d78_capture_program159 import P, field

SCHEMA = "hashline-native-capture/1-w16r3-token-run"
MAX_FILE = 256 << 20
MAX_JSON = 32 << 20
MAX_JSON_TOTAL = 24 << 20
MAX_RECEIPT = 64 << 20
MAX_TOTAL = 384 << 20


class InvalidEnvelope(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise InvalidEnvelope(message)


def uint(value, limit, label):
    need(type(value) is int and 0 <= value <= limit, label)
    return value


def digest(value):
    need(type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value), "SHA-256 encoding")
    return value


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "duplicate JSON key: " + key)
            result[key] = value
        return result

    def constant(value):
        raise InvalidEnvelope("nonfinite JSON constant: " + value)

    need(len(raw) <= MAX_JSON, "JSON size limit")
    try:
        return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)
    except (UnicodeError, json.JSONDecodeError, RecursionError) as error:
        raise InvalidEnvelope("invalid JSON") from error


def relative_name(name):
    need(type(name) is str and name and "\\" not in name and "\x00" not in name, "file name")
    path = PurePosixPath(name)
    need(not path.is_absolute() and all(p not in ("", ".", "..") for p in name.split("/")), "unsafe relative path")
    need(str(path) == name, "noncanonical file path")
    return path.parts


def read_regular(root, name, limit=MAX_FILE):
    """Open every relative component without following symlinks (openat)."""
    parts = relative_name(name)
    directory_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open(root, directory_flags)
    try:
        for part in parts[:-1]:
            child = os.open(part, directory_flags, dir_fd=fd)
            os.close(fd)
            fd = child
        item = os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=fd)
        try:
            before = os.fstat(item)
            need(stat.S_ISREG(before.st_mode), "nonregular file: " + name)
            need(before.st_size <= limit, "file size limit: " + name)
            chunks, total = [], 0
            while True:
                chunk = os.read(item, min(1 << 20, limit + 1 - total))
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
                need(total <= limit, "file grew past size limit: " + name)
            after = os.fstat(item)
            need((before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
                 (after.st_size, after.st_mtime_ns, after.st_ctime_ns), "file changed during read: " + name)
            need(total == before.st_size, "short file read: " + name)
            return b"".join(chunks)
        finally:
            os.close(item)
    except OSError as error:
        raise InvalidEnvelope("unsafe or unreadable file: " + name) from error
    finally:
        os.close(fd)


def rust_strings(text, name):
    start = text.index("const " + name + ":")
    start = text.index("=", start) + 1
    end = text.index("\n];", start)
    body = re.sub(r"//[^\n]*", "", text[start:end])
    return re.findall(r'"([^"\\]*)"', body)


class TrustedSource:
    def __init__(self, manifest, expected_sha):
        manifest = Path(manifest).absolute()
        raw = read_regular(manifest.parent, manifest.name, MAX_JSON)
        need(sha(raw) == digest(expected_sha), "trusted source manifest digest")
        doc = strict_json(raw)
        need(type(doc["files"]) is dict and len(doc["files"]) == 341, "trusted native source census")
        relative_name(doc["source_root"])
        self.root = manifest.parent / doc["source_root"]
        self.files = doc["files"]
        writer = None
        for name, pin in self.files.items():
            raw = read_regular(self.root, name)
            need(len(raw) == uint(pin["bytes"], MAX_FILE, "source length") and sha(raw) == digest(pin["sha256"]), "native source pin: " + name)
            if name == "hashline/src/private_block/run_capture.rs":
                writer = raw.decode("utf-8")
        need(writer is not None and SCHEMA in writer, "trusted D78 writer")
        own, shared = rust_strings(writer, "OWN_SOURCE_FILES"), rust_strings(writer, "SHARED_SOURCE_FILES")
        need(len(own) == 46 and len(shared) == 31 and len(set(own + shared)) == 77, "native capture source-list census")
        self.pins = []
        for name in own + shared:
            if name.startswith("../zkp-core/"):
                source_name = name[3:]
            else:
                relative_name(name)
                source_name = "hashline/" + name
            need(source_name in self.files, "capture source absent from trusted manifest")
            self.pins.append({"file": name, "sha256": self.files[source_name]["sha256"]})
        self.allowed_keys = set(rust_strings(writer, "ALLOWED_KEYS"))
        need(len(self.allowed_keys) > 150, "trusted capture key census")
        self.manifest_sha = expected_sha


class FieldArray(Sequence):
    def __init__(self, raw, element):
        self.raw, self.element = raw, element
        self.width = 8 if element == "fp" else 16

    def __len__(self):
        return len(self.raw) // self.width

    def __getitem__(self, index):
        if isinstance(index, slice):
            return [self[i] for i in range(*index.indices(len(self))) ]
        if index < 0:
            index += len(self)
        if not 0 <= index < len(self):
            raise IndexError(index)
        pair = struct.unpack_from("<Q" if self.element == "fp" else "<QQ", self.raw, index * self.width)
        return pair[0] if self.element == "fp" else pair


class Arrays:
    def __init__(self, blob):
        self.blob = blob
        self.intervals = {}
        self.locations = {}
        self.references = 0

    def resolve(self, reference, element=None):
        need(type(reference) is dict and set(reference) == {"array", "elem", "len", "offset", "bytes"}, "array reference grammar")
        kind = reference["elem"]
        need(kind in ("fp", "fp2") and (element is None or kind == element), "array element type")
        count = uint(reference["len"], MAX_FILE // 8, "array count")
        need(count >= 256, "stored array below native threshold")
        offset = uint(reference["offset"], len(self.blob), "array offset")
        length = uint(reference["bytes"], len(self.blob), "array byte length")
        need(length == count * (8 if kind == "fp" else 16), "array element/byte length")
        need(offset % 8 == 0 and offset + length <= len(self.blob), "array bounds/alignment")
        expected = digest(reference["array"])
        interval = (offset, offset + length)
        if interval not in self.intervals:
            raw = memoryview(self.blob)[offset:offset+length]
            need(sha(raw) == expected, "array content digest")
            need(all(v[0] < P for v in struct.iter_unpack("<Q", raw)), "noncanonical stored field")
            need(expected not in self.locations or self.locations[expected] == interval, "stored content was not deduplicated")
            self.intervals[interval] = expected
            self.locations[expected] = interval
        need(self.intervals[interval] == expected, "array interval digest disagreement")
        self.references += 1
        return FieldArray(memoryview(self.blob)[offset:offset+length], kind)

    def finish(self):
        end = 0
        for first, last in sorted(self.intervals):
            need(first == end, "overlapping arrays or unreferenced side-store bytes")
            end = last
        need(end == len(self.blob), "unreferenced side-store suffix")

    def public(self, table):
        count = uint(table["len"], 1 << 20, "public table count")
        expected = digest(table["sha256"])
        values = table["values"]
        if type(values) is dict:
            result = self.resolve(values, "fp2")
            need(len(result) == count and values["array"] == expected, "public table/store length or digest")
            return result
        need(type(values) is list and len(values) == count, "inline public table length")
        result = [field(v) for v in values]
        computed = hashlib.sha256()
        for value in result:
            computed.update(struct.pack("<QQ", *value))
        need(computed.hexdigest() == expected, "inline public table digest")
        return result


def inspect_document(doc, source, arrays):
    pending = [(doc, 0)]
    nodes = 0
    while pending:
        value, depth = pending.pop()
        nodes += 1
        need(nodes <= 2_000_000 and depth < 80, "capture object limits")
        if type(value) is dict:
            need(set(value) <= source.allowed_keys, "undeclared public capture key")
            if "array" in value:
                arrays.resolve(value)
            else:
                pending.extend((v, depth+1) for v in value.values())
        elif type(value) is list:
            pending.extend((v, depth+1) for v in value)


@dataclass
class Envelope:
    run: dict
    stages: list
    manifest: dict
    arrays: Arrays
    source: TrustedSource
    public_statement: dict

    def report(self):
        return {"status": "AUTHENTICATED_CAPTURE_ENVELOPE_ONLY", "schema": SCHEMA,
                "profile": self.manifest["profile"], "blocks": self.manifest["blocks"],
                "stages": len(self.stages), "source_manifest_sha256": self.source.manifest_sha,
                "source_pins": len(self.source.pins), "distinct_arrays": len(self.arrays.intervals),
                "array_bytes": len(self.arrays.blob), "receipt_sha256_checked": True,
                "pending": ["BLAKE3 saved-statement hashes", "typed token calibration/model composition", "independent transcript and public-table derivation",
                            "joint PCS/M/Merkle openings", "nonlinear/rank/privacy gates"],
                "proof_or_privacy_acceptance": False}


def load_capture(directory, *, source_manifest, source_sha256, profile, blocks, receipt_directory=None):
    directory = Path(directory).absolute()
    need(type(profile) is str and profile, "expected profile")
    uint(blocks, 32, "expected block count")
    need(blocks > 0, "empty token run")
    source = TrustedSource(source_manifest, source_sha256)
    manifest = strict_json(read_regular(directory, "manifest.json", MAX_JSON))
    need(manifest["schema"] == SCHEMA and manifest["kind"] == "zk60-run-capture-manifest", "capture manifest schema/kind")
    need(manifest["profile"] == profile and type(manifest["blocks"]) is int and manifest["blocks"] == blocks, "expected capture profile/blocks")
    need(type(manifest["proved_on_gpu"]) is bool, "GPU provenance type")
    need(manifest["source_pins"] == source.pins, "ordered native source pins differ from trusted source")
    stage_names = [f"stage-{k:02}.json" for k in range(blocks+2)]
    base_names = ["run.json", *stage_names, "arrays.bin"]
    names = [entry["file"] for entry in manifest["files"]]
    segment_names = [f"segments/segment-{k:02}.bin" for k in range(blocks+2)]
    need(names in [base_names+["README.md"], base_names+segment_names+["README.md"]], "capture file set/order")
    total, json_total, contents = 0, 0, {}
    for entry in manifest["files"]:
        need(type(entry) is dict and set(entry) == {"file", "bytes", "sha256"}, "manifest file grammar")
        name = entry["file"]
        size = uint(entry["bytes"], MAX_FILE, "manifest file length")
        total += size
        need(total <= MAX_TOTAL, "capture size limit")
        if name.endswith(".json"):
            json_total += size
            need(json_total <= MAX_JSON_TOTAL, "aggregate JSON size limit")
        raw = read_regular(directory, name, MAX_JSON if name.endswith(".json") else MAX_FILE)
        need(len(raw) == size and sha(raw) == digest(entry["sha256"]), "capture file length/digest: " + name)
        if name.endswith(".json") or name == "arrays.bin":
            contents[name] = raw
    need(uint(manifest["total_bytes"], MAX_TOTAL, "manifest total") == total, "manifest total differs")
    found = set()
    for root, dirs, files in os.walk(directory, followlinks=False):
        need(len(found) + len(dirs) + len(files) < 256, "capture directory size")
        for name in dirs:
            p = Path(root)/name
            need(not p.is_symlink() and p.relative_to(directory).as_posix() == "segments", "unexpected capture subdirectory")
        for name in files:
            p = Path(root)/name
            need(not p.is_symlink(), "capture symlink")
            found.add(p.relative_to(directory).as_posix())
    need(found == set(names) | {"manifest.json"}, "unpinned capture file")
    arrays = Arrays(contents.pop("arrays.bin"))
    run = strict_json(contents.pop("run.json"))
    stages = [strict_json(contents.pop(name)) for name in stage_names]
    for doc in [run, *stages]:
        inspect_document(doc, source, arrays)
        need(doc["schema"] == SCHEMA and type(doc["blocks"]) is int and doc["blocks"] == blocks, "document schema/blocks")
        need(type(doc["stages"]) is int and doc["stages"] == blocks+2, "document stage count")
    arrays.finish()
    need(run["profile"] == profile and run["source_commit"] == manifest["source_commit"], "run/manifest identity")
    need(run["field_modulus"] == P and run["extension_nonresidue"] == 7, "field identity")
    need(run["array_store"] is True and run["public_tables_included"] is True, "complete stored public tables required")
    need(run["fully_verified"] is True and run["privacy_review_complete"] is False, "native capture outcome flags")
    receipts = Path(receipt_directory).absolute() if receipt_directory is not None else directory.parent
    public = strict_json(read_regular(receipts, "public_statement.json", MAX_JSON))
    need(public["schema"] == "hashline-public-saved-d78-token/1" and public["profile"] == profile, "saved public statement identity")
    need(len(public["segment_bytes"]) == len(stages) == len(public["segment_blake3"]), "saved receipt segment census")
    for k, stage in enumerate(stages):
        need(type(stage["stage"]) is int and stage["stage"] == k, "stage order")
        need(stage["stage_kind"] == ("IN" if k == 0 else "OUT" if k == blocks+1 else "BLOCK"), "stage kind")
        size = uint(stage["segment_bytes"], MAX_RECEIPT, "receipt segment length")
        need(type(public["segment_bytes"][k]) is int and public["segment_bytes"][k] == size, "saved/public segment length")
        digest(public["segment_blake3"][k])  # Syntax only; reported pending.
        raw = read_regular(receipts, f"segment_{k:03}.bin", MAX_RECEIPT)
        need(len(raw) == size and sha(raw) == digest(stage["segment_sha256"]), "accepted capture/serialized receipt SHA")
        if segment_names[0] in names:
            need(raw == read_regular(directory, segment_names[k], MAX_RECEIPT), "two serialized receipt copies differ")
    for key, public_key in [("run_binding", "binding"), ("context", "context")]:
        value = run[key]
        need(type(value) is list and len(value) == 32 and all(type(x) is int and 0 <= x <= 255 for x in value), "public digest bytes")
        need(bytes(value).hex() == public[public_key], "saved statement/capture " + key)
    calibration = run["calibration"]
    need(type(calibration) is list and len(calibration) == 32 and all(type(x) is int and 0 <= x <= 255 for x in calibration), "calibration digest bytes")
    need(run["parameter_line"] == public["parameter_line"], "saved statement/capture parameter line")
    return Envelope(run, stages, manifest, arrays, source, public)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--trusted-source-manifest", required=True, type=Path)
    parser.add_argument("--trusted-source-sha256", required=True)
    parser.add_argument("--profile", required=True)
    parser.add_argument("--blocks", type=int, required=True)
    args = parser.parse_args()
    envelope = load_capture(args.directory, source_manifest=args.trusted_source_manifest,
                            source_sha256=args.trusted_source_sha256, profile=args.profile, blocks=args.blocks)
    print(json.dumps(envelope.report(), indent=2))


if __name__ == "__main__":
    main()
