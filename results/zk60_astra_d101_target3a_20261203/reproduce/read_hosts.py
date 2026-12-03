"""Validate and group host output and process-VM counters on their native Mach timebase."""
from collections import Counter
import json
from pathlib import Path
import re

HOST_FIELDS = ("encoded_prefill_ns", "encoded_copy_ns", "merkle_prefill_ns", "merkle_copy_ns",
               "encoded_zero_words", "merkle_zero_digests", "session_wait_ns", "session_hold_ns")
VM_FIELDS = tuple(prefix + "_" + name for prefix in ("pre", "wait", "hold") for name in ("faults", "pageins", "cow"))
MARKER = re.compile(r"\bD101_T3A_(HOST|VM) (rows=\d+ domain=\d+ host_at=\d+\.\d+(?: [a-z0-9_]+=\d+)+)")


def load_counters(logs, variant):
    parts = {"HOST": {}, "VM": {}}
    for path in logs:
        with path.open(errors="replace") as source:
            for line in source:
                if "D101_T3A_" not in line:
                    continue
                m = MARKER.search(line)
                if not m:
                    raise ValueError("Malformed T3a host observer emission")
                label = m[1]
                values = dict(field.split("=", 1) for field in m[2].split())
                key = (values.pop("host_at"), int(values.pop("rows")))
                domain = int(values.pop("domain"))
                assert domain == 2**21 and key[1] in (36, 42)
                if label == "HOST":
                    geometry = tuple(int(values.pop(k)) for k in ("base_rows", "extra_rows", "extra_prefix", "width", "pads"))
                    expected = {36: (36, 0, 0), 42: (40, 2, 15)}[key[1]]
                    assert geometry == (*expected, 2**20, 275)
                fields = HOST_FIELDS if label == "HOST" else VM_FIELDS
                values = {k.removeprefix("t3a_src_"): int(v) for k, v in values.items()}
                assert set(values) == set(fields)
                if label == "HOST":
                    rows = key[1]
                    assert values["encoded_zero_words"] == (rows if variant == "parent" else rows % 16) * domain
                    assert values["merkle_zero_digests"] == (2 * domain - 1 if variant == "parent" else 0)
                    assert all(values[k] > 0 for k in ("encoded_copy_ns", "merkle_copy_ns", "session_hold_ns"))
                # Some native wrappers mirror stderr into another log file.
                prior = parts[label].setdefault(key, values)
                if prior != values:
                    raise ValueError("Conflicting counters for the same native timestamp and geometry")
    assert parts["HOST"].keys() == parts["VM"].keys()
    return sorted((float(at), rows, {**v, **parts["VM"][(at, rows)]}) for (at, rows), v in parts["HOST"].items())


def total(counters, begin, end, blocks):
    included = [(rows, values) for at, rows, values in counters if begin <= at <= end]
    geometries = Counter(rows for rows, values in included)
    if geometries != Counter({36: blocks, 42: blocks}):
        raise ValueError(f"Expected {blocks} A/H pairs, saw {dict(geometries)}")
    return dict(a=geometries[36], h=geometries[42],
                **{field: sum(values[field] for rows, values in included) for field in (*HOST_FIELDS, *VM_FIELDS)})


def serial_observers(run, profile, variant):
    if profile == "J31":
        logs = [run / "serial.log"]
        events = json.loads((run / "serial.events.json").read_bytes())
        windows = []
        for i in range(4):
            e = {x["event"]: x for x in events if x.get("request") == i}
            windows.append((e["prove_begin"]["host_s"], e["prove_end"]["host_s"]))
    else:
        root = run / "instrumented"
        logs = [*root.glob("prove.log*"), *root.glob("pass-*/prove.log")]
        windows = [(e["start"], e["end"]) for e in json.loads((root / "prove.json").read_bytes())]
    all_rows = load_counters(logs, variant)
    blocks = {"J": 26, "J31": 32, "W16R2": 0}[profile]
    assert len(windows) == 4 and len(all_rows) == 2 * blocks * len(windows)
    return [total(all_rows, a, b, blocks) for a, b in windows]


def stream_observers(run, variant):
    events = json.loads((run / "stream.events.json").read_bytes())
    all_rows = load_counters([run / "stream.log"], variant)
    assert len(all_rows) == 2 * 32 * 8
    result = {}
    for name, requests in (("warm", 2), ("steady", 6)):
        wave, = [e for e in events if e["event"] == "wave_end" and e["wave"] == name]
        result[name] = total(all_rows, wave["start_host_s"], wave["last_proof_host_s"], requests * 32)
    return result
