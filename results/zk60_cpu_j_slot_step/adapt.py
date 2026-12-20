"""Reuse the pinned Rust helpers and replay the duplicate-claim control."""

import argparse
from pathlib import Path


def expose(root):
    helpers = {
        "slot_step.rs": ("entry_checks", "definition_draws"),
        "accumulator.rs": ("claim_point", "build_claim", "push_claim", "append_functionals"),
    }
    for name, functions in helpers.items():
        path = root / name
        source = path.read_text()
        for function in functions:
            old = f"\nfn {function}"
            if source.count(old) != 1:
                raise ValueError(f"missing or repeated helper {function} in {path}")
            source = source.replace(old, f"\npub(crate) fn {function}")
        path.write_text(source)


def duplicate(root):
    path = root / "routed_step.rs"
    source = path.read_text()
    start = "                records.push((chosen, item));"
    if source.count(start) != 1:
        raise ValueError("expected a single record insertion")
    duplicate_claim = """                let ordinary = build_claim(
                    table, schedule.endpoint_log, &item.point, data_coefficient, mask, value,
                );
                push_claim(claims, table.commitment, ordinary);
"""
    path.write_text(source.replace(start, duplicate_claim + start))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("expose", "duplicate"))
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    {"expose": expose, "duplicate": duplicate}[args.mode](args.root)
