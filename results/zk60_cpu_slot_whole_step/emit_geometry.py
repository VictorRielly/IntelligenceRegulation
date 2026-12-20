"""Add length evidence to the pinned layout capture and emit kernel checks."""

import argparse
import json
from pathlib import Path


def add_geometry(source):
    table_walk = "            for tab in def.tabs {"
    assert source.count(table_walk) == 1
    source = source.replace(table_walk, """            let (main, extension, degree) = sh.slots()[slot];
            writeln!(geometry, "SLOT {slot} {main} {extension} {degree} {}", sh.slot_terms()[slot]).unwrap();
            for table in &def.tabs {
                match table {
                    Tab::Eq { start, point } => writeln!(geometry, "EQ {start} {}", point.len()).unwrap(),
                    Tab::Pub(values) => writeln!(geometry, "PUBLIC {}", values.len()).unwrap(),
                    Tab::Priv(_) => writeln!(geometry, "PRIVATE").unwrap(),
                }
            }
"""+table_walk)
    data = "        let mut plain = String::new();"
    assert source.count(data) == 1
    source = source.replace(data, data+"""\n        let mut geometry = String::new();
        writeln!(geometry, "ROW_LOGS {} {}", sh.log_cols, sh.endpoint_log_n).unwrap();
""")
    output = '        std::fs::write(output.join(format!("layer-{layer:02}.txt")), plain).unwrap();'
    assert source.count(output) == 1
    source = source.replace(output, output+"""\n        std::fs::write(output.join(format!("layer-{layer:02}.geometry")), geometry).unwrap();
""")
    return source


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def lean_ref(ref):
    match ref:
        case {"table": int(i)} if i >= 0:
            return f".tab {i}"
        case {"node": int(i)} if i >= 0:
            return f".node {i}"
        case _:
            raise ValueError(f"unexpected reference {ref}")


def read_geometry(root, layer):
    prefix = root / f"layer-{layer:02}"
    geometry = []
    for line in prefix.with_suffix(".geometry").read_text().splitlines():
        match line.split():
            case ["ROW_LOGS", columns, endpoint]:
                assert (int(columns), int(endpoint)) == (14, 12)
            case ["SLOT", slot, main, extension, degree, terms]:
                assert int(slot) == len(geometry)
                geometry.append((main, extension, degree, int(terms), []))
            case ["EQ", start, count]:
                geometry[-1][4].append(f".eq {int(start)} {int(count)}")
            case ["PUBLIC", count]:
                geometry[-1][4].append(f".publicTable {int(count)}")
            case ["PRIVATE"]:
                geometry[-1][4].append(".privateTable")
            case other:
                raise ValueError(f"invalid geometry row {other}")

    hosts, private = [], []
    for line in prefix.with_suffix(".txt").read_text().splitlines():
        match line.split():
            case ["SLOT", slot]:
                assert int(slot) == len(hosts)
                hosts.append([])
                private.append([])
            case ["HOST", index, _]:
                hosts[-1].append(int(index))
            case ["TAB", "priv", cm, log, mask, round_index, slices, coords]:
                offsets = [int(s.split(":")[0]) for s in slices.split(";")]
                points = ["none" if c.startswith("f") else f"some {int(c[1:])}" for c in coords.split(";")]
                assert int(cm) in range(4)
                endpoint = "true" if int(cm) in (2, 3) else "false"
                private[-1].append(
                    f"⟨{endpoint}, {lean_list(offsets)}, {int(log)}, {lean_list(points)}, {int(mask)}, {int(round_index)}⟩")
    graphs = json.loads(prefix.with_suffix(".json").read_text())["slots"]
    assert len(graphs) == len(geometry) == len(hosts) == 23
    for i, (g, h, claims, graph) in enumerate(zip(geometry, hosts, private, graphs, strict=True)):
        main, extension, degree, terminals, tables = g
        assert i == graph["slot"]
        assert int(main) == graph["main_rounds"]
        assert int(extension) == graph["extension_rounds"]
        assert int(degree) == graph["declared_degree"]
        assert [t["id"] for t in graph["tables"]] == list(range(len(tables)))
        assert terminals == tables.count(".privateTable")
        refs = []
        for node in graph["nodes"]:
            assert node["id"] == len(refs)
            if node["body"] == "affine":
                refs.append(lean_list(lean_ref({"table": t["table"]}) for t in node["terms"]))
            elif node["body"] == "sum":
                refs.append(lean_list(lean_ref(f) for term in node["subterms"] for f in term["factors"]))
            else:
                raise ValueError(f"unknown node body {node['body']}")
        terms = [
            lean_list([*(lean_ref({"table": t}) for t in term["wrapper"]),
                       *(lean_ref(f) for f in term["inner"])])
            for term in graph["terms"]
        ]
        name = f"layer_{layer}_slot_{i}"
        print(f"def {name} : Geometry :=\n  ⟨{main}, {extension}, {degree}, {lean_list(tables)}, {lean_list(h)},")
        print(f"    {lean_list(refs)}, {lean_list(terms)}⟩")
        print(f"theorem {name}_valid : {name}.valid {i} := by decide +kernel")
        print(f"#print axioms {name}_valid\n")
        print(f"def {name}_claims : List ClaimExtent := {lean_list(claims)}")
        print(f"theorem {name}_acc : AccBounds {name} {name}_claims 14 12 := by decide +kernel")
        print(f"#print axioms {name}_acc")
        kind = {"Private": "priv", "Host": "host", "Standalone": "standalone"}[graph["kind"]]
        print(f"theorem {name}_kind : ZK60.ProtocolClassify.shdP_slotKind {i} = .{kind} := by decide +kernel")
        print(f"#print axioms {name}_kind")
        print(f"theorem {name}_shape : (ZK60.Exec.Block.W16R2.shieldSlots.getD {i} (0, 0, 0)) = "
              f"({name}.main, {name}.extension, {name}.degree) := by decide +kernel")
        print(f"#print axioms {name}_shape")
        print(f"theorem {name}_terms : ZK60.Exec.Block.W16R2.shieldTerms.getD {i} 0 = privateCount {name} := by decide +kernel")
        print(f"#print axioms {name}_terms\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    args = parser.add_mutually_exclusive_group(required=True)
    args.add_argument("--extend-capture", type=Path)
    args.add_argument("--emit", type=Path)
    options = parser.parse_args()
    if options.extend_capture:
        print(add_geometry(options.extend_capture.read_text()))
    else:
        print("import SlotCaptureAccGeometry\nimport ZK60Formal.RunShieldBlkInst\n"
              "import ZK60Formal.BlockInstW16Shield\n\nnamespace SlotVerify.Capture\n")
        for layer in (0, 2):
            read_geometry(options.emit, layer)
        print("end SlotVerify.Capture")


if __name__ == "__main__":
    main()
