from pathlib import Path
import shutil
import subprocess
import sys

target, repo, baseline, routed, ordered = map(Path, sys.argv[1:6])
here = Path(__file__).parent
shutil.copytree(baseline / "rust" / "src", target / "rust" / "src", dirs_exist_ok=True)
shutil.copytree(baseline / "rust" / "tests", target / "rust" / "tests", dirs_exist_ok=True)
for name in ["Cargo.toml", "Cargo.lock"]:
    shutil.copyfile(baseline / "rust" / name, target / "rust" / name)
shutil.copytree(baseline / "lean", target / "lean", dirs_exist_ok=True, ignore=shutil.ignore_patterns("*.olean*"))

roots = (
    "results/zk60_cpu_j_weight_fold",
    "results/zk60_cpu_j_weight_fold/rows",
    "results/zk60_cpu_j_weight_fold/columns",
    "results/zk60_cpu_j_public_tables/host",
    "results/zk60_cpu_j_public_tables/lookup",
)

def read_source(record, relative):
    return subprocess.check_output(["git", "-C", repo, "show", f"HEAD:{record}/{relative}"])

builder = "results/zk60_cpu_j_builder_constants"
native_core = baseline / "rust" / "src"
if (native_core / "block_definition.rs").read_bytes() != read_source(builder, "loop/rust/block_definition.rs"):
    raise SystemExit("loop replay block definition differs from the published source")
# A prior replay may have run its refusal controls after the clean extraction.
# Restore the routed source from the published proof before extending its crate.
(target / "rust/src/routed_step.rs").write_bytes(
    read_source("results/zk60_cpu_j_slot_step", "rust/src/routed_step.rs"))
if (native_core / "field.rs").read_bytes() != (routed / "rust/src/field.rs").read_bytes():
    raise SystemExit("loop replay field source differs from the pinned routed field source")
shutil.copyfile(ordered / "lean/SlotIrEval/Loop.lean", target / "lean/SlotIrEval/Loop.lean")
stage_modules = read_source(builder, "builder/proof-modules.txt") + read_source(builder, "loop/proof-modules.txt")
(target / "stage.txt").write_bytes(stage_modules)

parts = (
    ("weight_fold", 0, "rust/src/weight_fold.rs"),
    ("row_tables", 1, "rust/row_tables.rs"),
    ("column_tables", 2, "rust/column_tables.rs"),
    ("host_tables", 3, "rust/host_tables.rs"),
    ("lookup_tables", 4, "rust/lookup_tables.rs"),
)
source = target / "rust" / "src"
for module, i, relative in parts:
    (source / f"{module}.rs").write_bytes(read_source(roots[i], relative))
with (source / "weight_fold.rs").open("a") as out:
    out.write('\n#[path = "column_tables.rs"]\npub mod column_tables;\n')
shutil.copyfile(here / "rust" / "public_table_provider.rs", source / "public_table_provider.rs")
shutil.copyfile(here / "rust" / "public_table_provider_test.rs", target / "rust" / "tests" / "public_table_provider.rs")
with (source / "lib.rs").open("a") as out:
    for module in ["weight_fold", "row_tables", "host_tables", "lookup_tables", "public_table_provider"]:
        out.write(f"\npub mod {module};\n")

modules = []
for root in roots:
    for module in read_source(root, "proof-modules.txt").decode().splitlines():
        if not module or module in modules:
            continue
        body = read_source(root, f"lean/{module}.lean").decode()
        body = body.replace("SlotWeightFold.", "SlotIrEval.").replace("slot_weight_fold", "slot_ir_eval")
        (target / "lean" / f"{module}.lean").write_text(body)
        modules.append(module)
(target / "tables.txt").write_text("".join(f"{name}\n" for name in modules))
