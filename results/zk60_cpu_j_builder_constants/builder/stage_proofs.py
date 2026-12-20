"""Load previously checked proof sources and rebind their Rust entry points."""
import re
import sys
from pathlib import Path

here, tables, evaluated, output = map(Path, sys.argv[1:])
sources = {
    path.stem: path
    for path in (tables / "evaluator" / "lean").glob("SlotConst*.lean")
    if path.stem != "SlotConstEvalAudit"
}
for name in ("SlotConstCodec", "SlotConstModel", "SlotConstAgreement"):
    sources[name] = tables / "lean" / (name + ".lean")
for name in ("SlotConstZero", "SlotConstDefineModel", "SlotConstHistory"):
    sources[name] = tables / "guard" / "lean" / (name + ".lean")
for start in (0, 6, 12, 18):
    name = f"SlotConstValidated{start}"
    sources[name] = evaluated / "lean" / (name + ".lean")
sources.update({path.stem: path for path in (here / "lean").glob("*.lean")})
modules = (here / "proof-modules.txt").read_text().splitlines()
for module in (*modules, "SlotConstDefinitionStepAudit"):
    code = sources[module].read_text()
    code = code.replace("import SlotTableEval.Funs", "import SlotIrEval.Funs")
    def bind_namespaces(match):
        prefix = match.group(1).rstrip()
        hidden = ["evaluate"]
        hidden.extend(name for name in ("Factor", "SubTerm")
                      if re.search(rf"(?<![.\w]){name}(?!\w)", code))
        opens = "open slot_ir_eval hiding " + " ".join(hidden) + "\nopen slot_ir_eval.table_builder"
        return (prefix + "\n" if prefix != "open" else "") + opens
    code = re.sub(r"(^open[^\n]* )slot_table_eval(?=\n)", bind_namespaces, code, flags=re.MULTILINE)
    code = code.replace("import SlotConstPilot.Funs", "import SlotIrEval.Funs")
    code = re.sub(r"(^open[^\n]* )slot_const_pilot(?=\n)",
                   r"\1slot_ir_eval.slot_constants", code, flags=re.MULTILINE)
    code = code.replace("slot_const_pilot.", "slot_ir_eval.slot_constants.")
    code = code.replace("slot_table_eval.field", "slot_ir_eval.field")
    code = code.replace("slot_table_eval.", "slot_ir_eval.table_builder.")
    if module == "SlotConstDefinitionData":
        helpers = (
            "vecMap", "vecFilterMap", "verifierWord", "verifierCommitment", "verifierCoordinate",
            "verifierPrivate", "verifierTerminal", "verifierClaim", "slotIndex", "verifierFactor",
            "verifierNode", "verifierTerm",
        )
        for helper in helpers:
            code = code.replace(f"private def {helper} ", f"def {helper} ")
    (output / f"{module}.lean").write_text(code)
