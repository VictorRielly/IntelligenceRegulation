"""Render the Lean-exported slot programs and their per-slot agreement proofs."""

import argparse
from pathlib import Path


def load_chunks(path):
    slots = {}
    for line in path.read_text().splitlines():
        slot, *words = map(int, line.split())
        if slot in slots or not words or any(not 0 <= word < 2**64 for word in words):
            raise ValueError(f"invalid constant row {slot}")
        slots[slot] = [words[start:start + 128] for start in range(0, len(words), 128)]
    if list(slots) != list(range(23)):
        raise ValueError("expected all 23 slots in order")
    return slots


def const_name(slot, index):
    return f"SLOT_{slot:02}_{index:02}"


def rust_source(slots):
    for slot, chunks in slots.items():
        for index, chunk in enumerate(chunks):
            print(f"const {const_name(slot, index)}: [u64; {len(chunk)}] = [")
            for start in range(0, len(chunk), 12):
                print("    " + ", ".join(map(str, chunk[start:start + 12])) + ",")
            print("];\n")
        print(f"fn slot_{slot:02}(chunk: usize) -> Option<&'static [u64]> {{")
        print("    match chunk {")
        for index in range(len(chunks)):
            print(f"        {index} => Some(&{const_name(slot, index)}),")
        print("        _ => None,")
        print("    }")
        print("}\n")
    print("pub fn slot_chunk(slot: usize, chunk: usize) -> Option<&'static [u64]> {")
    print("    match slot {")
    for slot in slots:
        print(f"        {slot} => slot_{slot:02}(chunk),")
    print("        _ => None,")
    print("    }")
    print("}")


def agreement_source(slots, selected, checked):
    prefix = "validated_" if checked else "extracted_"
    decoder = "decodeCheckedSlot" if checked else "decodeSlot"
    if checked:
        print("import SlotConstCheckedCodec")
    print("""import SlotConstAgreement
import SlotConstModel

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

namespace SlotVerify.TableBuilder

open Aeneas.Std Result slot_const_pilot
""")
    if checked:
        print("open Native (decodeCheckedSlot)\n")
    for slot in selected:
        names = [const_name(slot, index) for index in range(len(slots[slot]))]
        print(f"private def chunks{slot:02} : List (Slice U64) :=")
        print("  [" + ",\n   ".join(f"Array.to_slice {name}" for name in names) + "]\n")
        key = f"chunks{slot:02}"
        print(f"""theorem read_{slot:02} :
    readProgram {slot}#usize 0 32 = ok (some {key}) := by
  simp [readProgram, slot_chunk, slot_{slot:02}, {key}, lift, bind_ok,
    UScalar.ofNatCore_val_eq]
""")
        print(f"""theorem data_{slot:02} (stage : StageInputs) :
    {decoder} stage (flatWords {key}) = some (shieldSlot stage {slot}) := by
  unfold flatWords {key}
  unfold""")
        for offset in range(0, len(names), 5):
            print("    " + " ".join(names[offset:offset + 5]))
        if slot != 14:
            print(f"  rw [shieldSlot_fixed stage {slot} (by decide) (by decide)]")
        else:
            print("  rw [shieldSlot_numbered stage 14 (by decide),")
            print("    ZK60.Exec.Block.DefW16.rawSlot_shieldU1_14_eq]")
        print(f"""  rfl

theorem {prefix}{slot:02} (stage : StageInputs) :
    ∃ chunks, readProgram {slot}#usize 0 32 = ok (some chunks) ∧
      {decoder} stage (flatWords chunks) = some (shieldSlot stage {slot}) :=
  ⟨{key}, read_{slot:02}, data_{slot:02} stage⟩
""")
    print("end SlotVerify.TableBuilder\n")
    for slot in selected:
        print(f"#print axioms SlotVerify.TableBuilder.{prefix}{slot:02}")


def write_bounds(selected):
    print("""import SlotConstModel
import SlotConstEvalBounds

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

namespace SlotVerify.TableBuilder
""")
    for slot in selected:
        simplification = f"shieldSlot_fixed stage {slot} (by decide) (by decide)"
        if slot == 14:
            simplification = """shieldSlot_numbered stage 14 (by decide),
    ZK60.Exec.Block.DefW16.rawSlot_shieldU1_14_eq"""
        print(f"""theorem machineFits_{slot:02} (stage : StageInputs) :
    slotFits {slot} (shieldSlot stage {slot}) = true := by
  rw [{simplification}]
  rfl
""")
    print("end SlotVerify.TableBuilder")
    for slot in selected:
        print(f"#print axioms SlotVerify.TableBuilder.machineFits_{slot:02}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("words", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--agreement", nargs="+", type=int, metavar="SLOT")
    mode.add_argument("--checked", nargs="+", type=int, metavar="SLOT")
    mode.add_argument("--bounds", nargs="+", type=int, metavar="SLOT")
    args = parser.parse_args()
    slots = load_chunks(args.words)
    if args.agreement:
        agreement_source(slots, args.agreement, False)
    elif args.checked:
        agreement_source(slots, args.checked, True)
    elif args.bounds:
        write_bounds(args.bounds)
    else:
        rust_source(slots)


if __name__ == "__main__":
    main()
