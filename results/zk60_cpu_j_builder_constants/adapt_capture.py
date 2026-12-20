"""Let the existing capture comparison accept a decoded slot program."""

import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text()
signature = "def Capture.diffAt (c : Capture) (s : Nat) : Option String := do\n"
instantiation = "    let expected := modelSlot c s\n"
if source.count(signature) != 1 or source.count(instantiation) != 1:
    raise SystemExit("capture comparison differs from the pinned source")
source = source.replace(
    signature,
    "def Capture.diffProgramAt (c : Capture) (s : Nat) (expected : SlotS) : Option String := do\n",
)
source = source.replace(instantiation, "")
print(source, end="")
