#!/usr/bin/env python3
"""Link the two unchanged external Rust types to the published Lean module."""
import re
import sys
from pathlib import Path

generated, published, output = map(Path, sys.argv[1:])
source = generated.read_text()
start = source.index("/-- Trait declaration: [cpu_merkle_authenticate::MerkleHash]")
rejection = source.index("/-- [cpu_merkle_authenticate::Rejection]", start)
end = source.index("/--", rejection + 3)
external = source[start:end]
approved = published.read_text().split("namespace cpu_merkle_authenticate\n", 1)[1]
approved = approved.split("end cpu_merkle_authenticate", 1)[0]


def type_declarations(text):
    text = re.sub(r"/--.*?-/", "", text, flags=re.S)
    text = re.sub(r"@\[rust_trait \"cpu_merkle_authenticate::MerkleHash\"\]\s*", "", text)
    text = text.replace(', rust_type "cpu_merkle_authenticate::Rejection"', "")
    text = text.replace("cpu_merkle_authenticate.", "")
    return " ".join(text.split())


if type_declarations(external) != type_declarations(approved):
    raise SystemExit("Extracted Merkle trait or rejection type differs from the published declaration")
linked = (source[:start] + source[end:]).replace(
    "public import Aeneas\n", "public import Aeneas\npublic import CpuMerkleAuthenticate.Types\n", 1
)
output.write_text(linked)
