"""Compose the separately extracted HashSLH frontend with the physical signer.

Aeneas derives a global discriminant instance name from the enum's basename.
The cache and prehash extractions both call it HashFamily. Alpha-renaming the
prehash type in this combined module allows Lean to load both independently
checked extraction units; its constructors, matches and values stay identical.
"""

import re
from pathlib import Path


def prehash_source():
    root = Path(__file__).resolve().parents[2] / "lean-hw"
    files = (
        root / "Prehashdigest/Types.lean",
        root / "Prehashdigest/FunsExternal.lean",
        root / "Prehashdigest/Funs.lean",
        root / "Prehash/Digest.lean",
    )
    pieces = []
    imports = set()
    for file in files:
        body = []
        for line in file.read_text().splitlines():
            header = re.fullmatch(r"(?:public )?import (\S+)", line)
            if header:
                if not header[1].startswith("Prehashdigest."):
                    imports.add("import " + header[1])
            elif line not in ("module", "@[expose] public section"):
                body.append(line)
        code = re.sub(r"\bHashFamily\b", "SigningHashFamily", "\n".join(body))
        pieces.append("section\n" + code + "\nend")
    return sorted(imports), "\n".join(pieces)
