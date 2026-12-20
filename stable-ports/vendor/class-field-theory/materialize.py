"""Verify the Lean 4.37 class field theory deltas against the vendored originals."""

import argparse
import hashlib
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
VENDOR = HERE.parents[2] / "vendor/class-field-theory/Lean4"
HUNK = re.compile(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def _apply(data: str, hunks: list[str]) -> bytes:
    """Apply zero-context unified hunks at their exact original line numbers."""
    before = data.split("\n")
    result = []
    pos = i = 0
    while i < len(hunks):
        header = HUNK.fullmatch(hunks[i])
        if not header:
            raise ValueError(f"Invalid hunk header {hunks[i]!r}")
        a, size, b, added = (int(x or 1) for x in header.groups())
        start = a - int(size != 0)
        if not pos <= start <= len(before) - size:
            raise ValueError(f"Out-of-order hunk at line {a}")
        result.extend(before[pos:start])
        if len(result) != b - int(added != 0):
            raise ValueError(f"Incorrect destination line {b}")
        i += 1
        if hunks[i:i + size] != ["-" + s for s in before[start:start + size]]:
            raise ValueError(f"Original lines differ at line {a}")
        pos = start + size
        i += size
        for _ in range(added):
            if i >= len(hunks) or not hunks[i].startswith("+"):
                raise ValueError(f"Missing addition at line {b}")
            result.append(hunks[i][1:])
            i += 1
    result.extend(before[pos:])
    return "\n".join(result).encode("utf-8")


def sources() -> dict[str, bytes]:
    """Return only the files changed by the port. Each key is a Lean module name."""
    index = (HERE / "sha256.tsv").read_text(encoding="utf-8").splitlines()
    lines = (HERE / "lean437.patch").read_text(encoding="utf-8").split("\n")
    result = {}
    cursor = 0
    for row in index:
        name, original, expected = row.split("\t")
        if not re.fullmatch(r"[\w']+(?:\.[\w']+)*", name) or name in result:
            raise ValueError(f"Invalid or duplicate module {name!r}")
        path = name.replace(".", "/") + ".lean"
        if lines[cursor:cursor + 2] != ["--- a/" + path, "+++ b/" + path]:
            raise ValueError(f"Unexpected patch path for {name}")
        data = (VENDOR / path).read_text(encoding="utf-8")
        if hashlib.sha256(data.encode("utf-8")).hexdigest() != original:
            raise ValueError(f"Original SHA-256 mismatch for {name}")
        start = cursor = cursor + 2
        while cursor < len(lines) - 1 and not lines[cursor].startswith("--- a/"):
            cursor += 1
        patched = _apply(data, lines[start:cursor])
        if expected == original or hashlib.sha256(patched).hexdigest() != expected:
            raise ValueError(f"Port SHA-256 mismatch for {name}")
        result[name] = patched
    if not result or lines[cursor:] != [""]:
        raise ValueError("Empty index or unexpected patch content")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Write changed modules to a new overlay directory")
    args = parser.parse_args()
    modules = sources()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=False)
        for module, content in modules.items():
            path = args.out.joinpath(*module.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
    print(f"Verified {len(modules)} Lean 4.37 class field theory deltas")
