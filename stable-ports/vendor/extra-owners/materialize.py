"""Verify the Lean 4.37 additional owner modules against the pinned checkout."""

import argparse
import json
import hashlib
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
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


def sources(base_root: Path) -> dict[str, bytes]:
    """Return all verified modules as LF-normalized UTF-8. Each key is a Lean module name."""
    base_root = Path(base_root)
    paths = json.loads((HERE / "paths.json").read_bytes())
    index = (HERE / "sha256.tsv").read_text(encoding="utf-8").splitlines()
    lines = (HERE / "lean437.patch").read_text(encoding="utf-8").split("\n")
    result = {}
    cursor = 0
    for row in index:
        name, original, expected = row.split("\t")
        if not re.fullmatch(r"[\w']+(?:\.[\w']+)*", name) or name in result:
            raise ValueError(f"Invalid or duplicate module {name!r}")
        path = name.replace(".", "/") + ".lean"
        source = (base_root / paths[name]).resolve(strict=True)
        if not source.is_relative_to(base_root.resolve()) or source.suffix != ".lean":
            raise ValueError(f"Invalid checkout path for {name}")
        data = source.read_text(encoding="utf-8")
        if hashlib.sha256(data.encode("utf-8")).hexdigest() != original:
            raise ValueError(f"Original SHA-256 mismatch for {name}")
        if expected == original:
            result[name] = data.encode("utf-8")
            continue
        if lines[cursor:cursor + 2] != ["--- a/" + path, "+++ b/" + path]:
            raise ValueError(f"Unexpected patch path for {name}")
        start = cursor = cursor + 2
        while cursor < len(lines) - 1 and not lines[cursor].startswith("--- a/"):
            cursor += 1
        patched = _apply(data, lines[start:cursor])
        if hashlib.sha256(patched).hexdigest() != expected:
            raise ValueError(f"Port SHA-256 mismatch for {name}")
        result[name] = patched
    if len(result) != 244 or set(result) != set(paths) or lines[cursor:] != [""]:
        raise ValueError("Incorrect module count or unexpected patch content")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base_root", type=Path, help="Repository root")
    modules = sources(parser.parse_args().base_root)
    print(f"Verified {len(modules)} Lean 4.37 modules")
