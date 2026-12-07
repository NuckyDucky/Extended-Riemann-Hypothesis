#!/usr/bin/env python3
"""Check GitHub-rendered, active ERH proof Markdown for blocked math macros.

Historical snapshots under archive/ and pinned vendored sources are immutable.
Only active prose in README.md, docs/, validation/, verification/ and widgets/
is within this publication policy. This check never edits proof source.
"""
from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROOF_ROOTS = ("docs", "validation", "verification", "widgets")
# GitHub's Markdown math sanitizer rejects \operatorname even when MathJax
# itself accepts the command. The '*' form is rejected as well.
BLOCKED = re.compile(r"\\(?:operatorname\*?|DeclareMathOperator)(?=\{|\b)")


def active_markdown() -> list[Path]:
    paths = [ROOT / "README.md"]
    for name in PROOF_ROOTS:
        folder = ROOT / name
        if folder.is_dir():
            paths.extend(folder.rglob("*.md"))
    return sorted(path for path in paths if path.is_file())


def main() -> int:
    problems = []
    files = active_markdown()
    for path in files:
        text = path.read_text(encoding="utf-8")
        for line, contents in enumerate(text.splitlines(), start=1):
            for match in BLOCKED.finditer(contents):
                problems.append(
                    f"{path.relative_to(ROOT)}:{line}: unsupported GitHub math macro {match.group()}"
                )
    for problem in problems:
        print(problem)
    if problems:
        print(f"MATH_RENDERING_FAILED: {len(problems)} blocked macro(s) in active Markdown")
        return 1
    print(f"MATH_RENDERING_OK: {len(files)} active Markdown files; no blocked operator macros")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
