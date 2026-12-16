"""Stage trusted Lean build outputs as one short-path project, or fingerprint an existing tree."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import require, sha

SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".ilean")


def modules(roots):
    found = {}
    for root in roots:
        require(root.is_dir(), f"missing library root {root}")
        for src in root.rglob("*"):
            if not src.name.endswith(SUFFIXES) or not src.is_file():
                continue
            rel = src.relative_to(root).as_posix()
            key = rel.casefold()
            if key in found:
                name, prev = found[key]
                require(name == rel and sha(prev) == sha(src), f"conflicting module file {rel}")
            else:
                found[key] = rel, src
    return sorted(found.values())


def fingerprint(files):
    digest = hashlib.sha256()
    count = size = 0
    for name, path in files:
        digest.update((sha(path) + "  " + name + "\n").encode("utf8"))
        count += name.endswith(".olean")
        size += path.stat().st_size
    return dict(files=len(files), olean=count, bytes=size, sha256=digest.hexdigest())


def stage(roots, dest):
    require(all(root != dest and root not in dest.parents for root in roots),
            "destination must be outside the input roots")
    files = modules(roots)
    require(any(name == "FiniteGridERH.olean" for name, _ in files), "missing grid module")
    dest.mkdir(parents=True, exist_ok=False)
    lib = dest / ".lake/build/lib/lean"
    for name, src in files:
        path = lib / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, path)
    (dest / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.35.0\n")
    (dest / "lakefile.toml").write_bytes(b'name = "ERHLeanLinkShort"\nversion = "0.1.0"\n')
    return lib


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", type=Path, nargs="+", help="built library directories")
    parser.add_argument("--out", type=Path, help="copy into a new Lake project before hashing")
    args = parser.parse_args()
    roots = [r.resolve() for r in args.roots]
    if args.out:
        roots = [stage(roots, args.out.resolve())]
    print(json.dumps(fingerprint(modules(roots)), indent=2))
