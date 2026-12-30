"""Prepare the small research source distribution from an already checked checkout."""
import argparse
import importlib.util
import json
import posixpath
import re
from pathlib import Path, PurePosixPath
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SPEC = importlib.util.spec_from_file_location("combined", HERE / "build.py")
b = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(b)

# Keep proof sources, the two verifiers, their version records and original credits.
# Exclude build outputs, git metadata, unrelated historical sources and external archives.
SUPPORT = """
AGENTS.md
lean-toolchain
lakefile.toml
lake-manifest.json
stable-ports/vendor/check.py
stable-ports/vendor/class-field-theory/materialize.py
stable-ports/vendor/grh-compact/sha256.tsv
stable-ports/vendor/grh-compact/unchanged.tsv
verification/combined-437/build.py
verification/combined-437/snapshot.json
verification/combined-437/extended.tsv
verification/combined-437/extended.patch
verification/combined-437/native.txt
verification/combined-437/lean437.patch
verification/combined-437/sources.tsv
verification/finite-grid-437/source/build.py
verification/finite-grid-437/source/ReplayRoot.lean
verification/finite-grid-437/source/sources.tsv
verification/target-replay-437/build.py
verification/target-replay-437/CheckNames.lean
verification/target-replay-437/sources.tsv
verification/lean437/check.py
verification/liu-cylinder/ReplayLiu.lean
verification/liu-cylinder/independence/Trace.lean
verification/liu-cylinder/independence/verify.py
verification/liu-cylinder/independence/test_guard.py
verification/liu-cylinder/independence/claims.txt
verification/liu-cylinder/independence/imports.txt
verification/liu-cylinder/independence/sources.json
verification/liu-cylinder/independence/review.json
verification/liu-cylinder/independence/statements.txt
verification/liu-cylinder/research/hankel/FullTurn.md
verification/liu-cylinder/research/hankel/TurnListBoundary.md
verification/liu-cylinder/research/hankel/HelixTorus.md
verification/liu-cylinder/research/hankel/Frame.md
verification/liu-cylinder/research/hankel/QuaternionPaint.md
verification/liu-cylinder/research/hankel/CommonCutoff.md
verification/liu-cylinder/research/hankel/NilpotentCutoff.md
verification/liu-cylinder/research/prime-lists/ShortWindows.md
verification/liu-cylinder/research/prime-lists/IntegerRuns.md
verification/liu-cylinder/research/hankel/CylinderPair.md
verification/liu-cylinder/research/hankel/check_tent_correction.py
verification/liu-cylinder/research/hankel/check_planimeter.py
verification/liu-cylinder/research/hankel/check_packet.py
verification/liu-cylinder/research/hankel/EarlierWindows.md
verification/liu-cylinder/research/hankel/QuaternionPaths.md
verification/liu-cylinder/research/hankel/CylinderCell.md
verification/liu-cylinder/research/hankel/CylinderMoments.md
verification/liu-cylinder/research/hankel/CylinderSlice.md
verification/liu-cylinder/research/hankel/CylinderComposite.md
verification/liu-cylinder/research/hankel/check_moment_rows.py
verification/liu-cylinder/research/hankel/check_slice.py
verification/liu-cylinder/research/hankel/check_composite.py
verification/liu-cylinder/research/hankel/Rotation.md
verification/liu-cylinder/research/hankel/IntegerRotation.md
verification/liu-cylinder/research/hankel/RotationMean.md
verification/liu-cylinder/research/hankel/s3-height/rotation_w.py
verification/liu-cylinder/research/hankel/s3-height/integer_rotation_w.py
verification/liu-cylinder/research/hankel/s3-height/rotation_mean.py
verification/liu-cylinder/research/hankel/s3-height/finite_w.py
"""
CREDITS = """
lean-ideal73/murphy-gauss/LICENSE
lean-quartic-orders/murphy-license/LICENSE
stable-ports/lean-quartic-orders/murphy-license/LICENSE
standalone/NOTICE.md
vendor/class-field-theory/LICENSE
vendor/dedekind-zeta-zero-free/LICENSE
vendor/grh-compact/LICENSE
vendor/grh-compact/NOTICE
vendor/openai-math/lean/LICENSE
verification/axiom-main-native/LICENSE
verification/formal-target-integration/local/liu-step5/split-suppliers/LICENSE
verification/liu-pr12-assimilation/upstream/LICENSE
"""


def plan():
    roots, sources = b.project_sources()
    requested = sorted({n for group in b.base.SCOPES.values() for n in group})
    graph = b.base.plan(requested, vendor=True)
    b.check(list(graph) == list(sources), "Project changed during selection")
    paths = {k: b.lf(ROOT / k) for k in SUPPORT.split()}
    for spec in sorted((ROOT / "verification/lean437/scopes").glob("*.json")):
        paths[spec.relative_to(ROOT).as_posix()] = b.lf(spec)
    for name, (file, _) in graph.items():
        k = file.as_posix()
        b.check(k not in paths and k.endswith(".lean"), f"Conflicting path for {name}")
        paths[k] = sources[name]
    order = b.lines(f"{n}\t{b.digest(t)}" for n, t in sources.items())
    meta = dict(groups=len(b.base.SCOPES), modules=len(sources), roots=len(roots),
                order=b.digest(order), compiler=b.base.COMPILER, mathlib=b.base.MATHLIB)
    return paths, meta


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def at_head(files):
    """Match the chosen paths to committed blobs, even in a sparse checkout."""
    head = git("rev-parse", "--verify", "HEAD^{commit}").decode().strip()
    names = sorted(set(files) | set(CREDITS.split()))
    wanted = set(names)
    locations = {}
    for item in git("ls-tree", "-r", "-z", head).split(b"\0"):
        if not item:
            continue
        hdr, path = item.split(b"\t", 1)
        key = path.decode("utf-8", errors="surrogateescape")
        if key in wanted:
            mode, kind, oid = hdr.split()
            b.check(mode in (b"100644", b"100755") and kind == b"blob", f"Non-file {key}")
            locations[key] = oid
    b.check(locations.keys() == wanted, f"Missing committed files {sorted(wanted - locations.keys())[:3]}")
    with subprocess.Popen(["git", "-C", str(ROOT), "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for key in names:
            oid = locations[key]
            proc.stdin.write(oid + b"\n")
            proc.stdin.flush()
            found, kind, size = proc.stdout.readline().split()
            b.check(found == oid and kind == b"blob" and int(size) < 10**7, f"Unexpected blob for {key}")
            raw = proc.stdout.read(int(size))
            b.check(len(raw) == int(size) and proc.stdout.read(1) == b"\n", f"Incomplete blob {key}")
            data = raw.replace(b"\r\n", b"\n")
            b.check(files.setdefault(key, data) == data, f"Uncommitted changes in {key}")
        proc.stdin.close()
        b.check(proc.wait() == 0, "Cannot read committed files")
    return head


def link_notes(files, link):
    """Keep links within this selection local and pin the others to the same revision."""
    pattern = re.compile(r"\]\(([\w./-]+\.(?:md|lean|py|json))(#[\w-]*)?\)")

    def rewrite(m):
        path = posixpath.normpath(posixpath.join(posixpath.dirname(key), m[1]))
        b.check(not path.startswith(("/", "../")), f"Invalid link {path} in {key}")
        if path in files:
            return m[0]
        return f"]({link}/{path}{m[2] or ''})"

    for key in files:
        if key.startswith("verification/liu-cylinder/research/") and key.endswith(".md"):
            files[key] = pattern.sub(rewrite, files[key].decode("utf-8")).encode("utf-8")


def package(files, info, head, out):
    """Write a flat, deterministic archive. All paths come from the verified project."""
    link = "https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/" + head
    info = dict(source=head, **info)
    link_notes(files, link)
    for guide in ("verification/lean437/README.md", "verification/liu-cylinder/independence/README.md"):
        files["AGENTS.md"] = files["AGENTS.md"].replace(f"]({guide})".encode(), f"]({link}/{guide})".encode())
    b.check(not files.keys() & {"PROJECT.json", "README.md"}, "Unexpected generated file")
    files["PROJECT.json"] = (json.dumps(info, indent=2) + "\n").encode()
    files["README.md"] = f"""# Prime cylinder and ERH research on Lean 4.37.0

This selection contains {info['groups']} research groups sharing {info['modules']:,} Lean modules.
It comes from [revision {head[:10]}]({link}/README.md).
Read the [guide to the arguments]({link}/docs/proofs/research-theorems.md) and the
[dependency review]({link}/verification/liu-cylinder/independence/README.md).
The selected statements in [statements.txt](verification/liu-cylinder/independence/statements.txt)
include their hypotheses. The independent upper bound for Liu's estimate remains open.

## Read the argument

* Start with [a full turn](verification/liu-cylinder/research/hankel/FullTurn.md) and [two intersecting walks](verification/liu-cylinder/research/hankel/HelixTorus.md).
  Doubling and tripling probe the same two ellipse counts.
* [Three projections](verification/liu-cylinder/research/hankel/Frame.md) and [quaternion paint](verification/liu-cylinder/research/hankel/QuaternionPaint.md)
  show what a closed path retains. The [nilpotent coefficient](verification/liu-cylinder/research/hankel/NilpotentCutoff.md)
  uses [a common cutoff](verification/liu-cylinder/research/hankel/CommonCutoff.md).
* For Liu's example follow [two intervals](verification/liu-cylinder/research/hankel/CylinderPair.md),
  [short windows](verification/liu-cylinder/research/prime-lists/ShortWindows.md) and [integer runs](verification/liu-cylinder/research/prime-lists/IntegerRuns.md).
  [Earlier windows and signed triangles](verification/liu-cylinder/research/hankel/EarlierWindows.md) give two uses of the planimeter.
  [Quaternion paths](verification/liu-cylinder/research/hankel/QuaternionPaths.md) recover the signed weight of a whole window from two samples, record ordered visits and give the area of turns of both signs.
  Then read [signed cells](verification/liu-cylinder/research/hankel/CylinderCell.md), [moments](verification/liu-cylinder/research/hankel/CylinderMoments.md)
  and [the compact sum](verification/liu-cylinder/research/hankel/CylinderSlice.md).
* [The composite calculation](verification/liu-cylinder/research/hankel/CylinderComposite.md) separates the exact
  divisor identity from the estimate still needed. Its [finite test](verification/liu-cylinder/research/hankel/check_composite.py)
  uses only Python's standard library.
* For the [rotation proof](verification/liu-cylinder/research/hankel/Rotation.md), read
  [the first-power formula](verification/liu-cylinder/research/hankel/IntegerRotation.md) and
  [the error estimate](verification/liu-cylinder/research/hankel/RotationMean.md) in order.
  The [exact checks](verification/liu-cylinder/research/hankel/s3-height/rotation_mean.py)
  use only Python's standard library. The two optional interval examples
  in the same folder use `python-flint` 0.8.0.

These are written arguments. The notes identify the parts checked in Lean.
Links to material outside this selection point to the same Git revision.

## Check the files

Extract into a short path. From that directory, with Python 3.11 or newer, run both checks.
They need no downloads, compiler, Git checkout or Mathlib installation.
On Windows you can use `python` in place of `python3`.

```sh
python3 -I -B verification/combined-437/build.py --project --plan
python3 -I -B verification/liu-cylinder/independence/verify.py --plan
python3 -I -B verification/liu-cylinder/independence/test_guard.py
```

The first command checks the version pins, import graph and source overlaps. Compare
its order digest with [PROJECT.json](PROJECT.json). The second checks the reviewed
cylinder inputs. The archive lists all file hashes in [SHA256SUMS](SHA256SUMS).
Compare the archive digest with the one from the sender before executing code.

## Check proof terms

Use Lean 4.37.0 on your path and a prepared package root containing the nine revisions
in [lake-manifest.json](lake-manifest.json). Point `ERH_LEAN437_ROOT` there.
Choose a new output directory. On a machine using a shared build queue, also pass
`--gate /path/to/gate19.py` and use its existing package root.

```sh
python3 -I -B verification/combined-437/build.py --project --replay \\
  --package-root "$ERH_LEAN437_ROOT" --out /path/to/new-output
```

The checker compiles each module once, imports {info['roots']} outer roots together,
checks repeated names and replays declarations in Lean's kernel.
Keep the resulting `audit/` directory. To compare a saved report without rebuilding,
run `python3 -I -B verification/combined-437/build.py --project --audit /path/to/audit`.
The comparison checks consistency, and assumes you trust the origin of the report.

The historical source indices and patches are here for hash comparisons.
The [historical proof]({link}/verification/combined-437/README.md#historical-proofs)
has a separate source graph and uses the original tensor arguments. This selection
contains no compiled libraries or historical proof objects. See [credits](standalone/NOTICE.md).
""".encode()
    b.check(len({k.casefold() for k in files} | {"sha256sums"}) == len(files) + 1, "Case collision")
    for key in files:
        p = PurePosixPath(key)
        b.check(not p.is_absolute() and ".." not in p.parts and key == p.as_posix()
                and not any(c in key for c in "\\\r\n:"), f"Unsafe path {key!r}")
    files["SHA256SUMS"] = b.lines(f"{b.digest(files[k])}  {k}" for k in sorted(files))
    with out.open("xb") as stream, zipfile.ZipFile(stream, "w") as archive:
        for name in sorted(files):
            item = zipfile.ZipInfo(name)
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            archive.writestr(item, files[name], zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(out) as archive:
        b.check(archive.namelist() == sorted(files), "Unexpected entries")
        for name in sorted(files):
            b.check(archive.read(name) == files[name], f"Archive changed {name}")
    print(f"{len(files)} files, {out.stat().st_size} bytes")
    print(f"SHA-256 {b.digest(out.read_bytes())}  {out.name}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True, help="a new zip file")
    args = p.parse_args()
    files, info = plan()
    head = at_head(files)
    package(files, info, head, args.out)


if __name__ == "__main__":
    main()
