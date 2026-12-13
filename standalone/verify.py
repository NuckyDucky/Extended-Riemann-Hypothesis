"""Offline, hash-pinned verification of the FiniteGrid ERH kernel export.

Python 3.10+ standard library. The default command also runs stock Lean 4.35.0.
No code from the proof or the historical build environment is executed.
"""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE / "proof"
ROOT = "FieldTarget.FiniteGrid.supplied_erh"
TYPE = "ExtendedRiemannHypothesis.Statement"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
SIZE = 1_849_010_543
SHA = "50c6ed126bb79b0f0f05eaf67e7b7f27493b4152a3eeaac06b148d723c702e17"
TARGET_SIZE = 209_039_866
TARGET_SHA = "8d643a7bfc9a64c77bcb8975116aa6951ed9875921096fe5b7a6358b1dd70480"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
PARTS = 19
CHUNK = 96 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checker():
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "1"
    env["ELAN_TOOLCHAIN"] = TOOLCHAIN
    if os.environ.get("LEAN435_BIN"):
        directory = Path(os.environ["LEAN435_BIN"]).resolve()
    else:
        prefix = subprocess.check_output(
            ["lean", "--print-prefix"], env=env, cwd=HERE, text=True).strip()
        directory = Path(prefix) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    version = subprocess.check_output(
        [directory / ("lean" + suffix), "--version"], env=env, text=True).strip()
    require("version 4.35.0," in version and COMMIT in version,
            "Install the official Lean 4.35.0 toolchain. Found " + version)
    exe = directory / ("leanchecker" + suffix)
    require(exe.is_file(), f"Missing {exe}")
    print(version, flush=True)
    return exe, env


def unpack(out):
    m = json.loads((PROOF / "manifest.json").read_bytes())
    expected = {"module": "FiniteGridERH", "theorem": ROOT, "type": TYPE,
                "bytes": SIZE, "sha256": SHA, "prefixBytes": TARGET_SIZE,
                "prefixSha256": TARGET_SHA, "toolchain": TOOLCHAIN}
    require(all(m[k] == v for k, v in expected.items()), "Unexpected manifest")
    require(len(m["parts"]) == PARTS, "Wrong part count")
    full = hashlib.sha256()
    prefix = hashlib.sha256()
    remaining = TARGET_SIZE
    for i, part in enumerate(m["parts"]):
        name = f"part-{i:03d}.xz"
        path = PROOF / name
        length = min(CHUNK, SIZE - i * CHUNK)
        require(part["file"] == name and part["bytes"] == length, "Bad order or size " + name)
        require(path.stat().st_size == part["compressed"] <= CHUNK, "Bad file length " + name)
        data = path.read_bytes()
        require(hashlib.sha256(data).hexdigest() == part["sha256"], "Bad hash " + name)
        decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=128 << 20)
        block = decoder.decompress(data, max_length=length + 1)
        require(len(block) == length and decoder.eof and not decoder.unused_data,
                "Bad xz stream " + name)
        full.update(block)
        take = min(remaining, length)
        prefix.update(memoryview(block)[:take])
        remaining -= take
        out.write(block)
        del block
    require(out.tell() == SIZE and full.hexdigest() == SHA, "Bad full export")
    require(remaining == 0 and prefix.hexdigest() == TARGET_SHA, "Bad statement export")
    print("EXPORT_SHA256", SHA, flush=True)
    print("STATEMENT_SHA256", TARGET_SHA, flush=True)


def audit(path, reference):
    # These record numbers belong to exactly this pinned leanexport stream.
    # Resolve names from the name table, including the complete namespace.
    # The last theorem's type must literally be the closed statement constant.
    names = {0: ""}
    wanted = {2770, 3154, 3159, 6225, 6226, 212233, 212234, 212272, 212278, 1040537}
    axioms = []
    type_expr = None
    with path.open("rb") as f:
        header = json.loads(f.readline())["meta"]
        require(header["lean"] == {"githash": COMMIT, "version": "4.35.0"},
                "Unexpected Lean export")
        require(header["format"]["version"] == "3.1.0", "Unexpected format")
        f.seek(TARGET_SIZE - 512)
        target = json.loads(f.read(512).splitlines()[-1])["def"]
        require(target["name"] == 212234 and target["levelParams"] == []
                and target["safety"] == "safe" and "value" in target, "Bad target definition")
        f.seek(0)
        for line in f:
            if line.startswith(b'{"in":'):
                i = int(line[6:line.index(b",", 6)])
                if i in wanted:
                    entry = json.loads(line)["str"]
                    parent = names[entry["pre"]]
                    names[i] = (parent + "." if parent else "") + entry["str"]
            elif line.startswith(b'{"axiom":'):
                ax = json.loads(line)["axiom"]
                require(not ax["isUnsafe"], "Unsafe axiom")
                axioms.append(names[ax["name"]])
            elif line.startswith(b'{"const":') and line.endswith(b',"ie":13427122}' + b"\n"):
                type_expr = json.loads(line)["const"]
        theorem = json.loads(line)["thm"]
    require(sorted(axioms) == AXIOMS, f"Unexpected axioms {axioms}")
    require(names[target["name"]] == TYPE, "Wrong definition name")
    require(names[theorem["name"]] == ROOT and theorem["levelParams"] == []
            and theorem["type"] == 13427122 and "value" in theorem, "Wrong theorem")
    require(type_expr == {"name": target["name"], "us": []}, "Unexpected theorem type")
    if reference is not None:
        with reference.open("rb") as ref, path.open("rb") as f:
            require(reference.stat().st_size == TARGET_SIZE, "Wrong reference length")
            while chunk := ref.read(1 << 20):
                require(chunk == f.read(len(chunk)), "Reference differs from the statement")
        print("INDEPENDENT_STATEMENT_MATCH", flush=True)
    for name in sorted(axioms):
        print("AXIOM", name)
    print("ROOT", ROOT, "TYPE", TYPE, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--reference", type=Path, help="Compare a fresh statement-only export")
    ap.add_argument("--extract", type=Path, help="Keep the NDJSON in a new file")
    ap.add_argument("--inspect-only", action="store_true", help="Skip the Lean kernel")
    args = ap.parse_args()
    if not args.inspect_only:
        exe, env = checker()
    with tempfile.TemporaryDirectory(prefix="erh-") as tmp:
        path = args.extract.resolve() if args.extract else Path(tmp) / "proof.ndjson"
        print("Unpacking the 19 proof parts...", flush=True)
        with path.open("xb") as out:
            unpack(out)
        audit(path, args.reference)
        if args.inspect_only:
            print("INSPECTION_ONLY  Kernel replay skipped")
            return
        print("Running leanchecker --from-export in an empty directory...", flush=True)
        work = Path(tmp) / "check"
        work.mkdir()
        result = subprocess.run([exe, "--from-export", path], cwd=work,
                                env=env, stdout=subprocess.PIPE, text=True, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        require("Lean default kernel accepts the solution" in result.stdout.splitlines(),
                "Missing kernel acceptance")
        print("STANDALONE_ERH_PASS", ROOT, flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, lzma.LZMAError, subprocess.SubprocessError) as err:
        sys.exit(f"Verification failed. {err}")
