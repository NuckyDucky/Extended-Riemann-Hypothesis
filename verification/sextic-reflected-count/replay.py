"""Build and independently replay the phase, reflection and exterior bound modules."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
VERIFICATION = HERE.parent
sys.path.insert(0, str(VERIFICATION / "height32-class-count"))
from replay_height32 import hash_file, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    imports = [Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in [out, *imports]))
    compiler = subprocess.check_output([args.lean, "--version"], env=env, encoding="utf-8").strip()
    if "version 4.35.0," not in compiler or "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in compiler:
        raise ValueError(f"Unexpected Lean release: {compiler}")
    receipt = {"compiler": compiler, "imports_sha256": {}, "modules": {}}
    for name in ("Gauss23StripReflection", "DirectAbelianScope", "Discriminant23ClassLogDerivative"):
        file = name + ".olean"
        obj = next(p / file for p in imports if (p / file).is_file())
        receipt["imports_sha256"][file] = hash_file(obj)
    flags = [args.lean, "-j1", "-M10000", "--tstack=65536", "-DwarningAsError=true"]
    for name, count in (("ReflectedClassCounts", 7), ("BoundaryPhasePaint", 3), ("ExteriorPhaseBudget", 2),
                        ("FlippedEdgeBounds", 14)):
        src, obj = HERE / f"{name}.lean", out / f"{name}.olean"
        build = out / f"{name}.build.log"
        compilation = run([*flags, f"--root={HERE}", "-o", obj, src], env, build)
        audit = run([sys.executable, "-X", "utf8", VERIFICATION / "ordered-mass-cylinder/verify_axioms.py",
                     src, build], env, out / f"{name}.axioms.log")
        kernel = run([*flags, VERIFICATION / "stable-prime-horn-all-ranks/ReplayOne.lean"],
                     dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj)), out / f"{name}.replay.log")
        if audit != f"AXIOM_ALLOWLIST_PASS {count}" or kernel != f"KERNEL_REPLAY {name}":
            raise RuntimeError(f"{name}: {audit}\n{kernel}")
        receipt["modules"][name] = {
            "source_sha256_lf": hashlib.sha256(src.read_text(encoding="utf-8").encode()).hexdigest(),
            "object_sha256": hash_file(obj),
            "axioms": compilation.splitlines(),
            "audit": audit,
            "replay": kernel,
        }
        print(audit, kernel, sep="\n", flush=True)
    (out / "native-replay.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
