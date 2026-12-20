"""Rebuild the additional Lean owners using the shared vendor checker."""

import argparse
import importlib.util
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source_plan():
    vendor = load("vendor_check", HERE.parent / "check.py")
    extra = load("extra_sources", HERE / "materialize.py").sources(ROOT)
    paths = json.loads((HERE / "paths.json").read_bytes())
    roots = json.loads((HERE / "scope.json").read_bytes())["roots"]
    if not roots or len(roots) != len(set(roots)):
        raise ValueError("Missing or repeated root")
    base = vendor.base
    plan = base.plan(roots, vendor=True)
    _, cft = vendor.load_sources("class-field-theory", None)
    if set(cft) & set(extra) or (set(cft) | set(extra)) - set(plan):
        raise ValueError("Unexpected source overlap or unused modules")
    order = {}
    for name, (path, deps) in plan.items():
        if name.split(".")[0] in {"Lib", "OAI", "OpenAI"}:
            raise ValueError(f"Excluded dependency {name}")
        if name in extra:
            if paths[name] != path.as_posix():
                raise ValueError(f"Unexpected owner of {name}")
            data = extra[name]
        elif name in cft:
            if path != Path("vendor/class-field-theory/Lean4") / base.module_path(name):
                raise ValueError(f"Unexpected class field theory path for {name}")
            data = cft[name]
        else:
            data = (ROOT / path).read_text(encoding="utf-8").encode("utf-8")
        imports = [dep for line in base.IMPORT.findall(data.decode("utf-8-sig"))
                   for dep in line.split("--", 1)[0].split() if dep.split(".")[0] not in base.UPSTREAM]
        if imports != deps or set(imports) - set(order):
            raise ValueError(f"Dependency mismatch for {name}")
        order[name] = data
    hashes = {n: vendor.sha(data) for n, data in order.items()}
    if hashes != json.loads((HERE / "closure.json").read_bytes()):
        raise ValueError("Source closure differs from the recorded LF hashes")
    return vendor, roots, order, hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package-root", type=Path, help="Existing Lean 4.37 package workspace")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="Print source digests without running Lean")
    mode.add_argument("--out", type=Path, help="Fresh directory for the build and replay")
    args = parser.parse_args()
    vendor, roots, order, hashes = source_plan()
    if args.plan:
        print(json.dumps(hashes, indent=2))
        return
    if not args.package_root:
        parser.error("--out requires --package-root")
    vendor.build_group("extra-owners", roots, order, args.package_root, args.out)
    loaded = (args.out / "audit/modules.txt").read_text(encoding="utf-8").splitlines()
    if any(name.split(".")[0] == "Lib" for name in loaded):
        raise ValueError("Unexpected Lib module in replay environment")


if __name__ == "__main__":
    main()
