"""Resolve the centered prime cells and optional sixth test against Lean 4.37."""

import argparse
import importlib.util
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
EXTRA = HERE.parent / "extra-owners"
TESTS = Path("verification/liu-cylinder/research/hankel")
ROOTS = ["FiveVisits"]
SIX_ROOTS = ["SixVisits"]
EXCLUDED = {"Lib", "OAI", "OpenAI"}
TAILS = "Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.landauTails"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_bytes(root, path):
    src = (root / path).resolve(strict=True)
    if not src.is_relative_to(root):
        raise ValueError(f"Source outside its declared directory: {path}")
    return src.read_bytes().replace(b"\r\n", b"\n")


def source_plan(landau, six=False):
    vendor = load("vendor_check", HERE.parent / "check.py")
    base = vendor.base
    owners = base.owners(True)
    manual = ["FourVisits", "FiveVisits"]
    if six:
        manual.extend(SIX_ROOTS)
    for name in manual:
        path = TESTS / base.module_path(name)
        if owners.setdefault(name, path) != path:
            raise ValueError(f"Multiple owners of {name}")
    external = json.loads((HERE / "external.json").read_bytes())
    if len(external) != 16 or external.keys() & owners.keys():
        raise ValueError("Unexpected external source list or overlapping owners")
    landau = landau.resolve(strict=True)
    extra = load("extra_sources", EXTRA / "materialize.py").sources(ROOT)
    extra_paths = json.loads((EXTRA / "paths.json").read_bytes())
    _, cft = vendor.load_sources("class-field-theory", None)
    order = {}
    visiting = set()

    def source(name):
        rel = base.module_path(name)
        if name in external:
            data = read_bytes(landau, rel)
            if vendor.sha(data) != external[name]:
                raise ValueError(f"Upstream digest mismatch for {name}")
            if name == TAILS:
                old = b"sdiff_subset.eventuallyLE"
                if data.count(old) != 1:
                    raise ValueError("Unexpected landauTails source")
                data = data.replace(old, b"(Filter.Eventually.of_forall fun _ hv => hv.1)")
            return data
        path = owners[name]
        if name in cft:
            if path != Path("vendor/class-field-theory/Lean4") / rel:
                raise ValueError(f"Unexpected class field theory owner of {name}")
            return cft[name]
        if name in extra:
            if extra_paths[name] != path.as_posix():
                raise ValueError(f"Unexpected owner of {name}")
            return extra[name]
        if path.parts[:2] == ("vendor", "openai-math"):
            raise ValueError(f"Excluded path {path}")
        return read_bytes(ROOT, path)

    def visit(name):
        top = name.split(".", 1)[0]
        if top in base.UPSTREAM or name in order:
            return
        if top in EXCLUDED or name in visiting:
            raise ValueError(f"Excluded import or cycle at {name}")
        visiting.add(name)
        data = source(name)
        for line in base.IMPORT.findall(data.decode("utf-8-sig")):
            for dep in line.split("--", 1)[0].split():
                visit(dep)
        visiting.remove(name)
        order[name] = data

    for root in (SIX_ROOTS if six else ROOTS):
        visit(root)
    if external.keys() - order.keys():
        raise ValueError("Unused external sources")
    return vendor, order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--landau-root", type=Path, required=True, help="Pinned upstream src directory")
    parser.add_argument("--package-root", type=Path, help="Existing Lean 4.37 package workspace")
    parser.add_argument("--six", action="store_true", help="Include the conditional painted test")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="Check all sources without running Lean")
    mode.add_argument("--out", type=Path, help="Fresh directory for build and replay")
    args = parser.parse_args()
    vendor, order = source_plan(args.landau_root, args.six)
    hashes = {name: vendor.sha(data) for name, data in order.items()}
    expected = json.loads((HERE / "closure.json").read_bytes())
    if args.six:
        delta = json.loads((HERE / "six-extra.json").read_bytes())
        if expected.keys() & delta.keys():
            raise ValueError("Sixth-test sources overlap the base closure")
        expected.update(delta)
    if hashes != expected:
        raise ValueError("Source closure differs from the recorded LF hashes")
    if args.plan:
        print(json.dumps(hashes, indent=2))
        return
    if not args.package_root:
        parser.error("--out requires --package-root")
    roots = SIX_ROOTS if args.six else ROOTS
    vendor.build_group("centered-cells", roots, order, args.package_root, args.out)
    loaded = (args.out / "audit/modules.txt").read_text(encoding="utf-8").splitlines()
    if any(name.split(".", 1)[0] in EXCLUDED for name in loaded):
        raise ValueError("Excluded module in replay environment")


if __name__ == "__main__":
    main()
