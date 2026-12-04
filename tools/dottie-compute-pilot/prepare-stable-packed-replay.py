"""Stage the exact archived Dottie row inputs with one Lean 4.35 package owner."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil


ROOT = Path(__file__).resolve().parents[2]
SUPPORT = Path(__file__).resolve().with_name("stable-packed-support.json")
MODULE = re.compile(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*\Z")
IMPORT = re.compile(r"(?m)^(?:public |private )?import[ \t]+([^\r\n]+)")
PACKAGES = {"Mathlib", "Lean", "Init", "Std", "Aesop", "Batteries", "Qq"}
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def prepare(output):
    manifest = json.loads(SUPPORT.read_text(encoding="utf-8"))
    if (manifest["lean"] != "4.35.0" or manifest["mathlib"] != MATHLIB
            or manifest["targets"] != ["DottieWitnessPairBlocks", "DottieScoreCandidates"]):
        raise ValueError("Unexpected stable Dottie proof inputs.")
    modules = manifest["modules"]
    verified = set()
    staged = []
    mathlib_imports = set()
    for row in modules:
        name = row["module"]
        path = (ROOT / row["source"]).resolve(strict=True)
        if not MODULE.fullmatch(name) or name in verified or not path.is_relative_to(ROOT):
            raise ValueError(f"Invalid source ownership for {name}.")
        data = path.read_bytes().replace(b"\r\n", b"\n")
        if sha256(data).hexdigest() != row["sha256"]:
            raise ValueError(f"The exact stable source hash differs for {name}.")
        imports = [item for line in IMPORT.findall(data.decode("utf-8-sig"))
                   for item in line.split("--", 1)[0].split()]
        if {item for item in imports if item.split(".", 1)[0] not in PACKAGES} - verified:
            raise ValueError(f"The stable source closure is out of order at {name}.")
        mathlib_imports.update(item for item in imports if item.split(".", 1)[0] == "Mathlib")
        staged.append((Path(*name.split(".")).with_suffix(".lean"), data))
        verified.add(name)
    if not set(manifest["targets"]) <= verified or len(verified) != 92:
        raise ValueError("The original witness and candidate producer require exactly 92 supplied sources.")

    output.mkdir(parents=True, exist_ok=False)
    for name, data in staged:
        destination = output / "source" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
    for name in ("lean-toolchain", "lake-manifest.json"):
        shutil.copyfile(ROOT / name, output / name)
    globs = json.dumps([row["module"] for row in modules])
    (output / "lakefile.toml").write_text(f'''name = "erh"
defaultTargets = ["DottiePackedSupport"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "{MATHLIB}"

[[lean_lib]]
name = "DottiePackedSupport"
srcDir = "source"
roots = []
globs = {globs}
moreLeanArgs = ["-j1", "-M5000", "--tstack=65536"]
''', encoding="utf-8")
    (output / "mathlib-imports.txt").write_text("\n".join(sorted(mathlib_imports)) + "\n", encoding="utf-8")
    (output / "module-order.txt").write_text("\n".join(row["module"] for row in modules) + "\n", encoding="utf-8")
    (output / "canary-sources.sha256").write_text("".join(
        f"{digest}  DottiePairedRow{row}.lean\n" for row, digest in manifest["canaryRows"].items()), encoding="ascii")
    print(f"Verified and staged {len(verified)} exact source modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    prepare(parser.parse_args().output.resolve())
