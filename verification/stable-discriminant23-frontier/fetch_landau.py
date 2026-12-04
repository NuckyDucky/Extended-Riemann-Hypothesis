"""Fetch authenticated source scopes from the pinned upstream checkout."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
from tempfile import NamedTemporaryFile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MANIFEST = HERE / "area-inputs.json"
UPSTREAM = "Deicyde/riemann-hypothesis"
PIN = "ba2a065656ec7c638baa601994de3e0245ff6665"


def original_bytes(source, checkout):
    if checkout is not None:
        return subprocess.check_output(["git", "-C", checkout, "show", f"{PIN}:{source}"])
    url = f"https://raw.githubusercontent.com/{UPSTREAM}/{PIN}/{source}"
    with urlopen(url, timeout=30) as response:
        return response.read(1024 * 1024 + 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=MANIFEST, help="Select a pinned proof source scope.")
    parser.add_argument("--from-checkout", type=Path, help="Reuse the original pinned Git objects locally.")
    options = parser.parse_args()
    manifest = json.loads(options.manifest.read_text(encoding="utf-8"))
    name_patterns = {
        "landau": r"Development\.AutomorphicArithmetic\.DedekindLFunctions(?:\.[A-Za-z0-9_]+)+",
        "gaussian-formalism": r"Formalism(?:\.[A-Za-z0-9_]+)+",
    }
    family = manifest.get("moduleFamily", "landau")
    if family not in name_patterns:
        raise ValueError("Unexpected pinned module family.")
    upstream = manifest["upstream"]
    if (upstream["repository"], upstream["commit"], upstream["sourceDir"]) != (
            UPSTREAM, PIN, ".lake/verified-source/landau"):
        raise ValueError("Unexpected Landau repository, commit, or source directory.")
    folder = ROOT / upstream["sourceDir"]
    if os.name == "nt":
        folder = Path("\\\\?\\UNC\\" + str(folder)[2:]) if folder.drive.startswith("\\\\") else Path("\\\\?\\" + str(folder))
    ready = []
    names = set()
    for proof in manifest["upstreamProofs"]:
        name = proof["module"]
        if not re.fullmatch(name_patterns[family], name):
            raise ValueError(f"Bad upstream module: {name}")
        relative = PurePosixPath(*name.split(".")).with_suffix(".lean")
        source = PurePosixPath("src") / relative
        if source.as_posix() != proof["source"] or name in names:
            raise ValueError(f"Unexpected or repeated source path: {name}")
        names.add(name)
        expected = proof["sourceSha256"]
        compatibility = proof.get("compatibility")
        stable_expected = compatibility["stableSha256"] if compatibility is not None else expected
        destination = folder / relative
        raw = destination.read_bytes() if destination.is_file() else None
        if raw is not None and sha256(raw).hexdigest() == stable_expected:
            ready.append((destination, raw))
            continue
        if raw is None or sha256(raw).hexdigest() != expected:
            raw = original_bytes(str(source), options.from_checkout)
        if sha256(raw).hexdigest() != expected:
            raise ValueError(f"Upstream source digest mismatch: {source}")
        if compatibility is not None:
            for change in compatibility["replacements"]:
                before = change["before"].encode("utf-8")
                after = change["after"].encode("utf-8")
                if not before or raw.count(before) != 1:
                    raise ValueError(f"Expected one exact compatibility edit location: {source}")
                raw = raw.replace(before, after, 1)
            if sha256(raw).hexdigest() != stable_expected:
                raise ValueError(f"Materialized compatibility digest mismatch: {source}")
        ready.append((destination, raw))
    for destination, raw in ready:
        if destination.is_file() and destination.read_bytes() == raw:
            continue
        destination.parent.mkdir(parents=True, exist_ok=True)
        with NamedTemporaryFile(dir=destination.parent, delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(raw)
        try:
            temporary.replace(destination)
        finally:
            temporary.unlink(missing_ok=True)
    family_label = "Landau" if family == "landau" else "Alpöge Formalism"
    print(f"Authenticated {len(ready)} pinned {family_label} sources.")


if __name__ == "__main__":
    main()
