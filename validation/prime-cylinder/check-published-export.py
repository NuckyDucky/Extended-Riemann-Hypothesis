"""Verify the published compact proof export with the field project's own Lean kernel."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess


SHA256 = "ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b"
SIZE = 5_172_274_528
PIN = "470d5ce1400764999581fd26d5d72b00d990b0f4"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="uncompressed compact-solution.ndjson")
    parser.add_argument("--lean-bin", type=Path, required=True, help="directory containing lean and leanchecker")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    suffix = ".exe" if os.name == "nt" else ""
    version = subprocess.check_output(
        [str(args.lean_bin / ("lean" + suffix)), "--version"], text=True).strip()
    if PIN not in version:
        raise SystemExit("Wrong field kernel: " + version)
    if args.export.stat().st_size != SIZE:
        raise SystemExit("Wrong uncompressed export size.")
    with args.export.open("rb") as data:
        digest = hashlib.file_digest(data, "sha256").hexdigest()
    if digest != SHA256:
        raise SystemExit("Hash mismatch: " + digest)
    checked = subprocess.run([str(args.lean_bin / ("leanchecker" + suffix)), "--from-export", str(args.export)],
                             capture_output=True, text=True, check=True)
    if "Lean default kernel accepts the solution" not in checked.stdout:
        raise SystemExit("Missing successful kernel verdict.")
    result = f"{version}\nExport size {SIZE}\nSHA256 {digest}\n{checked.stdout.strip()}\n"
    if args.receipt:
        args.receipt.write_text(result, encoding="utf-8")
    print(result, end="")


if __name__ == "__main__":
    main()
