"""Private, checksum-pinned Lean distribution. No Elan or system changes."""
import hashlib
import os
from pathlib import Path
import platform
import shutil
import sys
import tempfile
import time
import urllib.request
import zipfile

DIGESTS = {
    "windows": "5fc033e93e1a7bc59c5ebf311103d2c9cd18d4b3eddda4ffa3414e8adb0ef79e",
    "linux": "c8531faaa4a93d5a4dae0c742cbc1bd42a2993594d02f93a9d629ebf299fb2c8",
    "linux_aarch64": "ffdfdbe00c975e3f31880fcb636135f6bec806d569583dcb280f5a68b6873e05",
    "darwin": "67002270b63c6cb12d6024fd00a38aa1e5fc9dc9b6c91cd3bd6f5aa34ed333ef",
    "darwin_aarch64": "55132a570e3dfc6203626944b262793c0f0f6a8230c0d09344a06ac992fac4a9",
}


def system():
    osname = {"win32": "windows", "darwin": "darwin", "linux": "linux"}.get(sys.platform)
    arch = platform.machine().lower()
    if arch in ("arm64", "aarch64") and osname in ("darwin", "linux"):
        return osname + "_aarch64"
    if arch in ("amd64", "x86_64") and osname:
        return osname
    raise ValueError("Unsupported platform. Supply LEAN435_BIN for an installed toolchain.")


def fetch(url, path, expected):
    for attempt in range(3):
        try:
            h = hashlib.sha256()
            with urllib.request.urlopen(url, timeout=90) as response, path.open("wb") as out:
                count = 0
                while data := response.read(1024 * 1024):
                    count += len(data)
                    if count > 1_100_000_000:
                        raise ValueError("Oversized toolchain")
                    if count % (128 << 20) < len(data):
                        print(f"Downloaded {count >> 20} MiB", flush=True)
                    h.update(data)
                    out.write(data)
            if h.hexdigest() != expected:
                raise ValueError("Lean archive SHA-256 mismatch")
            return
        except OSError:
            if attempt == 2:
                raise
            time.sleep(3)


def download(work):
    tag = system()
    stem = f"lean-4.35.0-{tag}"
    archive = work / "lean.zip"
    print(f"Fetching {stem} from the official Lean release (~900 MB)...", flush=True)
    fetch(f"https://github.com/leanprover/lean4/releases/download/v4.35.0/{stem}.zip",
          archive, DIGESTS[tag])
    print("SHA-256 verified. Unpacking Lean...", flush=True)
    with zipfile.ZipFile(archive) as z:
        for member in z.infolist():
            dest = Path(z.extract(member, work))
            if os.name != "nt" and not member.is_dir() and member.external_attr >> 16 & 0o111:
                dest.chmod(0o755)
    archive.unlink()
    return work / stem / "bin"
