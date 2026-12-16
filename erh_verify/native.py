"""Fetch the published MIT sources and exercise the upstream LeanLink dependency walk."""
import os
from pathlib import Path
import shutil
import subprocess
import zipfile

from .toolchain import fetch

SOURCES = {
    "LeanLink": ("fc0d5c0a61eb35010a9c18e0f78cb729cee03f9d",
                 "79ba46f284c8664094e4143748ac152994b6d7f56ee8cbf0d68a5993350469ca"),
    "TypeTheory": ("05a520e4aafa0c5b94c6bd9452c355ac41b3072f",
                   "9c7af2bf91e4ca552bf65910695487dc93bd61b3c5e4c13c9a80d06b77ae299b"),
}


def source(name, work):
    commit, digest = SOURCES[name]
    print(f"Fetching {name} at {commit}", flush=True)
    archive = work / (name + ".zip")
    fetch(f"https://codeload.github.com/WolframInstitute/{name}/zip/{commit}", archive, digest)
    with zipfile.ZipFile(archive) as z:
        z.extractall(work)
    return work / f"{name}-{commit}"


def bridge(root, project, env, work, lean, lake):
    link = source("LeanLink", work)
    native = link / "Native"
    build = dict(env, LEAN_PATH=str(native / ".lake/build/lib/lean"))
    subprocess.run([lake, "build", "LeanLink"], cwd=native, env=env, check=True)
    subprocess.run([lean, "--run", root / "standalone/Bridge.lean",
                    project / ".lake/build/lib/lean"], cwd=native, env=build, check=True)
    return link
