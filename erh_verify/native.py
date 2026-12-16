"""Fetch the published MIT sources and exercise the upstream LeanLink dependency walk."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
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


def build_sources(root, project, env, work, lean, lake):
    link = bridge(root, project, env, work, lean, lake)
    theory = source("TypeTheory", work) / "TypeTheory"
    engine = Path(env.get("ERH_WOLFRAM_ROOT", r"C:\Program Files\Wolfram Research\Wolfram Engine\15.0"))
    headers = engine / "SystemFiles/IncludeFiles/C"
    if not (headers / "WolframLibrary.h").is_file():
        raise ValueError("Set ERH_WOLFRAM_ROOT to the Engine 15.0 installation directory")
    gcc = shutil.which("gcc", path=env["PATH"])
    if not gcc:
        raise ValueError("Need x64 MinGW gcc on PATH for --source")
    prefix = subprocess.check_output([lean, "--print-prefix"], env=env, text=True).strip()
    build = work / "build"
    subprocess.run(["cmake", "-S", link / "Native/shim", "-B", build, "-G", "Ninja",
                    "-DCMAKE_C_COMPILER=" + Path(gcc).as_posix(), "-DCMAKE_BUILD_TYPE=Release",
                    "-DLEAN_HOME=" + Path(prefix).as_posix(), "-DWL_INCLUDE=" + headers.as_posix(),
                    "-DWL_SYSID=Windows-x86-64"], cwd=work, env=env, check=True)
    subprocess.run(["cmake", "--build", build, "--target", "LeanLinkShim", "-j", "2"],
                   cwd=work, env=env, check=True)
    if not (link / "LeanLink/LibraryResources/Windows-x86-64/libLeanLinkShim.dll").is_file():
        raise ValueError("Missing compiled LeanLink shim")
    env["ERH_LEANLINK"] = str(link / "LeanLink")
    env["ERH_TYPETHEORY"] = str(theory)


def full(root, project, env, work, lean, lake, args):
    closure = root / "wolfram/Verification/closure"
    env = env.copy()
    for key in ("ERH_LEANLINK", "ERH_TYPETHEORY", "ERH_DRIVER"):
        env.pop(key, None)
    if args.source:
        build_sources(root, project, env, work, lean, lake)
    # Restrict the optional entitlement to the licensed steps.
    if args.entitlement:
        env["WOLFRAMSCRIPT_ENTITLEMENTID"] = os.environ["WOLFRAMSCRIPT_ENTITLEMENTID"]
    if args.library:
        library = args.library.resolve()
    else:
        library = work / "Library/Windows-x86-64"
        library.mkdir(parents=True)
        driver = work / "Compile.wls"
        shutil.copyfile(closure / "Compile.wls", driver)
        print("Compiling the TypeTheory checker...", flush=True)
        subprocess.run(["wolframscript", "-local", "-file", closure / "Bootstrap.wls"],
                       env=dict(env, ERH_DRIVER=str(driver)), cwd=work, check=True,
                       stdin=subprocess.DEVNULL, timeout=3600)
    output = args.out.resolve() if args.out else Path.cwd() / time.strftime("erh-result-%Y%m%d-%H%M%S")
    print("New Wolfram result directory:", output, flush=True)
    subprocess.run([sys.executable, "-I", "-B", closure / "replay.py", "full",
                    "--project", project, "--library", library, "--out", output,
                    "--rebuilt", "--single-module", "--minutes", "210"],
                   cwd=work, env=env, check=True)
