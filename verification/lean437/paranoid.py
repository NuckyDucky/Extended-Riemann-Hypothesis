"""Optional Linux milestone audit of the same Lean objects used for replay."""
import hashlib
import json
from pathlib import Path
import subprocess
import time


KERNELS = {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"}


def verify_export(file, theorems, compiler):
    """Check the Lean 4.37 export contains declarations, not just references to names."""
    names, seen = {0: ""}, set()
    with file.open("rb") as stream:
        if json.loads(next(stream))["meta"]["lean"]["githash"] != compiler:
            raise ValueError("Export was made by a different Lean compiler")
        for line in stream:
            if line.startswith(b'{"in":'):
                data = json.loads(line)
                if "str" in data:
                    pre, text = data["str"]["pre"], data["str"]["str"]
                    if pre in names:
                        names[data["in"]] = (names[pre] + "." if pre else "") + text
            elif line.startswith(b'{"thm":'):
                key = json.loads(line)["thm"]["name"]
                if key in names:
                    seen.add(names[key])
    missing = theorems - seen
    if missing:
        raise ValueError(f"Missing public theorems in export: {sorted(missing)[:10]}")
    return len(seen)


def accepted(data):
    report = data.get("report", {})
    kernels = report.get("kernel_reports", {})
    return (data.get("judgement") == "accepted" and data.get("sandboxed") is True
            and report.get("check_axioms", {}).get("judgement") == "success"
            and set(kernels) == KERNELS
            and all(item.get("judgement") == "success" for item in kernels.values()))


def audit(build, logs, env, roots, compiler):
    start = time.monotonic()
    export = build.parent / "milestone.ndjson"
    names = set((logs / "theorems.txt").read_text(encoding="utf-8").splitlines())
    if not names:
        raise ValueError("No public theorems to audit")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=build, env=env, text=True)
    exporter = Path(prefix.strip()) / "bin" / "leanexport"
    with export.open("wb") as out:
        subprocess.run([exporter, *roots, "--", *sorted(names)], stdout=out, check=True,
                       cwd=build, env=env)
    count = verify_export(export, names, compiler)
    with export.open("rb") as src:
        digest = hashlib.file_digest(src, "sha256").hexdigest()
    metadata = {"sha256": digest, "bytes": export.stat().st_size, "requested": len(names),
                "exported_with_dependencies": count, "roots": roots}
    print(f"Milestone export {metadata}", flush=True)
    report = logs / "paranoid.json"
    with report.open("wb") as out, (logs / "paranoid.stderr").open("wb") as err:
        result = subprocess.run(["/usr/bin/time", "-v", "-o", str(logs / "resources.txt"),
                                 "lake", "check", "--paranoid", "--json",
                                 "--from-export", str(export)],
                                cwd=build, env=env, stdout=out, stderr=err)
    metadata["seconds_including_export"] = round(time.monotonic() - start, 2)
    (logs / "export.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print((logs / "resources.txt").read_text(encoding="utf-8"), flush=True)
    if result.returncode:
        print((logs / "paranoid.stderr").read_text(encoding="utf-8")[-2500:])
        print(report.read_text(encoding="utf-8")[-2500:])
        result.check_returncode()
    data = json.loads(report.read_text(encoding="utf-8"))
    if not accepted(data):
        raise ValueError("Expected sandboxed axiom approval and success from all six checkers")
    print("Accepted by " + ", ".join(sorted(KERNELS)), flush=True)
