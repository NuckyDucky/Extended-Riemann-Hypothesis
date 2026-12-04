"""Assemble the original Dottie conclusion from verified Linux row certificates."""

import argparse
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile


TOOLS = Path(__file__).resolve().parent
REPO = TOOLS.parents[1]
ARCHIVES = REPO / "verification/dottie-quartic"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
CORE = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
FOUNDATION = {"propext", "Classical.choice", "Quot.sound"}
PACKAGES = {"Mathlib", "Lean", "Init", "Std", "Aesop", "Batteries", "Qq"}
IMPORTS = re.compile(r"(?m)^(?:public |private )?import[ \t]+([^\r\n]+)")
MODULE = re.compile(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*\Z")
DECLARATION = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
WINDOWS_INPUT_SHA256 = "5a6c0e8e1157cdf381f81c579441cdc72298637c33bce6bba98c177c68368bd7"
WINDOWS_VERSION = f"Lean (version 4.35.0, x86_64-w64-windows-gnu, commit {CORE}, Release)"


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def row_hashes():
    pinned = {}
    for line in (TOOLS / "stable-production-rows.sha256").read_text(encoding="ascii").splitlines():
        digest, path = line.split("  ", 1)
        pinned[Path(path).stem] = digest
    if list(pinned) != [f"DottiePairedRow{index}" for index in range(513, 16639)]:
        raise ValueError("The original source hash ledger does not cover the complete signed span.")
    return pinned


def materials():
    plan = read_json(TOOLS / "stable-production-closeout.json")
    archives = read_json(ARCHIVES / "production-assembly-sources.json")
    archive = ARCHIVES / "production-assembly-sources.zip"
    if (plan["lean"] != "4.35.0" or plan["mathlib"] != MATHLIB or plan["proofCommit"] != archives["proofCommit"]
            or archives["memberCount"] != 369 or digest(archive) != archives["zipSha256"]):
        raise ValueError("The stable closeout and original production source archive do not match.")
    sources = {}

    def record(module, contents, expected, imports):
        if module in sources or not MODULE.fullmatch(module) or sha256(contents).hexdigest() != expected:
            raise ValueError(f"Invalid exact source for {module}.")
        text = contents.decode("utf-8-sig")
        header = [name for match in IMPORTS.findall(text) for name in match.split("--", 1)[0].split()]
        if [name for name in header if name.split(".", 1)[0] not in PACKAGES] != imports:
            raise ValueError(f"The original dependency list differs for {module}.")
        sources[module] = (contents, imports, header)

    for row in plan["modules"]:
        path = (REPO / row["source"]).resolve(strict=True)
        if not path.is_relative_to(REPO):
            raise ValueError(f"Invalid repository source location {row['source']}.")
        record(row["module"], path.read_bytes().replace(b"\r\n", b"\n"), row["sha256"], row["imports"])
    with ZipFile(archive) as proof:
        if len(proof.namelist()) != 369 or set(proof.namelist()) != set(archives["members"]):
            raise ValueError("The original archive has missing or extra modules.")
        for path, row in archives["members"].items():
            stem = Path(path).stem
            if path != stem + ".lean":
                raise ValueError(f"Unexpected path in the original source archive: {path}.")
            record(stem, proof.read(path), row["sha256"], row["imports"])
    order = []
    visited = set(row_hashes())
    visiting = set()

    def visit(name):
        if name in visited:
            return
        if name in visiting or name not in sources:
            raise ValueError(f"The archived closeout closure does not resolve {name}.")
        visiting.add(name)
        for dependency in sources[name][1]:
            visit(dependency)
        visiting.remove(name)
        visited.add(name)
        order.append(name)

    for root in plan["roots"]:
        visit(root)
    if set(order) != set(sources) or len(order) != 638 or len(plan["roots"]) != 7:
        raise ValueError("The exact seven-root closeout lost one of its original source modules.")
    return plan, sources, order


def restore_support(support, objects, sources, version):
    ledger = TOOLS / "stable-packed-support.json"
    planned = {row["module"]: row["sha256"] for row in read_json(ledger)["modules"]}
    receipt = support / "support-receipt.json"
    checked = read_json(receipt)
    if (checked["inputsSha256"] != digest(ledger) or checked["compiler"] != version or checked["mathlib"] != MATHLIB):
        raise ValueError("The shared witness proof objects have a different checked identity.")
    restored = set(planned) & set(sources)
    if len(restored) != 91:
        raise ValueError("The exact closeout must reuse the 91 shared witness imports.")
    for name in sorted(restored):
        if sha256(sources[name][0]).hexdigest() != planned[name]:
            raise ValueError(f"The original closeout uses a different definition of {name}.")
        rel = Path(*name.split(".")).with_suffix(".olean")
        if rel.as_posix() not in checked["objects"]:
            raise ValueError(f"The shared object is missing for {name}.")
        for part in (rel, Path(str(rel) + ".private"), Path(str(rel) + ".server")):
            if part.as_posix() not in checked["objects"]:
                continue
            source = support / "objects" / part
            if digest(source) != checked["objects"][part.as_posix()]:
                raise ValueError(f"The shared proof input changed for {name}.")
            target = objects / part
            target.parent.mkdir(parents=True, exist_ok=True)
            os.link(source, target)
    return restored, digest(receipt)


def restore_rows(downloads, objects, version, proof, support_hash, source_commit):
    matrix = read_json(TOOLS / "stable-production-matrix.json")
    expected = row_hashes()
    accepted = set()
    for part in matrix["include"]:
        lane = downloads / f"dottie-435-rows-{part['packet']}-{part['part']}"
        receipt = read_json(lane / "receipt.json")
        if (receipt["proofCommit"] != proof or receipt["mathlib"] != MATHLIB or receipt["compiler"] != version
                or receipt.get("sharedImportsCanary") is not False
                or receipt["sourceCommit"] != source_commit or receipt["shard"] != part
                or receipt["supportReceiptSha256"] != support_hash):
            raise ValueError(f"The current completed receipt differs from its original shard: {lane.name}.")
        if list(receipt["rows"]) != [f"DottiePairedRow{n}" for n in range(part["first"], part["last"] + 1)]:
            raise ValueError(f"Wrong signed-row scope in {lane.name}.")
        replay_logs = {}
        for name, row in receipt["rows"].items():
            if (name in accepted or row["sourceSha256"] != expected[name] or set(row["axioms"]) != FOUNDATION
                    or set(row["objects"]) - {name + s for s in (".olean", ".olean.server", ".olean.private")}
                    or name + ".olean" not in row["objects"]):
                raise ValueError(f"Unexpected signed row or axioms for {name}.")
            relative = row["replayLog"]
            if Path(relative).name != relative:
                raise ValueError("Invalid signed-row replay path.")
            if relative not in replay_logs:
                log = lane / relative
                replay_logs[relative] = (digest(log), set(log.read_text(encoding="utf-8").splitlines()))
            sha, markers = replay_logs[relative]
            if row["replaySha256"] != sha or f"KERNEL_REPLAY {name}" not in markers:
                raise ValueError(f"Independent kernel receipt missing for {name}.")
            for filename, recorded in row["objects"].items():
                source = lane / "objects" / filename
                if digest(source) != recorded:
                    raise ValueError(f"The checked signed-row object changed for {filename}.")
                os.link(source, objects / filename)
            accepted.add(name)
    if accepted != set(expected):
        raise ValueError("The closeout requires all 16,126 exact row proofs from one checked Linux input set.")


def partition(sources, order):
    waiting = set(row_hashes())
    before, after = [], []
    for name in order:
        if any(dependency in waiting for dependency in sources[name][1]):
            waiting.add(name)
            after.append(name)
        else:
            before.append(name)
    if (len(before), len(after)) != (596, 42):
        raise ValueError("The original closeout must have 596 row-independent and 42 row-dependent modules.")
    return before, after


def restore_prerequisites(prerequisites, objects, context, sources, before):
    receipt = read_json(prerequisites / "accepted.json")
    if any(receipt[key] != value for key, value in context.items()) or list(receipt["modules"]) != before:
        raise ValueError("The row-independent checkpoint belongs to a different proof closure.")
    for name, record in receipt["modules"].items():
        if record["sourceSha256"] != sha256(sources[name][0]).hexdigest():
            raise ValueError(f"The checked prerequisite source changed: {name}.")
        replay_log = prerequisites / "logs" / f"{name}.replay.log"
        if (digest(replay_log) != record["replaySha256"]
                or f"KERNEL_REPLAY {name}" not in replay_log.read_text(encoding="utf-8").splitlines()):
            raise ValueError(f"The prerequisite is missing independent kernel replay: {name}.")
        if any(set(axioms) - FOUNDATION for axioms in record["axioms"].values()):
            raise ValueError(f"Unexpected prerequisite axioms for {name}.")
        rel = Path(*name.split(".")).with_suffix(".olean")
        object_names = {rel.as_posix(), rel.as_posix() + ".private", rel.as_posix() + ".server"}
        if (rel.as_posix() not in record["objects"] or set(record["objects"]) - object_names
                or record["objectSha256"] != record["objects"][rel.as_posix()]):
            raise ValueError(f"Unexpected prerequisite object paths for {name}.")
        for relative, expected in record["objects"].items():
            source = prerequisites / "objects" / relative
            if digest(source) != expected:
                raise ValueError(f"The prerequisite object changed: {relative}.")
            target = objects / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.is_file():
                if digest(target) != expected:
                    raise ValueError(f"The two stages disagree about the shared proof object: {relative}.")
            else:
                os.link(source, target)
    return receipt["modules"]


def checked_process(args, log, *, cwd, env):
    with log.open("wb") as output:
        result = subprocess.run(args, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        for line in log.read_text(encoding="utf-8", errors="replace").splitlines()[-20:]:
            print(line[:600], flush=True)
        result.check_returncode()


def check_axiom_reports(output, source, module):
    printed = len(re.findall(rb"(?m)^[ \t]*#print axioms[ \t]+", source))
    matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    reports = {decl: [word.strip() for word in axioms.split(",") if word.strip()] for decl, axioms in matches}
    if len(reports) != len(matches) or len(reports) != printed:
        raise ValueError(f"Expected {printed} distinct axiom reports for the original module {module}.")
    for declaration, axioms in reports.items():
        unexpected = set(axioms) - FOUNDATION
        if unexpected:
            raise ValueError(f"{declaration} in {module} has nonstandard axioms: {sorted(unexpected)}.")
    return reports


def verified_windows_inputs(bundle, plan, sources, before, common):
    manifest = bundle / "windows-checkpoint.json"
    if digest(manifest) != WINDOWS_INPUT_SHA256:
        raise ValueError("The checked Windows prerequisite manifest does not match the pinned transport.")
    data = read_json(manifest)
    linux_support_ledger = (TOOLS / "stable-packed-support.json").read_bytes()
    windows_support_ledger = linux_support_ledger.replace(b"\r\n", b"\n").replace(b"\n", b"\r\n")
    if data["supportSourceLedgerSha256"] != sha256(windows_support_ledger).hexdigest():
        raise ValueError("The Windows source ledger differs from the exact CRLF representation of the Linux ledger.")
    if (data["schema"] != "dottie-windows-prerequisites-v1" or data["proofCommit"] != plan["proofCommit"]
            or data["mathlib"] != MATHLIB or data["windowsCompiler"] != WINDOWS_VERSION
            or data["productionSourceArchiveSha256"] != digest(ARCHIVES / "production-assembly-sources.zip")):
        raise ValueError("The Windows source, kernel, or support graph differs.")
    records = data["modules"]
    if len(records) != data["exactModules"] or len(records) != 332 or not set(records) <= set(before) - common:
        raise ValueError("The checkpoint is not the exact row-independent Windows closure.")
    previous = {}
    for name, row in data["windowsBoundary"].items():
        if name in records or sha256(sources[name][0]).hexdigest() != row["sourceSha256"]:
            raise ValueError(f"Wrong Windows boundary source for {name}.")
        previous[name] = row["receiptSha256"]
    seen_parts, size = set(), 0
    for name, row in records.items():
        source, imports, _ = sources[name]
        files = {name + suffix for suffix in (".olean", ".olean.private", ".olean.server")}
        if (row["sourceSha256"] != sha256(source).hexdigest()
                or row["directImports"] != imports
                or row["windowsDependencies"] != {dep: previous[dep] for dep in imports}
                or not set(row["objects"]) <= files or name + ".olean" not in row["objects"]):
            raise ValueError(f"Wrong exact Windows source, import, or object family for {name}.")
        if (len(re.findall(rb"(?m)^[ \t]*#print axioms[ \t]+", source)) != len(row["axioms"])
                or any(not DECLARATION.fullmatch(decl) or set(values) - FOUNDATION
                       for decl, values in row["axioms"].items())):
            raise ValueError(f"Wrong original axiom report list for {name}.")
        for part, expected in row["objects"].items():
            path = bundle / "objects" / part
            if path.is_symlink() or digest(path) != expected:
                raise ValueError(f"Incorrect transported object bytes: {part}.")
            size += path.stat().st_size
            seen_parts.add(part)
        previous[name] = row["windowsCheckpointSha256"]
    if seen_parts != {file.name for file in (bundle / "objects").iterdir()} or size != data["objectBytes"]:
        raise ValueError("The Windows object payload is incomplete or contains extra inputs.")
    return records


def recheck_named_axioms(lean, flags, work, env, logs, name, original, windows):
    if not windows:
        return {}
    audit = work / "TransportedDottieAxioms.lean"
    body = [f"import {name}", *(f"#print axioms {decl}" for decl in windows)]
    audit.write_text("\n".join(body) + "\n", encoding="utf-8")
    log = logs / f"{name}.transport-axioms.log"
    checked_process([lean, *flags, audit], log, cwd=work, env=env)
    reports = check_axiom_reports(log.read_text(encoding="utf-8"), original, name)
    if {decl: sorted(values) for decl, values in reports.items()} != windows:
        raise ValueError(f"The Linux declarations disagree with the checked original axiom reports: {name}.")
    return reports


def run(support, work, prerequisites=None, downloads=None, prerequisite_commit=None, row_commit=None,
        windows_bundle=None):
    plan, sources, order = materials()
    before, after = partition(sources, order)
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=REPO, encoding="utf-8").strip()
    lean = Path(prefix) / "bin/lean"
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    mathlib = subprocess.check_output(["git", "-C", REPO / ".lake/packages/mathlib", "rev-parse", "HEAD"],
                                     encoding="utf-8").strip()
    if CORE not in version or mathlib != MATHLIB:
        raise ValueError("The assembled certificate requires the pinned 4.35 Linux compiler and Mathlib.")
    if windows_bundle is not None and version != (
            f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {CORE}, Release)"):
        raise ValueError("Transported proofs require the exact official x86_64 Linux release.")
    packages = (REPO / ".lake/packages").resolve()
    objects, inputs, logs = (work / piece for piece in ("objects", "sources", "logs"))
    for directory in (objects, inputs, logs):
        directory.mkdir(parents=True, exist_ok=False)
    row_objects = work / "checked-rows"
    row_objects.mkdir()
    common, support_hash = restore_support(support, objects, sources, version)
    transported = verified_windows_inputs(windows_bundle, plan, sources, before, common) if windows_bundle else {}
    context = {"sourceCommit": os.environ["GITHUB_SHA"], "lean": version, "mathlib": mathlib,
               "proofCommit": plan["proofCommit"], "supportReceiptSha256": support_hash}
    if prerequisites is None:
        checked = {}
        tasks = before
    else:
        prerequisite_context = {**context, "sourceCommit": prerequisite_commit or context["sourceCommit"]}
        checked = restore_prerequisites(prerequisites, objects, prerequisite_context, sources, before)
        restore_rows(downloads, row_objects, version, plan["proofCommit"], support_hash,
                     row_commit or context["sourceCommit"])
        tasks = after
    libraries = sorted(p / ".lake/build/lib/lean" for p in packages.iterdir() if (p / ".lake/build/lib/lean").is_dir())
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=prefix,
               LEAN_PATH=os.pathsep.join(str(p) for p in (objects, row_objects, *libraries)))
    replay_driver = REPO / "verification/quartic-kernel/stable-linux/ReplayOne.lean"
    for position, name in enumerate(tasks, 1):
        print(f"[{position}/{len(tasks)}] build and independently replay {name}", flush=True)
        rel = Path(*name.split("."))
        source, obj = (inputs / rel).with_suffix(".lean"), (objects / rel).with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(sources[name][0])
        log, replay_log = logs / f"{name}.build.log", logs / f"{name}.replay.log"
        max_mb = "-M11000" if "Production" in name or name in plan["roots"] else "-M8000"
        flags = ["-j1", max_mb, "--tstack=65536"]
        reports = {}
        if name in transported:
            for part in transported[name]["objects"]:
                os.link(windows_bundle / "objects" / part, objects / part)
        elif name not in common:
            checked_process([lean, *flags, f"--root={inputs}", "-o", obj, source], log, cwd=work, env=env)
            reports = check_axiom_reports(log.read_text(encoding="utf-8"), sources[name][0], name)
        checked_process([lean, *flags, replay_driver], replay_log, cwd=work,
                        env=dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj)))
        if f"KERNEL_REPLAY {name}" not in replay_log.read_text(encoding="utf-8").splitlines():
            raise ValueError(f"Independent replay did not report the exact closeout module {name}.")
        if name in transported:
            reports = recheck_named_axioms(lean, flags, work, env, logs, name, sources[name][0],
                                            transported[name]["axioms"])
        parts = [obj, Path(str(obj) + ".private"), Path(str(obj) + ".server")]
        checked[name] = {"sourceSha256": digest(source), "objectSha256": digest(obj),
                         "objects": {part.relative_to(objects).as_posix(): digest(part) for part in parts if part.is_file()},
                         "replaySha256": digest(replay_log),
                         "axioms": reports}
        if name in transported:
            if checked[name]["objects"] != transported[name]["objects"]:
                raise ValueError(f"The replayed Windows input was overwritten: {name}.")
            checked[name]["windowsCheckpointSha256"] = transported[name]["windowsCheckpointSha256"]
            if reports:
                checked[name]["linuxAxiomLogSha256"] = digest(logs / f"{name}.transport-axioms.log")
    if prerequisites is None:
        evidence = {**context, "modules": checked}
        if windows_bundle:
            evidence["transport"] = {"windowsInputManifestSha256": WINDOWS_INPUT_SHA256,
                                     "windowsCompiler": WINDOWS_VERSION, "linuxKernelReplayed": len(transported)}
    else:
        if set(checked) != set(order):
            raise ValueError("The two stages did not cover the exact original closeout.")
        evidence = {**context, "checkedModules": len(order), "signedRows": 16126,
                    "prerequisiteSourceCommit": prerequisite_commit or context["sourceCommit"],
                    "rowSourceCommit": row_commit or context["sourceCommit"],
                    "roots": {name: checked[name] for name in plan["roots"]}}
    (work / "accepted.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("action", choices=("plan", "mathlib-imports", "prerequisites", "replay"))
    arg.add_argument("--downloads", type=Path)
    arg.add_argument("--support", type=Path)
    arg.add_argument("--work", type=Path)
    arg.add_argument("--prerequisites", type=Path)
    arg.add_argument("--prerequisite-commit")
    arg.add_argument("--row-commit")
    arg.add_argument("--windows-bundle", type=Path)
    options = arg.parse_args()
    if options.windows_bundle and options.action != "prerequisites":
        arg.error("--windows-bundle is only valid when creating a new Linux prerequisite receipt.")
    if options.action == "replay":
        if any(path is None for path in (options.downloads, options.support, options.work, options.prerequisites)):
            arg.error("replay requires --downloads, --support, --work and --prerequisites")
        for source_commit in (options.prerequisite_commit, options.row_commit):
            if source_commit is not None and not re.fullmatch(r"[0-9a-f]{40}", source_commit):
                arg.error("Artifact source commits must be full Git hashes.")
        run(options.support.resolve(), options.work.resolve(), options.prerequisites.resolve(),
            options.downloads.resolve(), options.prerequisite_commit, options.row_commit)
    elif options.action == "prerequisites":
        if options.support is None or options.work is None:
            arg.error("prerequisites requires --support and --work")
        bundle = options.windows_bundle.resolve() if options.windows_bundle else None
        run(options.support.resolve(), options.work.resolve(), windows_bundle=bundle)
    else:
        plan, sources, order = materials()
        if options.action == "mathlib-imports":
            print("\n".join(sorted({name for _, _, header in sources.values() for name in header
                                    if name.split(".", 1)[0] == "Mathlib"})))
        else:
            before, after = partition(sources, order)
            print(f"Verified {len(before)} row-independent and {len(after)} row-dependent closeout sources for seven endpoints.")
