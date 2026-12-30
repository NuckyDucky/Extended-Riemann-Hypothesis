"""Cross-check the recorded route comparison, import warnings and direct callers.

The observed counts and graph IDs are local measurements. This reads public
evidence only. No catalogue instance or compiler is invoked.
"""
import csv
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ORB = HERE.parents[2] / "verification/liu-cylinder/research/prime-orb"


def require(condition, name):
    if not condition:
        raise ValueError(name)


def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def membership(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        return {r["declaration"]: r["owner"] for r in csv.DictReader(f, delimiter="\t")
                if r["PrimeOrb.Integer.pair"] == "1"}


def compare(obs, audits):
    for flag in ("both_graphs_complete", "same_toolchain_pin", "same_normalized_tree",
                 "same_printed_statement"):
        require(obs[flag], flag)
    data = obs["routes"]
    require(data["complete"] and not data["traversal_truncated"], "route coverage")
    require(data["module_prefix"] == audits["tensor_prefix"], "owner prefix")
    left = membership(ORB / "Direct.tsv")
    right = membership(HERE / "PriceSets.tsv")
    for k, name, owners in (("left", "ReturnProbe", left), ("right", "DirectProbe", right)):
        side = data[k]
        md = audits["groups"][name]
        require(side["reached_includes_root"] is True, "comparison convention")
        require(side["revision"] == audits["revision"] and side["module"] == name, name)
        require(side["name"] == "PrimeOrb.Integer.pair" and side["matched"] == len(owners), k)
        require(side["graph_sha256"] == md["graph_sha256"] and side["import_group"] == md["group"], k)
        require(side["graph_complete"] and not side["truncated"] and side["unowned"] == 0
                and side["missing_count"] == 0 and side["reached"] == 93550, k)
    require(data["added"]["count"] == data["removed"]["count"] == 0, "name changes")
    changes = {x["name"]: x for x in data["changes"]}
    require(len(changes) == len(data["changes"]) == data["reassigned"]["count"] == 6, "owner count")
    require(data["reassigned"]["entered_filter"] == 1 and data["reassigned"]["left_filter"] == 0,
            "filter crossing")
    require(data["output_truncated"] and sum(x["route_sample"] for x in changes.values()) == 4,
            "displayed samples")
    require(set(changes) == {n for n in set(left) | set(right) if left.get(n) != right.get(n)}, "owner diff")
    for name, x in changes.items():
        for k, owners in (("left_owner", left), ("right_owner", right)):
            expected = x[k] if x[k].startswith(data["module_prefix"]) else None
            require(owners.get(name) == expected, name)
    require(right.keys() - left.keys() == {"AddMonoidHom.mk.congr_simp"}, "new attribution")
    print("Integer pair", len(left), "to", len(right), "with six owner changes, one entering Tensor.")


def imports(obs, audits):
    joint, test = obs["joint"], obs["filename"]
    for example in (joint, test):
        require(example["selected"] == len(example["modules"]) == 2, "selection")
        require(example["coverage"] == "complete" and not example["truncated"], "coverage")
        require(example["collision_count"] == 0 and not example["warnings_truncated"], "filename check")
        require(len({m["output"] for m in example["modules"]}) == 2, "distinct outputs")
    require(joint["state"] == "review_names" and joint["overlap"]["count"] == 213, "overlap")
    for module in joint["modules"]:
        require(module["revision"] == audits["revision"], "joint revision")
        require(module["source_sha256"] == audits["groups"][module["module"]]["source_sha256"], "source")
    require(test["modules"][0]["source_sha256"] == digest(ORB / "orb-arithmetic27/OrbDirect.lean"), "old")
    require(test["warnings"] == [dict(kind="preview_filename", filename="OrbDirect.lean",
            source_sha256=digest(ORB / "comparison/OrbDirectPair.lean"))], "preview warning")
    print("213 shared spellings. The preview warning matches the renamed source byte for byte.")


def paths(obs, audits):
    root = obs["direct"]
    require(root["revision"] == audits["revision"] and root["name"] == "PrimeOrb.Direct.pair", "root")
    require(root["graph_complete"] and root["graph_axiom_policy"] == "pass", "graph")
    require(root["graph_sha256"] == audits["groups"]["DirectProbe"]["graph_sha256"], "digest")
    require(not root["truncated"] and root["missing_count"] == 0 and root["reached"] == 93602, "walk")
    require(root["required_status"] == "found" and root["forbidden_status"] == "absent_in_graph", "policy")
    require(set(root["graph_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}, "axioms")
    counted = load(HERE / "Producer.json")["counts"][root["name"]]
    require(root["reached_includes_root"] is False and root["reached"] == counted["reached_excluding_root"],
            "audit convention")
    expected = counted["all_reached_direct_callers"]
    targets = root["target_paths"]["targets"]
    require(set(targets) == set(load(HERE / "Audit.json")["queried_names"]), "watched")
    for target, row in targets.items():
        require(not row["traversal_truncated"] and not row["output_truncated"], target)
        parents = expected.get(target, [])
        require(row["reachable"] is bool(parents), target)
        require(row["incoming_count"] == len(row["incoming"]) == len(parents), target)
        require({p["parent"] for p in row["incoming"]} == set(parents), target)
        for p in row["incoming"]:
            require(p["path"][0] == root["name"] and p["path"][-2:] == [p["parent"], target], "path")
            require("PrimeOrb.Descent.descend" in p["path"], "descent")
    callers = obs["callers"]
    require(obs["supplied_name"] == "FieldTarget.RootedPrice.obstruction", "name")
    require(len(callers) == obs["caller_count"] == 8, "caller count")
    names = {"PrimeOrb.Schedule.obstruction": {"ReturnProbe", "DirectProbe", "CloseProbe"},
             "PrimeOrb.Digits.equiv": {"EquivProbe", "ErasureProbe", "MatchProbe", "RowsProbe", "TileProbe"}}
    require({(r["name"], r["module"]) for r in callers} ==
            {(n, m) for n, ms in names.items() for m in ms}, "caller modules")
    require(all(r["revision"] == audits["revision"] and r["edge"] == "value_only" for r in callers), "edge")
    print("Direct pair has two incoming routes to Fit and one to dyadic.")
    print("Eight occurrences of two direct callers of the older obstruction implication.")


def histories():
    folder = ORB / "review-evidence"
    left, right, joint = [load(folder / (k + ".json")) for k in ("ordered23-merged", "grand-rh", "joint")]
    a, b, c = [r["modules"] for r in (left, right, joint)]
    require(len(a) == 14 and len(b) == 48 and len(c) == 59 and joint["returncode"] == 0, "histories")
    require(a.keys() & b.keys() == {"Family", "CyclicPlane", "PerrinFrame"}, "overlap")
    require(a.keys() | b.keys() == c.keys(), "joint coverage")
    require(sorted(joint["imports"].splitlines()) == sorted("import " + name for name in c), "imports")
    for rec in (left, right):
        require(rec["lean"] == joint["lean"] and rec["mathlib"] == joint["mathlib"], "pins")
        for key, row in rec["modules"].items():
            require(row["status"] == "passed" and row["sha256"] == c[key][0], key)
    print("59 modules in the joint import. Three shared sources have matching hashes.")


if __name__ == "__main__":
    observations = load(HERE / "EngineRoutes.json")
    all_checks = load(HERE / "AllChecks.json")
    compare(observations, all_checks)
    imports(observations, all_checks)
    paths(observations, all_checks)
    histories()
