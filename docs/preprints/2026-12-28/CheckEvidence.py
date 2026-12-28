"""Check the published observations and the set comparisons in the paper.

Use Python 3.11+ from any directory. Reads only the accompanying files.
These consistency checks do not extract dependencies or invoke the Lean kernel.
"""
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORB = HERE.parents[2] / "verification/liu-cylinder/research/prime-orb"


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def table(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    audit = json.loads((HERE / "Audit.json").read_text(encoding="utf-8"))
    probes = json.loads((HERE / "EngineChecks.json").read_text(encoding="utf-8"))
    modules = audit["modules"]
    check(probes["revision"] == audit["revision"] and not audit["replayed"], "wrong evidence boundary")
    cases = {c["case"]: c for c in probes["cases"]}
    ready = {"ready", "first_copy", "second_copy", "matching", "choose"}
    check(len(probes["cases"]) == 7 and set(cases) == ready | {"wrong_source", "refresh"}, "test coverage")
    for name, c in cases.items():
        check(c["audit_passed"] is None and c["safe_to_start_audit"] is (name in ready), name)
        check(c["loaded_revision"] == audit["revision"] and c["loaded_match"], name)
        check(c["source_sha256"] == c["checked_source_sha256"] and c["receipt"] == "matched", name)
        check((c["input_sha256"] == c["source_sha256"]) == (name != "wrong_source"), name)
        if name in ready:
            check(c["state"] == "complete" and c["graph_state"] == "ready", name)
            mod = c["selection"]["module"]
            if mod in modules:
                check(c["graph_sha256"] == modules[mod]["graph_sha256"], name)
                check(c["source_sha256"] == modules[mod]["source_sha256"], name)
                check(c["selection"]["group"] == modules[mod]["group"], name)
    r, ok = cases["refresh"], cases["ready"]
    check(r["state"] == "pending" and r["staged"] == r["loaded_modules"] == 31, "pending")
    check(r["prior_graph_verified"] is False and r["prior_graph"] == ok["graph_sha256"], "prior graph")
    check(ok["reused_graph_sha256"] == ok["graph_sha256"], "reused graph")
    check(cases["wrong_source"]["state"] == "stale", "wrong-source control")
    c1, c2 = cases["first_copy"], cases["second_copy"]
    check(c1["root"] == c2["root"] == "PrimeOrb.Integer.seventh", "name")
    for field in ("id", "module", "group"):
        check(c1["selection"][field] != c2["selection"][field], field)
    print("Workflow records agree. Readiness stayed distinct from the audit.")

    results = {}
    for m in modules.values():
        for name, row in m["results"].items():
            check(name not in results and row["graph_complete"] and not row["truncated"], name)
            check(row["missing_count"] == 0 and row["graph_axiom_policy"] == "pass", name)
            check(set(row["graph_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}, name)
            check("sorryAx" not in row["forbidden_paths"], name)
            results[name] = row
    check(len(results) == 12, "audit total")
    paths = results["PrimeOrb.Direct.pair"]["forbidden_paths"]
    check(set(paths) == {"FieldTarget.AxisResidue.dyadic", "FieldTarget.RootedPrice.Fit"}, "paths")
    check(all("PrimeOrb.Direct.separation" in path for path in paths.values()), "separation path")
    check(not results["PrimeOrb.Direct.cannot_buy"]["forbidden_paths"], "conditional use")
    print("Twelve complete audit records, no missing edges. Two expected paths in Direct.pair.")

    cols = modules["DirectProbe"]["results"]
    owners = {}
    sets = {name: set() for name in cols}
    for row in table(HERE / "PriceSets.tsv"):
        check(set(row) == set(cols) | {"owner", "declaration"}, "columns")
        n = row["declaration"]
        check(n not in owners and row["owner"].startswith(audit["prefix"]), n)
        owners[n] = row["owner"]
        check(any(row[k] == "1" for k in sets), n)
        for k, group in sets.items():
            check(row[k] in ("0", "1"), k)
            if row[k] == "1":
                group.add(n)
    for k, group in sets.items():
        check(len(group) == cols[k]["tensor_declarations"], k)
        check(len({owners[n] for n in group}) == cols[k]["tensor_modules"], k)

    a, b, c, f, g, h, z = [sets["PrimeOrb." + k] for k in
        ("Schedule.pair", "Integer.pair", "Direct.pair", "Four.pair",
         "Direct.failure", "Direct.separation", "Compare.endpoint")]
    check(c < b < a and (len(a-b), len(b-c)) == (21, 41), "route nesting")
    check(f | g == c and len(f & g) == 104 and h < g, "union")
    check(z - c == {audit["prefix"] + "Layout.rel_pi._simp_1"}, "endpoint difference")
    print(f"Tensor names by route {len(a):,} > {len(b):,} > {len(c):,}")
    print(f"Direct pair {len(g):,} + {len(f):,} - {len(f & g)} = {len(c):,}")
    print(f"Gain bound {len(z)} names, {len(z & c)} shared with the direct pair")

    if (ORB / "Direct.tsv").exists():
        previous = table(ORB / "Direct.tsv")
        for k in ("PrimeOrb.Four.pair", "PrimeOrb.Schedule.pair", "PrimeOrb.Integer.pair"):
            old = {row["declaration"] for row in previous if row[k] == "1"}
            check(old < sets[k] and sets[k] - old == {"AddMonoidHom.mk.congr_simp"}, k)
        print("The earlier import group differs by one attributed name in each shared row.")


if __name__ == "__main__":
    main()
