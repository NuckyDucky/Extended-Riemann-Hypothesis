"""Check the recorded obstruction paths and compare sets from the same graph.

Reads the article's evidence and the public target list. No Lean jobs or live
database are required. Replaying the actual proofs is a separate operation.
"""
from collections import Counter
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORB = HERE.parents[2] / "verification/liu-cylinder/research/prime-orb"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(cond, detail):
    if not cond:
        raise ValueError(detail)


def data(name):
    return json.loads((HERE / name).read_text(encoding="utf-8-sig"))


def table(path):
    with path.open("r", encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def coverage():
    a, b, c = data("AllChecks.json"), data("Audit.json"), data("Producer.json")
    check(a["revision"] == b["revision"] == c["revision"], "revision")
    check(a["tensor_prefix"] == b["prefix"] and a["replayed"] is False, "scope")
    check(len(a["groups"]) == 9 and len(set(a["watched"])) == 43, "coverage")
    targets = table(ORB / "Comparisons.tsv")
    rows = a["records"]
    check(len(targets) == len(rows) == 210 and {v["theorem"] for v in targets} == set(rows), "registry")
    check(len({v["module"] for v in targets}) == 39, "source coverage")
    for x in targets:
        n = x["theorem"]
        r = rows[n]
        check(r["check_group"] == x["check_group"] and r["owner"] == x["module"], n)
        check(a["groups"][r["check_group"]]["source_sha256"] == x["check_source_sha256"], n)
        check(r["missing_count"] == 0 and r["graph_complete"] and not r["truncated"], n)
        check(r["graph_axiom_policy"] == r["axiom_policy"] == "pass", n)
        check(set(r["axioms"]) == set(x["axioms"].split(",")) <= AXIOMS, n)
        check(set(r["graph_axioms"]) <= AXIOMS and "sorryAx" not in r["paths"], n)
        check(r["tensor_names"] <= r["oai_names"] <= r["reached"] + 1, n)
        for k, v in r["paths"].items():
            route = v["path"]
            check(k in a["watched"] and route[0] == n and route[-1] == k, n)
            check(v["first_edge"] in {"type", "value_only"}, n)
    for k in ("group", "graph_sha256", "source_sha256"):
        check(c[k] == b["modules"]["DirectProbe"][k] == a["groups"]["DirectProbe"][k], k)
    expected = {"PrimeOrb.Four.supported", "PrimeOrb.Four.supported_square",
                "PrimeOrb.Four.supported_failure"}
    reached = lambda needle: {n for n, row in rows.items() if needle in row["paths"]}
    check(reached("FieldTarget.OrbMatrixInput.matrix_obstruction") == expected, "matrix proof")
    check(not reached("OrbArithmetic.price_pair") and not reached("OrbArithmetic.price_exists"), "pair")
    old = "FieldTarget.RootedPrice.obstruction"
    check(reached(old) == {"PrimeOrb." + n for n in (
        "Digits.equiv", "Digits.fit_equiv", "Schedule.failure", "Schedule.obstruction",
        "Schedule.pair", "Schedule.square", "Schedule.statement")}, "rooted proof")
    dy = "FieldTarget.AxisResidue.dyadic"
    fit = "FieldTarget.RootedPrice.Fit"
    ctr = "FieldTarget.CylinderTest.fit"
    loc = "FieldTarget.RootedPrice.local_rule"
    desc = "PrimeOrb.Descent.descend"
    check(len(reached(dy)) == 39 and len(reached(fit)) == 45, "residue and fit occurrences")
    check(rows["PrimeOrb.Digits.equiv"]["paths"][old]["first_edge"] == "value_only", "reverse")
    for k in ("PrimeOrb.Direct.pair", "PrimeOrb.Direct.separation"):
        p = c["counts"][k]
        q = p["all_reached_direct_callers"]
        check(q[dy] == [ctr] and set(q[fit]) == {ctr, loc}, k)
        check(q[ctr] == q[loc] == [desc], k)
        check(k in reached(dy) and k in reached(fit), k)
        check(rows[k]["paths"][dy]["first_edge"] == "value_only", k)
        check(rows[k]["tensor_names"] == p["tensor_names"], k)
        check(sum(p["oai_by_namespace"].values()) == rows[k]["oai_names"] == p["oai_names"], k)
    check(not ({"PrimeOrb.Direct.cannot_buy", "PrimeOrb.Slots.windows"} & (reached(dy) | reached(fit))),
          "upstream and downstream boundary")
    print("Matched all 210 targets, 39 modules, 9 groups and 43 named probes.")
    print("Old matrix supplier reached only by", ", ".join(sorted(expected)))
    return a["tensor_prefix"], c


def compare(prefix, c):
    records = table(HERE / "Producer.tsv")
    headers = list(records[0])[2:]
    check(len(records) == len({r["declaration"] for r in records}) == 4648, "names")
    owners = {r["declaration"]: r["owner"] for r in records}
    check(all(v.startswith("OAI.") for v in owners.values()), "owner prefix")
    oai = {k: {r["declaration"] for r in records if r[k] == "1"} for k in headers}
    tensor = {k: {n for n in t if owners[n].startswith(prefix)} for k, t in oai.items()}
    check(all(r[k] in {"0", "1"} for r in records for k in headers), "bad membership")
    check(set().union(*oai.values()) == set(owners), "unassigned name")
    for k in headers:
        row = c["counts"][k]
        for label, group in (("oai", oai[k]), ("tensor", tensor[k])):
            check(len(group) == row[label + "_names"], k)
            check(len({owners[v] for v in group}) == row[label + "_modules"], k)
        check(Counter(".".join(owners[n].split(".")[:4]) for n in oai[k]) == row["oai_by_namespace"], k)

    root = "PrimeOrb.Direct.separation"
    left = "PrimeOrb.Slots.windows"
    right = "PrimeOrb.Descent.failed_patch"
    old = "FieldTarget.OrbMatrixInput.matrix_obstruction"
    for s in (tensor, oai):
        check(s[root] == s[left] | s[right] and len(s[left] & s[right]) == 101, "branches")
        check(s[root] < s[old] and len(s[old] - s[root]) == 112, "historical comparison")
        check(s["FieldTarget.CylinderTest.block"] <= s[root], "bridge")
        check(not s["FieldTarget.AxisResidue.dyadic"], "residue namespace")
    prices = table(HERE / "PriceSets.tsv")
    check(tensor[root] == {r["declaration"] for r in prices if r[root] == "1"}, "shared proof")
    print("Separation", len(tensor[left]), "+", len(tensor[right]), "- 101 =", len(tensor[root]))
    print("All OAI modules", len(oai[left]), "+", len(oai[right]), "- 101 =", len(oai[root]))
    steps = sorted(k for k in headers if k.endswith(".assemblyStep"))
    check(len(steps) == 8, "eight assembly dependencies")
    union = set().union(*(tensor[k] for k in steps))
    check(len(union) == 1880 and union <= tensor[left], "assembly union")
    check(set(steps) <= set(c["counts"][left]["shortest_paths"]), "assembly reach")
    check(set(steps).isdisjoint(c["counts"][right]["shortest_paths"]), "descent boundary")
    for k in steps:
        other = set().union(*(tensor[q] for q in steps if q != k))
        print(k.removeprefix(prefix), len(tensor[k]), "names,", len(tensor[k] - other), "unique among eight")
    print("OpenAI module attribution is distinct from mathematical origin and indispensability.")


if __name__ == "__main__":
    compare(*coverage())
