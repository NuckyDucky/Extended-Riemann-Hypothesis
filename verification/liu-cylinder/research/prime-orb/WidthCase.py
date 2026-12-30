"""Add the independently checked width proof to the joint replay."""
from pathlib import Path
import re

import Replay as r
from PricePaths import Graph, Mapping

HERE = Path(__file__).resolve().parent / "width"
MODULE = "PrimeOrbWidthBudget29"
ROOT = "PrimeOrb.Direct.pair_by_budget"
DIRECT = "PrimeOrb.Direct.pair"
CAPACITY = "FieldTarget.AxisTables.capacity"
IFF = "FieldTarget.AxisTables.binary_capacity_iff"
WIDTH = Mapping.PREFIX + "Diagonal.Crossing.Term.width"
LOCAL = "97674ba7434cc433a8d42dc2129ffa29c22621b04563959e7e8bd2cb3e93eebd"
AUDIT = "WidthAudit.lean"


def attach(roots, registry):
    """Check both pieces against the single-file source used for the local check."""
    body = (HERE/(MODULE+".lean")).read_bytes()
    audit = (HERE/AUDIT).read_bytes()
    head, tail = b"import OrbDirectPair\n", ("import "+MODULE+"\n\n").encode()
    r.check(body.startswith(head) and audit.startswith(tail), "width imports")
    local = b"import DirectProbe\n" + body[len(head):] + b"\n" + audit[len(tail):] + b"\n"
    r.check(r.digest(local) == LOCAL, "width proof or closure check changed")
    names = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", body.decode(), re.M)
    r.check(len(names) == len(set(names)) == 7 and {ROOT, CAPACITY, IFF} <= set(names), "width list")
    r.check(MODULE not in roots and MODULE not in registry and
            all(set(names).isdisjoint(v) for v in registry.values()), "duplicate width module or target")
    roots[MODULE] = body
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    registry[MODULE] = {n: ({"propext"} if n == CAPACITY else allowed.copy()) for n in names}
    print("Width proof matched its single-file source with seven extra targets", flush=True)


def walk(run, libs):
    """Check the consumer separately to keep diagnostic code outside the proof export."""
    log = run("WidthAudit", HERE, [AUDIT], libs)
    r.check(re.search(re.escape(ROOT)+r" checked \d+ declarations including the root, missing 0, "
                      r"excluded 28, required 5", log), "width audit not observed")
    print(log.strip(), flush=True)


def validate(g):
    """Verify the old slice and its replacement using the replay's own graph."""
    source = r.read(HERE / AUDIT)
    def group(key):
        body = source.split("let "+key+" : List Name := [", 1)[1].split("]", 1)[0]
        return set(re.findall(r"[\x60]([A-Za-z0-9_.]+)", body))
    banned, required = group("prohibited"), group("required")
    old, new = (g.visit([n]) for n in (DIRECT, ROOT))
    r.check(len(banned) == 28 and len(required) == 5 and WIDTH in banned, "width audit specification")
    r.check(not (banned & g.names(new)) and required <= g.names(new), "width dependency failed")
    parents = {}
    for i in old:
        for j in g.full[i]:
            parents.setdefault(j, set()).add(i)
    affected, todo = set(), [g.ids[WIDTH]]
    while todo:
        i = todo.pop()
        if i not in affected:
            affected.add(i)
            todo.extend(parents.get(i, ()))
    r.check(len(affected) == 19 and g.names(affected) == banned & g.names(old), "unexpected old width uses")
    r.check(g.ids[WIDTH] not in g.visit([IFF]) and g.ids[CAPACITY] not in g.visit([IFF]),
            "unrestricted sharpness imports the budget")
    r.check("FieldTarget.AxisResidue.dyadic" in g.names(new), "descent changed")
    print("WIDTH_PAIR project/tensor/owners", g.counts(new), "old names excluded", len(affected),
          "other project losses", len(old - new - affected), "new project names", len(new - old),
          flush=True)


def check_export(out):
    folder = out / "work" / r.B.name / "walk-Comparison"
    rows = [s.split("\t") for s in r.read(folder / "graph.tsv").splitlines()]
    validate(Graph(rows, r.read(folder / "resident.txt").splitlines()))
