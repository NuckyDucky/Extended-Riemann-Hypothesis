"""Check the controlled width comparison against the public graph and receipts."""
from collections import Counter
from pathlib import Path
import argparse
import json
import re
import sys
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import CheckExits as exits
from CheckReplay import require as check
import CheckReplay as replay
import WidthCase as case
from Comparison import registered


def read(name):
    return json.loads((HERE/name).read_text(encoding="utf-8"))


def check_matrix(review):
    """Use the reported matrix only for topology, keeping its unknown labels intact."""
    m = read("EnginePriority.json")
    a = read("AllChecks.json")
    source = a["groups"]["DirectProbe"]
    check(m["revision"] == a["revision"] and m["module"] == "DirectProbe", "loaded revision")
    check(all(m[k] == source[k] for k in ("graph_sha256", "group")), "loaded graph")
    check(m["key"] == "orb-width" and m["level"] == "high", "priority observation")
    check(m["root"] == case.DIRECT and m["focus"] == case.WIDTH, "endpoints")
    check(m["graph_complete"] and m["missing_count"] == 0 and m["focus_in_graph"], "incomplete")
    check(m["reachable_including_root"] == 93603, "scope")
    g = review.g
    ids = [g.ids[n["name"]] for n in m["nodes"]]
    check(len(ids) == 19 and set(ids) == review.slice, "matrix names")
    edges = {(ids[u], ids[v]): kind for u, v, kind in m["edges"]}
    expected = {(i, j) for i in ids for j in g.full[i] & review.slice}
    check(len(m["edges"]) == 23 and set(edges) == expected, "matrix edges")
    check(Counter(edges.values()) == {"value_only": 12, "unknown": 11}, "matrix edge labels")
    for (u, v), kind in edges.items():
        if kind != "unknown":
            check(v not in g.types[u], "incompatible value-only label")
    impact = m["impact"]
    check(not impact["cyclic"] and impact["paths"] == len(review.routes) == 6, "paths")
    check(impact["combinations_complete"] and len(impact["combinations"]) == 11 and len(impact["parents"]) == 4, "cut count")
    resolved = set()
    single = [dict(nodes=[p["node"]], remaining_paths=p["remaining_paths"], disconnected=p["disconnected"])
              for p in impact["parents"]]
    for c in single + impact["combinations"]:
        blocked = frozenset(ids[k] for k in c["nodes"])
        check(blocked <= review.callers and blocked and blocked not in resolved, "cut endpoints")
        resolved.add(blocked)
        count = sum(path[-2] not in blocked for path in review.routes)
        check(c["remaining_paths"] == count and c["disconnected"] == (count == 0), "cut")
    check({ids[i] for i in impact["minimal_disconnect"]} == review.callers, "minimal cut")
    print("Matched all 6 paths on 19 names and 23 edges and all 15 nonempty final-edge cuts.")


def check_local(review):
    receipt = read("WidthLocal.json")
    a = read("AllChecks.json")
    check(receipt["revision"] == a["revision"] and
          receipt["import_group"] == a["groups"]["DirectProbe"], "import pin")
    check(receipt["source_sha256"] == case.LOCAL and receipt["module"] == case.MODULE, "local source")
    reg = {}
    case.attach({}, reg)
    log = "\n".join(receipt["transcript"])
    registered(reg, log, case.MODULE)
    check("Lean (version 4.37.0," in log and
          f"{case.ROOT} checked 93608 declarations including the root, missing 0, excluded 28, required 5"
          in log, "combined transcript")
    src = (case.HERE/case.AUDIT).read_text(encoding="utf-8")
    decl = src.split("let prohibited : List Name := [",1)[1].split("]",1)[0]
    names = re.findall(r"[\x60]([A-Za-z0-9_.]+)", decl)
    others = {replay.pp.A, replay.pp.B, replay.pp.CHOOSE, replay.pp.ROOT, "sorryAx"}
    others.update("FieldTarget.RootedPrice."+k for k in ("direct", "cannot_buy", "nonTree", "obstruction"))
    check(len(names) == 28 and set(names) == review.g.names(review.slice) | others, "prohibited names")
    print("Matched the local source, seven axiom reports and all 28 exclusions in the audit specification.")
    return reg[case.MODULE]


def targets(extra):
    clients = replay.selected()
    check(not extra.keys() & clients.keys(), "overlapping target lists")
    clients.update(dict.fromkeys(extra, case.MODULE))
    check(len(clients) == 495, "target list")
    return clients


def overlap(g, target):
    """The two old supplier sets overlap. Count their shared names only once."""
    def tensor(k):
        return g.visit([k]) & g.tensor
    a, b, x = (tensor(n) for n in (replay.pp.A, replay.pp.B, target))
    left, right = (g.paths(n, [case.WIDTH])[case.WIDTH] for n in (replay.pp.A, replay.pp.B))
    fields = [exits.DIAG + "Crossing.Term." + n for n in ("casesOn", "rec")]
    via = g.paths(case.CAPACITY, fields)
    check(g.names(b - x) == {case.WIDTH}, "local-product departures")
    check(set(via) == set(fields) and set(fields) <= g.names(x - (a | b)), "constructor path")
    check([n for n, kind in via[fields[1]]] == [case.CAPACITY, *fields], "recursor route")
    check(len(a & x) + len(b & x) - len(a & b & x) + len(x - (a | b)) == len(x), "union")
    return dict(matrix_retained=len(a & x), local_retained=len(b & x), both_retained=len(a & b & x),
                new_to_both=sorted(g.names(x - (a | b))), local_lost=sorted(g.names(b - x)),
                old_matrix_path=left, old_local_path=right, constructor_paths=via)


def measure(g, clients):
    case.validate(g)
    check(len(g.stop) == 29, "resident boundary")
    for key, owner in clients.items():
        item = g.records[g.ids[key]]
        check(item[2] == "true" and (not owner or item[0] == owner), key)
    before, after = [g.visit([key]) for key in (case.DIRECT, case.ROOT)]
    check(g.types[g.ids[case.DIRECT]] == g.types[g.ids[case.ROOT]], "different type references")
    check(g.ids[case.IFF] not in after, "price used sharpness theorem")
    check(g.ids[case.CAPACITY] in after and g.ids[case.WIDTH] not in after, "budget use")
    check(g.names(g.visit([case.IFF])).isdisjoint({case.WIDTH, case.CAPACITY,
          exits.DIAG+"Crossing.Term"}), "cost criterion uses a bundled term")
    def names(s):
        return sorted(g.names(s))
    def counts(c):
        return dict(zip(("project", "tensor", "owners"), g.counts(c)))
    scope = g.visit(clients)
    changes = {"project_removed": names(before-after), "project_added": names(after-before),
               "tensor_removed": names((before-after) & g.tensor),
               "tensor_added": names((after-before) & g.tensor)}
    new_targets = {key: counts(g.visit([key])) for key in clients if clients[key] == case.MODULE}
    check(g.names(g.visit([case.IFF]) & g.tensor) == {exits.DIAG + "Crossing.Label"}, "table owners")
    checks = {case.CAPACITY, case.IFF, case.WIDTH, replay.DYADIC, replay.FIT, "PrimeOrb.Four.pair",
              "FieldTarget.AxisTables.column_actual", "PrimeOrb.Direct.cannot_buy",
              exits.DIAG+"Patch.Polygon.Spot.aux_count", "OrbArithmetic.reduction"}
    paths = g.paths(case.ROOT, sorted(checks))
    check(set(paths) == checks-{case.IFF,case.WIDTH}, "price paths")
    return dict(clients=len(clients), union=len(scope), before=counts(before), after=counts(after),
                targets=new_targets, paths=paths, changes=changes, overlap=overlap(g, case.ROOT))


def from_archive(path, digest, graph, extra):
    clients = targets(extra)
    rows, evidence = replay.from_zip(path, digest, graph.ids, clients)
    check(rows[:len(graph.records)] == graph.records, "previous graph changed")
    with zipfile.ZipFile(path) as z:
        log = z.read("logs/"+case.MODULE+".log").decode("utf-8-sig")
        audit = z.read("logs/WidthAudit.log").decode("utf-8-sig")
        registered({case.MODULE:extra}, log, case.MODULE)
        check(re.search(re.escape(case.ROOT)+r" checked \d+ declarations including the root, missing 0, "
                        r"excluded 28, required 5", audit), "hosted closure")
        evidence["width_axiom_log"] = log.strip().splitlines()
        evidence["width_audit_log"] = audit.strip().splitlines()
    g = replay.pp.Graph(rows, evidence["residents"])
    evidence["width"] = measure(g, clients)
    return rows, evidence


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", type=Path, help="Exact width-enabled joined ZIP named in WidthReplay.json")
    ap.add_argument("--baseline-archive", type=Path, help="Exact matching baseline ZIP")
    ap.add_argument("--matrix-only", action="store_true", help="Compare local records with the original joined graph")
    opts = ap.parse_args()
    check(not (opts.matrix_only and (opts.archive or opts.baseline_archive)), "select one evidence scope")
    first = exits.graph()
    review = exits.Interview(first)
    review.checks()
    check_matrix(review)
    extra = check_local(review)
    if opts.matrix_only:
        return
    stored = read("WidthReplay.json")
    data = stored["comparison"]
    check(data["residents"] == read("Replay.json")["comparison"]["residents"], "resident set")
    rows = first.records.copy()
    replay.apply_delta(rows, data, "WidthDelta.tsv")
    graph = replay.pp.Graph(rows, data["residents"])
    result = measure(graph, targets(extra))
    check(result == data["width"], "published width comparison")
    check(replay.measure(graph) == data["price"] == read("Replay.json")["comparison"]["price"],
          "previous price results")
    reg = {case.MODULE: extra}
    registered(reg, "\n".join(data["width_axiom_log"]), case.MODULE)
    check(len(data["width_audit_log"]) == 1 and re.fullmatch(re.escape(case.ROOT) +
          r" checked \d+ declarations including the root, missing 0, excluded 28, required 5",
          data["width_audit_log"][0]), "width walk log")
    walk = data["walk"]
    check(walk["clients"] == result["clients"] and walk["project"] == result["union"] and
          not walk["missing"] and not walk["rejected"], "receipt totals")
    check(walk["axioms"] == ["Classical.choice", "Quot.sound", "propext"] and
          walk["replacements"] == read("Replay.json")["comparison"]["walk"]["replacements"],
          "replacements or axioms")
    check(int(walk["kernel"].split()[2]) == len(rows)-len(graph.unsafe), "eligible declarations")
    check(stored["baseline"]["logs"] == read("Replay.json")["baseline"]["logs"], "baseline comparison")
    if opts.archive:
        _, evidence = from_archive(opts.archive, stored["extras"]["sha256"], first, extra)
        check(all(data[k] == evidence[k] for k in evidence), "width archive differs")
        print("Matched the exact hosted artifact, registered client logs, raw graph and all target counts.")
    if opts.baseline_archive:
        replay.verify_baseline(opts.baseline_archive, stored["baseline"])
        print("Matched all 13 baseline logs.")
    print("Reconstructed the project graph for", len(targets(extra)), "checked targets.")
    print("Lean kernel and external dependency checks use the cited Actions receipts.")


if __name__ == "__main__":
    main()
