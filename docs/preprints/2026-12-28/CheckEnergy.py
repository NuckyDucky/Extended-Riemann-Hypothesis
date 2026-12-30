"""Reconstruct the 530-target price comparison. No Lean job is launched."""
import argparse
import json
from pathlib import Path
import re
import sys
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import CheckWidth as width
from CheckWidth import check, read, replay, registered, case
import EnergyCase as energy


def check_priority():
    """Check receipt identities and the state observed in the private catalogue."""
    record = read("EnginePriority.json")
    local = json.loads((energy.HERE / "Energy.json").read_text(encoding="utf-8"))
    check(local["local_probe_revision"] == record["revision"], "base library revision")
    later = record["followup"]
    tags = later["receipts"]
    expected = {"budget": (case.MODULE, case.ROOT, case.LOCAL),
                "raw": (energy.RAW, "PrimeOrb.RawWitness.raw_witness",
                        local["modules"][energy.RAW]["checked_sha256"]),
                "energy": (energy.FINAL, energy.ROOT,
                           local["modules"][energy.FINAL]["checked_sha256"])}
    check(tags.keys() == expected.keys(), "priority tags")
    for name, v in tags.items():
        check((v["module"], v["name"], v["source_sha256"]) == expected[name], name)
        check(re.fullmatch("[0-9a-f]{64}", v["receipt_sha256"]), "receipt digest")
    first = later["workflow"][0]
    check(first["state"] == "pending" and first["receipt_state"] == "matched" and
          first["loaded_revision"] is None and first["graph_state"] == "unknown" and
          first["safe_to_start_audit"] is False, "readiness snapshot")
    paused = later["workflow"][1]
    check(paused["reason"] == "extraction_paused_for_headroom" and
          paused["receipt_state"] == "matched" and paused["safe_to_start_audit"] is False,
          "readiness guard")
    for obs in later["workflow"]:
        check(all(obs[k] == tags["energy"][k] for k in
                  ("module", "name", "source_sha256", "receipt_sha256")), "workflow tag")
        check(obs["audit_passed"] is None, "readiness conflated with audit")
    check(local["modules"][energy.AUDIT]["log"][1] ==
          energy.ROOT + " checked 93629 declarations including the root, missing 0, excluded 46, required 18",
          "local energy audit")


def prepare():
    first = width.exits.graph()
    review = width.exits.Interview(first)
    review.checks()
    width.check_matrix(review)
    extra = width.check_local(review)
    old = width.targets(extra)
    registry = {}
    energy.attach({}, registry)
    check_priority()
    new = {n: mod for mod, d in registry.items() for n in d}
    check(len(new) == 35 and old.keys().isdisjoint(new), "client overlap")
    return first, old, registry, {**old, **new}


def previous(first, old):
    record = read("WidthReplay.json")["comparison"]
    rows = first.records.copy()
    replay.apply_delta(rows, record, "WidthDelta.tsv")
    g = replay.pp.Graph(rows, record["residents"])
    check(width.measure(g, old) == record["width"], "earlier width results")
    return g


def measure(g, clients, registry):
    energy.validate(g)
    check(len(clients) == 530 and len(g.stop) == 29, "client scope")
    for name, owner in clients.items():
        row = g.records[g.ids[name]]
        check(row[2] == "true" and (not owner or owner == row[0]), name)
    def counts(group):
        return dict(zip(("project", "tensor", "owners"), g.counts(group)))
    def names(group):
        return sorted(g.names(group))
    def changes(before, after):
        return dict(project_removed=names(before - after), project_added=names(after - before),
                    tensor_removed=names((before - after) & g.tensor),
                    tensor_added=names((after - before) & g.tensor))
    orig, old, new = (g.visit([n]) for n in (replay.pp.ROOT, case.ROOT, energy.ROOT))
    banned, required = energy.specification()
    paths = g.paths(energy.ROOT, sorted(banned | required))
    check(set(paths) == required, "energy path evidence")
    check(not (g.names(new) & {case.IFF, case.WIDTH}), "unused criteria entered price")
    check(g.types[g.ids[energy.ROOT]] == g.types[g.ids[replay.pp.ROOT]], "price type references")
    targets = {name: counts(g.visit([name])) for name, owner in clients.items() if owner in registry}
    check(len(targets) == 35, "new targets")
    return dict(clients=len(clients), union=len(g.visit(clients)), before=counts(old),
                after=counts(new), targets=targets, paths=paths, changes=changes(old, new),
                overlap=width.overlap(g, energy.ROOT),
                original_removed=names((orig - new) & g.tensor),
                original_added=names((new - orig) & g.tensor))


def check_logs(data, registry):
    log = data["energy_logs"]
    check(set(log) == set(registry) | {energy.AUDIT}, "energy modules")
    for mod in registry:
        registered(registry, "\n".join(log[mod]), mod)
    energy.audit_result("\n".join(log[energy.AUDIT]))


def from_archive(path, digest, prev, old, registry, clients):
    rows, data = replay.from_zip(path, digest, prev.ids, clients)
    check(rows[:len(prev.records)] == prev.records, "previous graph changed")
    w = read("WidthReplay.json")["comparison"]
    with zipfile.ZipFile(path) as z:
        def log(mod):
            return z.read("logs/" + mod + ".log").decode("utf-8-sig").strip().splitlines()
        check(log(case.MODULE) == w["width_axiom_log"] and log("WidthAudit") == w["width_audit_log"],
              "width reports changed")
        data["energy_logs"] = {mod: log(mod) for mod in [*registry, energy.AUDIT]}
    check_logs(data, registry)
    graph = replay.pp.Graph(rows, data["residents"])
    check(width.measure(graph, old) == w["width"] and data["price"] == w["price"], "old results")
    data["energy"] = measure(graph, clients, registry)
    return rows, data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", type=Path, help="Exact joined ZIP in EnergyReplay.json")
    ap.add_argument("--baseline-archive", type=Path, help="Matching baseline ZIP")
    ap.add_argument("--local", action="store_true", help="Only check sources and earlier records")
    args = ap.parse_args()
    check(not (args.local and (args.archive or args.baseline_archive)), "select one evidence scope")
    first, old, registry, clients = prepare()
    if args.local:
        print("Matched three priority tags to local source identities and verified the recorded scope.")
        return
    prev = previous(first, old)
    stored = read("EnergyReplay.json")
    w = read("WidthReplay.json")
    data = stored["comparison"]
    check(data["residents"] == w["comparison"]["residents"], "resident boundary")
    rows = prev.records.copy()
    replay.apply_delta(rows, data, "EnergyDelta.tsv")
    g = replay.pp.Graph(rows, data["residents"])
    check(width.measure(g, old) == w["comparison"]["width"], "earlier width comparison")
    check(replay.measure(g) == data["price"] == w["comparison"]["price"], "earlier price comparison")
    check_logs(data, registry)
    result = measure(g, clients, registry)
    check(result == data["energy"], "energy comparison")
    walk = data["walk"]
    check((walk["project"], walk["clients"], walk["missing"], walk["rejected"]) ==
          (result["union"], len(clients), 0, 0), "transitive walk")
    check(walk["axioms"] == ["Classical.choice", "Quot.sound", "propext"] and
          walk["replacements"] == w["comparison"]["walk"]["replacements"], "walk scope")
    check(int(walk["kernel"].split()[2]) == len(rows) - len(g.unsafe), "eligible declarations")
    check(stored["baseline"]["logs"] == w["baseline"]["logs"], "baseline comparison")
    if args.archive:
        _, fresh = from_archive(args.archive, stored["extras"]["sha256"], prev, old, registry, clients)
        check(all(data[k] == fresh[k] for k in fresh), "energy archive differs")
        print("Matched the hosted graph, audit, axiom logs and selected clients.")
    if args.baseline_archive:
        replay.verify_baseline(args.baseline_archive, stored["baseline"])
        print("Matched all 13 baseline logs.")
    print("Reconstructed the project graph for", len(clients), "checked targets.")
    print("Kernel and external dependency results use the cited Actions receipts.")


if __name__ == "__main__":
    main()
