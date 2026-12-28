"""Identify the surviving Tensor declarations and the first stage that uses each.

Read only the project's normalized exports. This script neither runs Lean
nor changes the ranking. For the kernel evidence use the linked receipts.
"""
import argparse
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from copy import copy
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from CheckWidth import check, read, replay as r, exits, case

TIERS = ("Epic", "Novel", "Chapter", "Poem")
STAGES = ("slot", "descent", "application", "order", "prices")
LABELS = ("original", "direct", "budget", "energy")


def load(energy):
    rows, _ = r.baseline()
    for tag in ("", "Width", "Energy") if energy else ("", "Width"):
        record = read(tag + "Replay.json")["comparison"]
        r.apply_delta(rows, record, (tag or "Replay") + "Delta.tsv")
    g = r.pp.Graph(rows, record["residents"])
    check(len(g.stop) == 29 and r.measure(g) == record["price"], "comparison graph")
    return g


def parts(g, suffix):
    """Disjoint accounting by stage, using actual reachable sets rather than estimates."""
    def tensor(name):
        return g.visit([name]) & g.tensor
    s = tensor(r.SLOTS)
    d = tensor(r.DESCENT + suffix)
    sep = tensor(r.SEP + suffix)
    c = tensor(r.CONSUMER)
    failure = tensor(r.FAILURE + suffix)
    f = tensor(r.FOUR)
    x = tensor(r.PAIR + suffix)
    check(s | d == sep and sep | c <= failure and failure | f == x, "branch coverage")
    check(len(c) == 106 and len(c & sep) == 31, "single purchase")
    if not suffix:
        check(len(d) == 600 and len(s & d) == 101, "direct descent")
    groups = dict(slot=s, descent=d-s, application=c-sep,
                  order=failure-(sep | c), prices=x-failure)
    check(set.union(*groups.values()) == x and sum(map(len, groups.values())) == len(x),
          "non-disjoint accounting")
    return groups, x


def assembly_inputs():
    header = (HERE / "Producer.tsv").read_text(encoding="utf-8-sig").splitlines()[0]
    names = [v for v in header.split("\t") if v.endswith(".assemblyStep")]
    check(len(names) == len(set(names)) == 8, "assembly inventory")
    return names


def hypothetical(g, names, support, roots):
    """Supply statements with types retained. Never treat these cuts as proofs."""
    area = exits.DIAG + "Map.area_cons_closed"
    slot = g.visit([r.SLOTS]) & g.tensor
    active = g.visit([r.SLOTS], names)
    check(set(names) <= g.names(active), "shadowed assembly input")
    bare = g.visit([r.SLOTS], names, keep=False) & g.tensor
    whole = active & g.tensor
    check((len(whole), len(bare), len(whole & support)) == (2607, 2582, 624),
          "eight inputs supplied to slot")
    check(len(bare & {g.ids[n] for n in names}) == 7 and len(whole - bare) == 25,
          "assembly labels or type cost")
    check(slot - support <= bare and len(bare & support) == 599, "bypass count")
    print("  Hypothetical stops at the eight inputs leave 2,607 names in the slot proof.")
    for label, root in roots.items():
        if label == "original":
            continue
        pair = g.visit([root]) & g.tensor
        left = g.visit([root], names) & g.tensor
        check(g.names((slot - whole) - (pair - left)) == {area} and
              len(pair - left) == 1241 and pair - left <= slot - whole, "alternate route")
        dep = r.DESCENT + ("" if label == "direct" else "_by_" + label)
        check(g.ids[area] in g.visit([dep], names), "area path through expansion")
        print(" ", label, "pair after the same stops", len(left), "names.")
    check(g.ids[area] in g.visit([exits.DIAG + "HasOpenLift.assemblyStep"]),
          "area path through routing")


def compare_receiver(g, sets):
    """Unions only. The checked receiver itself still calls the original price pair."""
    base = g.visit([r.pp.RECEIVER], [r.pp.ROOT]) & g.tensor
    extra = {g.ids[exits.TENSOR + suffix] for suffix in
             ("Layout.Pure.res", "Layout.rel_pi._simp_1", "Layout.subsingleton_of_supp",
              "WireGeometry.Between.eq_1")}
    for n in (r.pp.RECEIVER, "PrimeOrb.LipschitzTest.all_bases", "PrimeOrb.Separation.same_sextic"):
        check(g.visit([n]) & g.tensor == sets["original"] | extra, "receiver as checked")
        check(g.visit([n], [r.pp.ROOT]) & g.tensor == base, "different retained type or consumer")
    check(g.counts(base)[1:] == (359, 14), "cost outside the price proof")
    for key, count in zip(LABELS, (5254, 5142, 5133, 5119), strict=True):
        if key in sets:
            check(base - sets[key] == extra and len(base | sets[key]) == count, "receiver union " + key)
    if "energy" in sets:
        x = sets["energy"]
        a = g.visit([r.pp.A]) & g.tensor
        b = g.visit([r.pp.B]) & g.tensor
        check((len(x & a), len(x & b), len(x & a & b), len(x - (a | b))) == (4323, 821, 31, 2),
              "original supplier overlap")
        print("  The original receiver reaches 5,254. The simulated union with the energy pair has 5,119.")


def audit(g, energy=True):
    tier = exits.ranking(g)
    def classes(ids):
        return Counter(tier.get(name, ("Other", None))[0] for name in sorted(g.names(ids)))
    original = g.visit([r.pp.ROOT]) & g.tensor
    check(classes(original) == dict(Epic=178, Novel=533, Chapter=1067, Poem=1777, Other=1695),
          "original classes")
    sets = dict(original=original)
    roots = dict(original=r.pp.ROOT)
    stages = {}
    labels = LABELS if energy else LABELS[:-1]
    for label in labels[1:]:
        suffix = "" if label == "direct" else "_by_" + label
        groups, x = parts(g, suffix)
        stages[label], sets[label], roots[label] = groups, x, r.PAIR + suffix
        print(label, len(x), "in stage order", [len(groups[k]) for k in STAGES])
        print("  Original departures", dict(classes(original - x)), "new to the pair", len(x - original))
        for k in ("slot", "application", "order", "prices"):
            check(groups[k] == stages["direct"][k], "stage changed " + k)
        check((sets["direct"] ^ x) == (stages["direct"]["descent"] ^ groups["descent"]),
              "a change outside the descent")
    check(classes(original - sets["direct"]) == dict(Poem=64, Chapter=27, Novel=1, Other=20) and
          classes(original - sets["budget"]) == dict(Poem=71, Chapter=31, Novel=1, Other=20),
          "direct and budget exits")
    check([len(stages["direct"][k]) for k in STAGES] == [3849, 499, 75, 13, 702],
          "direct decomposition")
    final = labels[-1]
    groups = stages[final]
    check(len(groups["slot"] & groups["descent"]) == 0, "double count")
    check(all(n.startswith(exits.TENSOR + "Layout.") for n in g.names(groups["order"])),
          "extra layout references")
    if energy:
        check([len(groups[k]) for k in STAGES] == [3849, 476, 75, 13, 702], "final decomposition")
        check(classes(original - sets[final]) == dict(Poem=83, Chapter=33, Novel=1, Other=20),
              "energy departures by rank")
        a, b, c = [g.visit([roots[k]]) for k in ("original", "budget", "energy")]
        check((len(a-c), len(c-a), len(b-c), len(c-b)) == (167, 287, 41, 62),
              "project declarations removed and added")
    print("  Rank counts in the last proof")
    for key in STAGES:
        print(" ", key, dict(classes(groups[key])))
    # Check the actual eight inputs on the host branch, accounting for the substituted owner.
    names = assembly_inputs()
    support = set.union(*(g.visit([n]) & g.tensor for n in names))
    slot = groups["slot"]
    check(set(names) <= g.names(g.visit([r.SLOTS])) and support <= slot, "host paths")
    check(g.records[g.ids[exits.DIAG + "Graded.Numeric.assemblyStep"]][0] == "OrbNumeric" and
          len(support) == 1866 and len(slot-support) == 1983, "assembly overlap")
    print("  Eight assembly inputs reach", len(support), "of", len(slot), "slot names.")
    check(classes(slot)["Epic"] == 140 and classes(slot-support)["Epic"] == 55, "slot Epics")
    owner = Counter(g.records[i][0] for i in slot-support)
    check(len(owner) == 45 and owner.most_common(3) ==
          [(exits.DIAG + k, v) for k,v in (("GrammarReplace",171), ("GrammarExpand",158),
                                            ("GrammarReset",116))], "outside owners")
    for n, rank in [("Knit.Cfg.ext", 10), ("Knit.existsUnique_valid", 11)]:
        name = exits.DIAG + n
        check(g.ids[name] in slot-support and tier[name] == ("Epic", rank), "slot rank")
        path = g.paths(r.SLOTS, [name])[name]
        check([s for s, _ in path[1:4]] ==
              ["PrimeOrb.Slots.contradiction", "PrimeOrb.Flex.Path.compress",
               "PrimeOrb.Flex.Path.advance"], "slot path")
    hypothetical(g, names, support, roots)
    compare_receiver(g, sets)
    return roots, sets, groups, tier, support


def owners(g, sets, groups, ranked, support):
    """One row per owner in the union. Tier counts refer only to retained original theorems."""
    data = defaultdict(set)
    for i in set.union(*sets.values()):
        data[g.records[i][0]].add(i)
    x = sets["energy"]
    columns = [*LABELS, "removed", "added", *STAGES, *TIERS, "other_retained", "slot_in_eight", "slot_outside_eight"]
    lines = ["\t".join(["module", *columns])]
    for owner, ids in sorted(data.items()):
        a, b = ids & sets["original"], ids & x
        tiers = Counter(ranked.get(n, ("Other", None))[0] for n in g.names(a & b))
        values = [len(ids & sets[name]) for name in LABELS]
        values += [len(a-b), len(b-a)] + [len(ids & groups[name]) for name in STAGES]
        values += [tiers[t] for t in (*TIERS, "Other")]
        check(sum(values[6:11]) == len(b) == len(b-a) + sum(values[11:]), owner)
        values += [len(ids & support), len(ids & (groups["slot"] - support))]
        check(sum(values[-2:]) == values[6], "assembly count " + owner)
        lines.append("\t".join([owner] + list(map(str, values))))
    return ("\n".join(lines) + "\n").encode("utf-8")


def last_changes(g, roots, sets, ranked):
    """Attach each post-direct change to the proof step that accounts for it."""
    before, width, after = (sets[k] for k in ("direct", "budget", "energy"))
    delta = width - after
    def step(name):
        return g.visit([exits.DIAG + name]) & delta
    cap, drop = step("Patch.energy_le"), step("Patch.Quad.drop")
    check(after <= width and len(cap) == 3 and len(drop) == 11 and
          not cap & drop and cap | drop == delta, "fourteen energy exits")
    check(len(before - width) == 11 and len(width - before) == 2 and
          len(after) == 5115 and len(after & sets["original"]) == 5113 and
          len(sets["original"] - after) == 137, "original retention")
    check(set(n for n in ranked if ranked[n][0] == "Epic") <= g.names(after), "lost Epic")
    walk = {k: g.visit([v]) for k,v in roots.items()}
    records = ["stage\tchange\tdeclaration\towner\toriginal_tier\toriginal_rank\tusers_in\t"
               "type_users\tother_users\trelevant_step\treason"]
    def emit(label, change, group, proof, supplier, reason):
        check(supplier in g.names(walk[label]), "supplier not used")
        for i in sorted(group, key=lambda i: g.records[i][1]):
            owner, name = g.records[i][:2]
            parents = {j for j in walk[proof] if i in g.full[j]}
            types = {j for j in parents if i in g.types[j]}
            check(parents and not types, "unexpected final edge")
            fmt = lambda ids: ";".join(sorted(g.names(ids))) or "-"
            tier, rank = ranked.get(name, ("-", "-"))
            records.append("\t".join((label, change, name, owner, tier, str(rank), proof,
                                       fmt(types), fmt(parents - types), supplier, reason)))
    removed = before - width
    field = {g.ids[case.WIDTH]}
    check(field <= removed, "original projection")
    emit("budget", "removed", field, "direct", case.CAPACITY,
         "Read the inequality from the constructor and pass it explicitly.")
    patch = exits.DIAG + "Patch.Polygon.Spot."
    counts = {"approx": 3, "aux_card": 3, "child": 4}
    for key, size in counts.items():
        group = {i for i in removed if patch + key in g.records[i][1]}
        check(len(group) == size, key)
        target, explanation = {
            "approx": ("approx_by_budget", "Pass the capacity proof into each child."),
            "aux_card": ("aux_by_budget", "Count the auxiliary states before applying the budget."),
            "child": ("child_by_budget", "Use the explicit width proof for the size, load and drop.")
        }[key]
        emit("budget", "removed", group, "direct", patch + target, explanation)
    emit("budget", "added", width - before, "budget", case.CAPACITY,
         "Eliminate the crossing term to recover its third field.")
    emit("energy", "removed", cap, "budget", "PrimeOrb.Energy.bound",
         "Sum the site loads and use the sharper chord bound.")
    emit("energy", "removed", drop, "budget", "PrimeOrb.PatchGap.drop_two",
         "The exact gap identities give a decrease of at least twice the local width.")
    check(len(records) == 28 and len({line.split("\t")[2] for line in records[1:]}) == 27,
          "distinct later changes")
    return ("\n".join(records) + "\n").encode("utf-8")


def trace(g, name, roots, sets, groups, ranked):
    if name not in g.ids:
        name = exits.DIAG + name
    check(name in g.ids and g.ids[name] in set.union(*sets.values()), "use a Tensor name from these pairs")
    i = g.ids[name]
    print(name, "from", g.records[i][0])
    if name in ranked:
        print("Original ranking", *ranked[name])
    print("Counted first at stage", next((s for s, ids in groups.items() if i in ids), "absent"))
    for label, root in roots.items():
        path = g.paths(root, [name]).get(name, [])
        check(bool(path) == (i in sets[label]), name)
        print(label, "absent" if not path else "shortest path")
        for dep, role in path:
            print(" ", role, dep)


    # Copy only the adjacency list. Each supplied statement keeps its type references.
    inputs = assembly_inputs()
    sim = copy(g)
    sim.full = g.full.copy()
    for n in inputs:
        j = g.ids[n]
        sim.full[j] = g.types[j]
    last = list(roots)[-1]
    print("Simulation only. Keep the eight assembly statements and their type dependencies.")
    for label, root in [("slot", r.SLOTS), (last, roots[last])]:
        path = sim.paths(root, [name]).get(name, [])
        check(bool(path) == (i in g.visit([root], inputs)), "simulated reachability")
        print(label, "absent after supplying the eight" if not path else "shortest surviving path")
        for dep, role in path:
            print(" ", role, dep)


def outside(g, groups, support, ranked):
    print("owner\tname\ttier\trank")
    for i in sorted(groups["slot"] - support, key=lambda i: g.records[i][:2]):
        owner, name = g.records[i][:2]
        print(owner, name, *ranked.get(name, ("Other", "-")), sep="\t")


def target_use(g, detail=""):
    """Identify which Tensor names are already reachable from each theorem's statement."""
    import EnergyCase as energy
    earlier = r.selected()
    later = {}
    case.attach({}, later)
    energy.attach({}, later)
    clients = {n: ("comparison" if owner else "baseline", owner) for n, owner in earlier.items()}
    for module, items in later.items():
        for n in items:
            check(n not in clients, "duplicate target " + n)
            clients[n] = ("width" if module == case.MODULE else "energy", module)
    check(len(clients) == 530 and (not detail or detail in clients), "select an exact name in TargetUse.tsv")
    oai = {i for i, row in enumerate(g.records) if row[0].startswith("OAI.")}
    d = g.ids[case.WIDTH]
    reached = g.visit(clients)
    callers = {i for i in reached if d in g.full[i]}
    check(len(reached) == 44070 and all(d not in g.types[i] for i in callers), "direct width users")
    piece, restrict = "PrimeOrb.Digits.piece", "PrimeOrb.Tile.restrict"
    spot = exits.DIAG + "Patch.Polygon.Spot."
    check(g.names(callers) == {piece, restrict, "PrimeOrb.Product.product._proof_2",
          "FieldTarget.AxisTables.scale", "FieldTarget.AxisTables.column_bound",
          spot + "aux_card", spot + "child"}, "seven direct uses")
    matching = "PrimeOrb.Rows.matching"
    observation = read("EnginePriority.json")["related_consumer"]
    export = read("EnergyReplay.json")
    check(observation["graph_sha256"] == export["comparison"]["graph_sha256"] and
          observation["run"] == export["run"] and observation["source"] == export["source"] and
          observation["root"] == matching and observation["level"] == "high" and
          observation["callers"] == [piece, restrict], "related consumer source")
    all_matching = g.visit([matching])
    from_statement = g.visit(g.names(g.types[g.ids[matching]])) & g.tensor
    check(len(all_matching) == observation["project"] == 99 and
          len(all_matching & g.tensor) == observation["tensor"] == 14 and
          len(from_statement) == observation["statement_tensor"] == 13 and
          observation["additional_tensor"] == [case.WIDTH], "related consumer counts")
    for key, inputs in (("piece", [piece]), ("restrict", [restrict]), ("both", [piece, restrict])):
        reached_after = g.visit([matching], inputs) & g.tensor
        want = from_statement if key == "both" else all_matching & g.tensor
        check(reached_after == want and (d in reached_after) == (key != "both") and
              len(reached_after) == observation["tensor_if_supplied"][key], "the two matching branches")
    lines = ["group\tmodule\tname\tproject\tOAI\tTensor\tTensor_modules\tfrom_statement\tadditional"
             "\twidth_role\twidth_callers"]
    widths = Counter()
    incidence = Counter()
    singleton = set()
    summary = defaultdict(Counter)
    stages = ("baseline", "comparison", "width", "energy")
    for name in sorted(clients, key=lambda n: (stages.index(clients[n][0]), n)):
        label, owner = clients[name]
        i = g.ids[name]
        row = g.records[i]
        check(row[2] == "true" and (owner is None or row[0] == owner), "target owner " + name)
        full = g.visit([name])
        statement = g.visit(g.names(g.types[i]))
        check(statement <= full and i not in statement, "statement closure " + name)
        a = statement & g.tensor
        b = (full & g.tensor) - a
        p, t, count = g.counts(full)
        z = len(full & oai)
        check(len(a) + len(b) == t <= z, "partition " + name)
        category = "none" if z == 0 else "other" if t == 0 else "statement" if not b else "additional"
        summary[label][category] += 1
        role = "statement" if d in a else "additional" if d in b else "absent"
        direct = g.names(full & callers)
        incidence.update(direct)
        check(bool(direct) == (role != "absent"), "caller test " + name)
        widths[label, role] += 1
        if b == {d}:
            singleton.add(name)
            check(direct == ({piece, restrict} if name.startswith("PrimeOrb.Rows.") else {piece}),
                  "width-only branches")
        lines.append("\t".join([label, row[0], name, *map(str, (p, z, t, count, len(a), len(b))),
                                role, ";".join(sorted(direct)) or "-"]))
        if name == case.IFF:
            check(g.names(a) == {exits.DIAG + "Crossing.Label"} and not b, "capacity estimate")
        if name == detail:
            print("Target", name)
            if direct:
                for end, path in sorted(g.paths(name, sorted(direct)).items()):
                    print("Direct width user", end, "via", " -> ".join(n for n, _ in path))
            for title, group in (("from statement", a), ("additional", b)):
                print(title, len(group))
                for target in sorted(g.names(group)):
                    print(" ", g.records[g.ids[target]][0], target, sep="\t")
    check(incidence == {piece: 16, restrict: 7, "PrimeOrb.Product.product._proof_2": 12,
                        "FieldTarget.AxisTables.scale": 96, "FieldTarget.AxisTables.column_bound": 104,
                        spot + "aux_card": 95, spot + "child": 95}, "width user counts")
    check(singleton == {"PrimeOrb." + v for v in (
        "Digits.lift", "Digits.no_offer", "Erasure.hamming", "Erasure.lift", "Erasure.no_offer",
        "Rows.first", "Rows.many", "Rows.matching", "Rows.survive")}, "nine single additions")
    check([widths[s, "statement"] for s in stages] == [0, 6, 0, 0] and
          [widths[s, "additional"] for s in stages] == [59, 59, 0, 0], "width coverage")
    check([[summary[s][k] for k in ("none", "other", "statement", "additional")] for s in stages] ==
          [[114, 80, 16, 68], [36, 3, 46, 125], [0, 0, 4, 3], [12, 0, 11, 12]], "target groups")
    print("Target groups in order of no OAI, other OAI only, Tensor covered by the statement, further Tensor names")
    for label in stages:
        print(label, *(summary[label][k] for k in ("none", "other", "statement", "additional")))
    return ("\n".join(lines) + "\n").encode("utf-8")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    output = ap.add_mutually_exclusive_group()
    output.add_argument("--trace", help="Exact declaration name or name relative to Tensor.Diagonal")
    output.add_argument("--outside", action="store_true", help="Write the outside slot names as TSV to stdout")
    output.add_argument("--target", help="List statement and additional Tensor names for a selected target")
    ap.add_argument("--render", action="store_true", help="Regenerate Retained.tsv, LaterExits.tsv and TargetUse.tsv")
    ap.add_argument("--width-only", action="store_true", help="Stop at the 495-target replay")
    args = ap.parse_args()
    check(not ((args.render or args.target) and args.width_only), "the tables need the final replay")
    g = load(not args.width_only)
    with redirect_stdout(sys.stderr if args.outside else sys.stdout):
        roots, sets, groups, tier, support = audit(g, not args.width_only)
    if not args.width_only:
        expected = owners(g, sets, groups, tier, support)
        dest = HERE / "Retained.tsv"
        if args.render:
            dest.write_bytes(expected)
        check(expected == dest.read_bytes(), "owner or membership totals changed")
        changes = last_changes(g, roots, sets, tier)
        dest = HERE / "LaterExits.tsv"
        if args.render:
            dest.write_bytes(changes)
        check(changes == dest.read_bytes(), "later exits changed")
        with redirect_stdout(sys.stderr if args.outside else sys.stdout):
            usage = target_use(g, args.target)
        dest = HERE / "TargetUse.tsv"
        if args.render:
            dest.write_bytes(usage)
        check(usage == dest.read_bytes(), "target profile changed")
        print("Matched", len(expected.splitlines()) - 1, "owner rows, 27 later changes and 530 target profiles.",
              file=sys.stderr if args.outside else sys.stdout)
    if args.outside:
        outside(g, groups, support, tier)
    if args.trace:
        trace(g, args.trace, roots, sets, groups, tier)


if __name__ == "__main__":
    main()
