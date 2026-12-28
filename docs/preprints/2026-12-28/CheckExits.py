"""Audit both sides of the 112-name comparison. This reads graph data, never runs Lean."""
import argparse
import csv
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import CheckReplay as cr

check = cr.require
TENSOR = cr.pp.Mapping.PREFIX
DIAG = TENSOR + "Diagonal."
MATRIX, PRODUCT = cr.pp.A, cr.pp.B
PAIRS = [cr.pp.ROOT, cr.SCHEDULE, cr.INTEGER, cr.PAIR]
PRODUCERS = [MATRIX, "PrimeOrb.Schedule.obstruction", "PrimeOrb.Integer.separation", cr.SEP]
STAGES = ["Original", "Schedule", "Integer", "Direct"]
WIDTH = DIAG + "Crossing.Term.width"
REF = "0a7d702ba75db81ba09de7600adeefcd637588c1"
OLD = f"https://github.com/openai/math/blob/{REF}/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/"
NEW = "../../../verification/liu-cylinder/research/prime-orb/comparison/"
FIELDS = ("declaration", "owner", "theorem", "exit", "entry_points", "original_type_users",
          "original_other_users", "last_type_users", "last_other_users", "anchor", "old_line",
          "first_analogue", "final_analogue", "role", "reason")


def records(file):
    with (HERE / file).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


def ranking(g):
    """Use the original tiers only for theorems of the original price graph."""
    data = records(cr.ORB / "Ranking.tsv")
    ranked = {d["name"]: (d["tier"], int(d["rank"])) for d in data}
    expected = g.visit([cr.pp.ROOT]) & g.tensor
    check(len(data) == len(ranked) == 3555 and set(ranked) ==
          g.names(i for i in expected if g.records[i][2] == "true"), "ranking coverage")
    import Ranking
    # Ties share their first position. Reuse the exact integer scores, never a rounded rank.
    fields = ("support", "downstream", "cut", "users", "user_owners", "cross_users", "importers")
    result = [dict(name=x["name"], **{k:int(x[k]) for k in fields}) for x in data]
    Ranking.classify(result)
    for x, y in zip(data, result):
        check(x["name"] == y["name"] and ranked[x["name"]] == (y["tier"], y["rank"]) and
              x["owner"] == g.records[g.ids[x["name"]]][0], "ranking order or owner")
    return ranked


def graph():
    data = json.loads((HERE / "Replay.json").read_text(encoding="utf-8"))["comparison"]
    rows, _ = cr.baseline()
    cr.apply_delta(rows, data)
    g = cr.pp.Graph(rows, data["residents"])
    check(cr.measure(g) == data["price"] and len(g.stop) == 29, "joined graph")
    return g


def predecessors(g, scope):
    by_child = defaultdict(set)
    for u in scope:
        for j in g.full[u]:
            by_child[j].add(u)
    return by_child


def upwards(users, seed):
    stack, seen = [seed], set()
    while stack:
        j = stack.pop()
        if j not in seen:
            seen.add(j)
            stack.extend(users[j])
    return seen


def erase_refs(g, start, source, missing):
    """Diagnostic only. Suppress specific edges from one node."""
    source = g.ids[source]
    stack, seen = [g.ids[start]], set()
    while stack:
        j = stack.pop()
        if j in seen or j in g.stop:
            continue
        seen.add(j)
        stack.extend(g.full[j] - missing if j == source else g.full[j])
    return seen


def short(name):
    return name.split(".0.")[-1].removeprefix(DIAG).removeprefix("PrimeOrb.")


def ref(name):
    return (DIAG if name.startswith("Bus.") else "PrimeOrb.") + name


def analogue(g, field, scope):
    key, line = field.rsplit("@", 1)
    name = ref(key)
    j = g.ids[name]
    owner = g.records[j][0]
    check(j in scope and owner.startswith("Orb") and int(line) > 0, name)
    path = cr.ORB / "comparison" / (owner + ".lean")
    lines = path.read_text(encoding="utf-8-sig").splitlines()
    check(lines[int(line) - 1].strip(), field)
    return name, f"[`{key}` (line {line})]({NEW}{owner}.lean#L{line})"


def show_path(p):
    return " ".join(({"root": "", "type": "↝ ", "additional": "→ "}[k] + n) for n, k in p)


class Interview:
    def __init__(self, g):
        self.g = g
        self.walks = [g.visit([name]) for name in PAIRS]
        self.users = [predecessors(g, walk) for walk in self.walks]
        self.sets = [walk & g.tensor for walk in self.walks]
        self.gone = self.sets[0] - self.sets[3]
        self.when = {j: next(k for k, seq in enumerate(self.walks) if j not in seq)
                     for j in self.gone}
        self.entries = g.full[g.ids[MATRIX]] & self.gone
        self.entry_uses = {j: g.visit([self.name(j)]) & self.gone for j in self.entries}
        self.width = g.ids[WIDTH]
        self.callers = self.users[3][self.width]
        self.slice = upwards(self.users[3], self.width)

    def name(self, j):
        return self.g.records[j][1]

    def compact(self, j):
        return short(self.name(j))

    def tensor(self, name):
        return self.g.visit([name]) & self.g.tensor

    def checks(self):
        g, t = self.g, self.tensor
        a, b, c, d = self.sets
        matrix, schedule, integer, direct = map(t, PRODUCERS)
        product, slots, descent = map(t, (PRODUCT, cr.SLOTS, cr.DESCENT))
        check([g.counts(w) for w in self.walks] == [(8455, 5250, 94), (8479, 5200, 93),
                                                   (8499, 5179, 93), (8549, 5138, 93)], "scopes")
        for pair, producer in zip(self.sets, (matrix, schedule, integer, direct)):
            check(pair == producer | product, "price partition")
            check(producer & product == matrix & product, "same shared names")
        check(len(product) == 822 and len(matrix & product) == 32, "local overlap")
        check(len(self.gone) == 112 and self.gone == matrix - direct and not d - a, "difference")
        check(d <= c <= b and len(b-a) == 4 and len(c-a) == 1, "intermediate costs")
        check(g.names(b-a) == {DIAG + s for s in ("NoCrossing", "NoCrossing.mk",
              "NoCrossing.impossible", "Grammar.Params.width.eq_1")}, "temporary set")
        check(g.names(c-a) == {DIAG+"Grammar.Params.width.eq_1"}, "temporary width")
        check(Counter(self.when.values()) == {1: 54, 2: 18, 3: 40}, "first loss")
        check((matrix-schedule, schedule-integer, integer-direct) == (a-b, b-c, c-d),
              "each step agrees at the producer")
        check(len(self.walks[0]-self.walks[3]) == 132 and
              len(self.walks[3]-self.walks[0]) == 226, "all project changes")
        check(Counter(g.records[i][0] for i in self.walks[0]-self.walks[3]-a)
              == {"OrbInput": 2, "OrbFoundation": 5, "RootedPrice": 13}, "non-Tensor losses")
        check(Counter(g.records[i][0] for i in self.walks[3]-self.walks[0]
                      if self.name(i).startswith(TENSOR)) == {"OrbWide": 22}, "namespace additions")
        check(sum(not self.name(i).startswith(TENSOR) for i in d) == 1161, "namespace difference")
        owners = lambda s: {g.records[i][0] for i in s}
        check(owners(a)-owners(d) == {DIAG+"Final"} and len(owners(self.gone)) == 13, "owners")
        check(sum(g.records[i][2]=="true" for i in self.gone) == 92, "theorem flags")
        check(len(slots-descent) == 3748 and len(descent-slots) == 499 and
              len(slots & descent) == 101 and slots | descent == direct, "production")
        check(t(cr.FAILURE) | t(cr.FOUR) == d and len(t(cr.FAILURE) & t(cr.FOUR)) == 103,
              "pair split")

        # Every direct entry from the rest of the old closure is a value-only edge.
        boundary = {(u, j) for j in self.gone for u in self.users[0][j] - self.gone}
        check(len(self.entries) == 12 and boundary == {(g.ids[MATRIX], j) for j in self.entries}
              and not self.entries & g.types[g.ids[MATRIX]], "entry edges")
        check(set.union(*self.entry_uses.values()) == self.gone, "entry coverage")
        check(sum(len(self.users[0][i]) for i in self.gone) == 234, "incoming edges")
        check(sum(i in self.g.types[u] for i in self.gone for u in self.users[0][i]) == 83,
              "incoming type edges")
        check(sum(i in self.users[0][i] for i in self.gone) == 3, "constructor self-edges")
        left = erase_refs(g, PAIRS[0], MATRIX, self.entries) & g.tensor
        recovered = (a - left) & d
        check(len(left) == 2700 and left <= d and len(recovered) == 2438, "edge diagnostic")
        check((len(recovered & (slots-descent)), len(recovered & (descent-slots)),
               len(recovered & slots & descent)) == (1922, 465, 51), "recovery")
        only = Counter()
        for j in self.gone:
            ins = [r for r, group in self.entry_uses.items() if j in group]
            if len(ins) == 1:
                only[ins[0]] += 1
        check(sum(only.values()) == 105, "unique entries")
        for e in self.entries:
            lost = a - erase_refs(g, PAIRS[0], MATRIX, {e})
            check(len(lost & self.gone) == only[e], "individual edge loss")
        self.unique = only
        self.width_checks(product, integer, direct)
        self.boundaries()
        self.receiver_checks()

    def receiver_checks(self):
        g = self.g
        old, _, _, direct = self.sets
        rt = (cr.pp.RECEIVER, "PrimeOrb.LipschitzTest.all_bases",
                             "PrimeOrb.Separation.same_sextic")
        extra = {TENSOR+name for name in ("Layout.rel_pi._simp_1", "Layout.Pure.res",
                "WireGeometry.Between.eq_1", "Layout.subsingleton_of_supp")}
        base = g.visit([rt[0]], [PAIRS[0]]) & g.tensor
        for n in rt:
            full = self.tensor(n)
            cut = g.visit([n], [PAIRS[0]]) & g.tensor
            check(old <= full and g.names(full-old) == extra, "receiver difference")
            check(cut == base and g.counts(cut)[1:] == (359, 14) and
                  len(cut & direct) == 355, "receiver cut")
            check(not cut & (self.slice | self.gone) and len(direct | cut) == 5142,
                  "matrix or width reappears outside the price")
        self.receiver_paths = g.paths(rt[0], sorted(extra))

    def width_checks(self, product, integer, direct):
        g, w = self.g, self.width
        old = self.tensor("FieldTarget.RootedPrice.cannot_buy")
        now = self.tensor(cr.CONSUMER)
        check(len(now) == 106 and old == now | {w} and w not in now, "conditional test")
        check(g.names(self.callers) == {"FieldTarget.AxisTables.scale", "FieldTarget.AxisTables.column_bound",
              DIAG+"Patch.Polygon.Spot.child", DIAG+"Patch.Polygon.Spot.aux_card"}, "width uses")
        check(all(w not in g.types[u] for u in self.callers), "width type edge")
        check(len(self.slice) == 19 and len(self.slice & g.tensor) == 4 and
              sum(g.records[j][2] == "true" for j in self.slice) == 18, "width ancestors")
        # Enumerate complete routes on the verified acyclic subgraph.
        def enumerate_routes(path):
            here = path[-1]
            if here == w:
                yield path
                return
            for nxt in sorted(g.full[here] & self.slice, key=self.name):
                check(nxt not in path, "cycle at the width budget")
                yield from enumerate_routes(path + [nxt])
        self.routes = list(enumerate_routes([g.ids[cr.PAIR]]))
        arcs = {(a, b) for a in self.slice for b in g.full[a] & self.slice}
        check(arcs == {(a, b) for route in self.routes for a, b in zip(route, route[1:])}
              and len(arcs) == 23 and len(self.routes) == 6, "complete width paths")
        typed = {(self.name(a), self.name(b)) for a, b in arcs if b in g.types[a]}
        scale = "FieldTarget.AxisTables.scale"
        check(typed == {(scale+"_contract", scale), ("FieldTarget.AxisTables.small", scale)},
              "type edges on the six width paths")
        freq = Counter(path[-2] for path in self.routes)
        check(all(freq[k] == (3 if self.name(k) == scale else 1) for k in self.callers),
              "width route multiplicity")
        for mask in range(1 << len(self.callers)):
            banned = {k for bit, k in enumerate(sorted(self.callers)) if mask & (1 << bit)}
            retained = [p for p in self.routes if p[-2] not in banned]
            check(bool(retained) == (banned != self.callers), "final-edge cut")
        check(w in direct & integer and w not in self.tensor(cr.SLOTS) and w in self.tensor(cr.DESCENT),
              "width origin")
        left, right = [g.visit([PAIRS[k]], [PRODUCERS[k]]) & g.tensor for k in (2, 3)]
        check(left == product and right == product - {w}, "width at supplier cut")
        check(g.types[g.ids[PRODUCERS[2]]] == g.types[g.ids[PRODUCERS[3]]]
              == {g.ids["FieldTarget.CylinderTest.Separation"]}, "supplier type edges")
        for seq, supplier in ((self.sets[2], integer), (self.sets[3], direct)):
            check(left | supplier == right | supplier == seq, "two graph recombinations")
        check(len(integer - direct) == 41 and not direct - integer, "producer changes")
        check(Counter(g.records[i][0].removeprefix(DIAG) for i in integer - direct)
              == {"PhaseALoomHost": 19, "GrammarStep": 16, "PhaseA": 6}, "last step")
        check(w not in g.visit([cr.PAIR], ["PrimeOrb.Descent.descend"]),
              "shared descent removed with types retained")

    def boundaries(self):
        g = self.g
        def loaded(table, col):
            return {r["declaration"] for r in records(table)
                    if r["owner"].startswith(TENSOR) and r[col] == "1"}
        old, new = [loaded("Producer.tsv", x) for x in (MATRIX, cr.SEP)]
        check(len(old) == 4474 and len(new) == 4362 and new <= old
              and old-new == g.names(self.gone), "loaded producer set")
        local = loaded("PriceSets.tsv", cr.PAIR)
        joined = g.names(self.sets[3])
        extra = local - joined
        check(len(local) == 5153 and len(extra) == 16 and
              joined - local == {DIAG+"Crossing.Term.contract.eq_1"}, "loaded count")
        check(sum(n not in g.ids and n.startswith("_private."+DIAG+"SeparatorNumeric.")
                  for n in extra) == 13, "private helpers")
        check({n for n in extra if n in g.ids} ==
              {DIAG+"Graded.Numeric.assemblyStep", TENSOR+"Flat.width.eq_1", "AddMonoidHom.mk.congr_simp"},
              "changed entries")
        check(g.records[g.ids[DIAG+"Graded.Numeric.assemblyStep"]][0] == "OrbNumeric"
              and g.records[g.ids[TENSOR+"Flat.width.eq_1"]][0] == "OrbPriceScale"
              and g.ids["AddMonoidHom.mk.congr_simp"] in g.stop, "owner or resident")

    def row(self, j, line, first, final, role, reason):
        g, step = self.g, self.when[j]
        name = self.name(j)
        key = self.compact(j).split("._proof_")[0]
        check(int(line)>0 and role and reason and name.startswith(("_private."+DIAG, DIAG)), name)
        analogue(g, first, self.walks[step])
        analogue(g, final, self.walks[3])
        def listing(s):
            return ";".join(sorted(g.names(s))) or "-"
        def edges(k):
            parents = self.users[k][j]
            check(parents - {j}, name)
            by_type = {u for u in parents if j in g.types[u]}
            return listing(by_type), listing(parents-by_type)
        entries = {u for u, group in self.entry_uses.items() if j in group}
        return dict(zip(FIELDS, (name, g.records[j][0], g.records[j][2], STAGES[step],
                     listing(entries), *edges(0), *edges(step-1), key, line, first,
                     final, role, reason), strict=True))

    def verify(self, rows):
        g = self.g
        ranked = ranking(g)
        self.ranked = ranked
        exits = {x: ranked.get(x, ("Other", None)) for x in g.names(self.gone)}
        check(Counter(t for t, _ in exits.values()) == {"Poem":64, "Chapter":27, "Novel":1, "Other":20}
              and exits[DIAG + "Bus.Small.tile_len"] == ("Novel", 710), "original tier counts")
        by_key = {self.compact(i): i for i in self.gone}
        check(len(rows) == len(by_key) == len(self.gone) and
              {r["declaration"] for r in rows} == g.names(self.gone), "interview coverage")
        anchors = {short(r["declaration"]): r for r in rows if "._proof_" not in r["declaration"]}
        check(len(anchors) == 83, "numbered helpers")
        for stage, expected in zip(STAGES[1:], [(36,10,0,0,8), (11,4,0,0,3), (17,13,1,0,9)], strict=True):
            counts = Counter(exits[r["declaration"]][0] for r in rows if r["exit"] == stage)
            check(tuple(counts[t] for t in ("Poem", "Chapter", "Novel", "Epic", "Other")) == expected,
                  "tier counts for " + stage)
        for row in rows:
            i = g.ids[row["declaration"]]
            expect = self.row(i, *(row[k] for k in FIELDS[-5:]))
            check(row == expect, self.name(i))
            if "._proof_" in self.name(i):
                key = expect["anchor"]
                check(by_key[key] in self.users[0][i] and self.when[by_key[key]] == self.when[i], key)
                check(all(row[f] == anchors[key][f] for f in
                          ("owner", "old_line", "first_analogue", "final_analogue", "reason")), key)

    def trace(self, rows, query):
        match = [r for r in rows if query in (r["declaration"], short(r["declaration"]))]
        check(len(match) == 1, "supply one exact full or abbreviated name from Exits.tsv")
        r = match[0]
        n = r["declaration"]
        k = STAGES.index(r["exit"])
        print(n, r["role"], r["reason"], sep="\n")
        for src, dest in dict.fromkeys([(0, n), (k-1, n), (k, ref(r["first_analogue"].split("@")[0])),
                                      (3, ref(r["final_analogue"].split("@")[0]))]):
            print(STAGES[src], show_path(self.g.paths(PAIRS[src], [dest])[dest]))

    def table(self):
        print("Entry / among 112 / exclusive / all Tensor names lost if this reference alone is blocked")
        for j in sorted(self.entries, key=self.compact):
            left = erase_refs(self.g, PAIRS[0], MATRIX, {j})
            print(self.compact(j), len(self.entry_uses[j]), self.unique[j], len(self.sets[0]-left))

    def width_paths(self):
        g = self.g
        for route in self.routes:
            print(show_path([[self.name(route[0]), "root"]] +
                            [[self.name(j), "type" if j in g.types[i] else "additional"]
                             for i, j in zip(route, route[1:])]))
        print("All 19 affected names including the endpoints")
        print("\n".join(sorted(g.names(self.slice))))

    def markdown(self, rows):
        def tier(row):
            value = self.ranked.get(row["declaration"])
            return f"{value[0]} · rank {value[1]:,}" if value else "Outside the theorem ranking"
        out = ["# Exit interviews for the 112 Tensor declarations", "",
               "[Summary and causes](Exit.md) · [Full names and incoming edges](Exits.tsv) · "
               "[Check the paths](CheckExits.py) · [Original tiers](../../../verification/liu-cylinder/research/prime-orb/Ranking.md)", "",
               "Each heading links to the earlier source. The text explains the job it did and where "
               "that job moved. An analogue can have a different hypothesis, parameter or conclusion. "
               "The checker verifies reachability and the membership of the groups. "
               "The description of each job comes from reading the proofs.", "",
               "The 83 entries below include constructors and record fields. I list all 29 numbered "
               "proofs under the declarations that used them. A helper number alone gives no separate "
               "mathematical interpretation. Names omit the common Diagonal prefix or a private module prefix.", "",
               "Users belong to the last of the four proofs that still reaches the name. "
               "A superscript T marks a reference already present in the user's type. Other references "
               "occur outside its type, including constructor links. The table retains the three "
               "constructor self-links. For each name, the TSV also records all users in the original proof.", "",
               "[Schedule](#schedule) · [Integer](#integer) · [Direct](#direct)", ""]
        intros = {
            "Schedule": "54 originals leave when two scheduled runs replace the all-parameter interface.",
            "Integer": "18 more leave when a failed expansion yields an integer test at a specified width.",
            "Direct": "The final 40 originals leave when the compression gets flexible widths and a revised row bound."}
        def users(row):
            result = []
            for role, tag in (("last_type_users", "<sup>T</sup>"), ("last_other_users", "")):
                if row[role] != "-":
                    result.extend("`"+short(n)+"`"+tag for n in row[role].split(";"))
            return ", ".join(result)
        groups = defaultdict(list)
        for row in rows:
            groups[row["anchor"]].append(row)
        current = None
        for key, group in groups.items():
            row, *helpers = group
            first = row["exit"]
            check(short(row["declaration"]) == key, "parent first")
            if first != current:
                current = first
                out.extend([f"## {first}", "", intros[first], ""])
            owner = row["owner"].removeprefix(DIAG)
            url = OLD + owner + ".lean#L" + row["old_line"]
            stage = STAGES.index(first)
            a, link = analogue(self.g, row["first_analogue"], self.walks[stage])
            b, end = analogue(self.g, row["final_analogue"], self.walks[3])
            out.extend([f"### [`{key}`]({url})", "", f"*{tier(row)}*", "", row["role"] + " " + row["reason"], ""])
            if link == end:
                out.append(f"The direct proof uses {end}.")
            else:
                out.append(f"The {first} proof uses {link}. The direct proof uses {end}.")
            out.extend(["", "**Last users**  " + users(row), ""])
            for z in helpers:
                out.extend(["* `" + short(z["declaration"]) + "` (" + tier(z) + ") was used by " + users(z) + ".", ""])
        return "\n".join(out).rstrip() + "\n"


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--trace", metavar="NAME", help="Exact old name, abbreviated or fully qualified")
    ap.add_argument("--entries", action="store_true", help="Audit each original entry separately")
    ap.add_argument("--receiver", action="store_true", help="Show the four additional receiver paths")
    ap.add_argument("--width", action="store_true", help="Show four width uses and all affected names")
    ap.add_argument("--render", action="store_true", help="Regenerate ExitInterviews.md from Exits.tsv")
    opts = ap.parse_args()
    audit = Interview(graph())
    audit.checks()
    rows = records("Exits.tsv")
    audit.verify(rows)
    md = audit.markdown(rows)
    dest = HERE / "ExitInterviews.md"
    if opts.render:
        dest.write_bytes(md.encode())
    check(md == dest.read_text(encoding="utf-8"), "interview text differs")
    print("112 omissions, 13 affected modules, 12 direct entries, 822 local names retained.")
    print("First omitted from Schedule / Integer / Direct: 54 / 18 / 40.")
    print("Checked reachability, supplied type edges and the 19-name width comparison.")
    if opts.entries:
        audit.table()
    if opts.width:
        audit.width_paths()
    if opts.receiver:
        for path in audit.receiver_paths.values():
            print(show_path(path))
    if opts.trace:
        audit.trace(rows, opts.trace)


if __name__ == "__main__":
    main()
