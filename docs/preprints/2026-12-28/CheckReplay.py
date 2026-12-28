"""Verify the project graph behind the hosted comparison without running Lean.

Python 3.11+. Optionally supply the exact original orb-extras archive. This
checks records and reachability. Kernel evidence comes from the cited run.
"""
import argparse
import csv
import gzip
import hashlib
import json
from pathlib import Path
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ORB = HERE.parents[2] / "verification/liu-cylinder/research/prime-orb"
BASE = ORB / "orb-reinforce28"
sys.path.insert(0, str(ORB))
import PricePaths as pp


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def numbered(base, raw):
    """Compare by declaration name, allowing different orders in Lean hash maps."""
    lines = [s.split("\t") for s in raw.decode("utf-8-sig").splitlines()]
    names = [r[1] for r in lines]
    require(len(set(names)) == len(names) and base.keys() <= set(names), "name coverage")
    order = base.copy()
    for n in sorted(set(names) - order.keys()):
        order[n] = len(order)
    convert = [order[n] for n in names]
    fresh = [None] * len(lines)
    for i, row in enumerate(lines):
        require(len(row) == 6, "expected graph with type dependencies")
        for j in (4, 5):
            ids = pp.Mapping.indices(row[j])
            require(all(0 <= k < len(names) for k in ids), "bad edge")
            row[j] = ",".join(map(str, sorted(convert[k] for k in ids)))
        fresh[convert[i]] = row
    return fresh


def baseline():
    rows, ids, _ = pp.Mapping.read(BASE / "clients-Final")
    for r in rows:
        for j in (4, 5):
            r[j] = ",".join(map(str, sorted(pp.Mapping.indices(r[j]))))
    return rows, ids


def serial(rows):
    return "".join("\t".join(r) + "\n" for r in rows).encode()


def apply_delta(rows, meta, path="ReplayDelta.tsv"):
    data = (HERE / path).read_bytes()
    require(sha(data) == meta["delta_sha256"], "delta digest")
    seen = set()
    for row in csv.DictReader(data.decode().splitlines(), delimiter="\t", quoting=csv.QUOTE_NONE):
        idx = int(row.pop("index"))
        require(0 <= idx <= len(rows) and idx not in seen, "unexpected change")
        seen.add(idx)
        fields = [row[k] for k in ("module", "name", "theorem", "unsafe", "references", "type_references")]
        require(idx == len(rows), "only new names allowed in the extension")
        for j in (4, 5):
            if fields[j] == "-":
                fields[j] = ""
        rows.append(fields)
    require(len(seen) == meta["changed_or_new"] and len(rows) == meta["nodes"], "delta count")
    require(sha(serial(rows)) == meta["normalized_sha256"], "graph digest")


def selected():
    old = [s[7:] for s in (BASE / "ReplayFinal.log").read_text(encoding="utf-8-sig").splitlines()
           if s.startswith("CLIENT ")]
    with (ORB / "Comparisons.tsv").open(encoding="utf-8-sig", newline="") as f:
        new = list(csv.DictReader(f, delimiter="\t"))
    additions = {x["theorem"]: x["module"] for x in new}
    require(len(old) == 278 and len(new) == len(additions) == 210, "target counts")
    for x in new:
        require(sha((ORB / "comparison" / (x["module"] + ".lean")).read_bytes()) == x["source_sha256"],
                x["module"])
    clients = {**dict.fromkeys(old), **additions}
    require(len(clients) == 488, "overlapping targets")
    return clients


DIRECT = "PrimeOrb.Direct."
SCHEDULE = "PrimeOrb.Schedule.pair"
INTEGER = "PrimeOrb.Integer.pair"
PAIR = DIRECT + "pair"
SEP = DIRECT + "separation"
CONSUMER = DIRECT + "cannot_buy"
FOUR = "PrimeOrb.Four.pair"
SLOTS = "PrimeOrb.Slots.windows"
DESCENT = "PrimeOrb.Descent.failed_patch"
FAILURE = DIRECT + "failure"
FIT = "FieldTarget.RootedPrice.Fit"
DYADIC = "FieldTarget.AxisResidue.dyadic"
ROOTS = [pp.ROOT, pp.A, pp.B, SCHEDULE, INTEGER, PAIR, FOUR, FAILURE, SEP,
         SLOTS, DESCENT, CONSUMER, "PrimeOrb.Compare.endpoint"]


def measure(g):
    """Use exactly the same resident, name and module conventions on each route."""
    reached = {n: g.visit([n]) for n in ROOTS}
    tensor = {n: closure & g.tensor for n, closure in reached.items()}
    old = tensor[pp.ROOT]
    rows = {}
    for n, group in reached.items():
        x = tensor[n]
        rows[n] = dict(zip(("project", "tensor", "owners"), g.counts(group)))
        rows[n].update(shared=len(x & old), omitted=len(old - x), added=len(x - old))
    require(g.counts(reached[pp.ROOT]) == (8455, 5250, 94), "reported baseline")
    require(old == tensor[pp.A] | tensor[pp.B], "earlier price")
    require(tensor[PAIR] == tensor[FOUR] | tensor[FAILURE], "price decomposition")
    require(tensor[SEP] == tensor[SLOTS] | tensor[DESCENT], "test decomposition")
    require(tensor[PAIR] <= tensor[INTEGER] <= tensor[SCHEDULE], "nested routes")
    direct = g.names(reached[PAIR])
    consumer = g.names(reached[CONSUMER])
    require({FIT, DYADIC} <= direct and not {FIT, DYADIC} & consumer, "test application")
    forbidden = {pp.A, pp.B, pp.ROOT, pp.CHOOSE, "FieldTarget.RootedPrice.obstruction",
                 "FieldTarget.RootedPrice.direct", "FieldTarget.RootedPrice.cannot_buy",
                 "FieldTarget.RootedPrice.nonTree"}
    require(not forbidden & direct, "old price supplier")
    parents = {n: sorted(g.records[i][1] for i in reached[PAIR] if g.ids[n] in g.full[i])
               for n in (FIT, DYADIC)}
    require(parents[FIT] == ["FieldTarget.CylinderTest.fit", "FieldTarget.RootedPrice.local_rule"]
            and parents[DYADIC] == ["FieldTarget.CylinderTest.fit"], "incoming routes")
    return dict(roots=rows, parents=parents, pair_intersection=len(tensor[FOUR] & tensor[FAILURE]),
                producer_intersection=len(tensor[SLOTS] & tensor[DESCENT]),
                new_to_matrix=len(tensor[SEP] - tensor[pp.A]),
                absent_from_test=len(tensor[pp.A] - tensor[SEP]),
                direct_additions=sorted(g.names(tensor[PAIR] - old)),
                direct_omissions=sorted(g.names(old - tensor[PAIR])))


def report(logs, clients, graph):
    replay, walk, outside = (logs[k] for k in ("ReplayComparison", "WalkComparison", "LibraryComparison"))
    def lines(rec, key):
        return [s[len(key) + 1:] for s in rec.splitlines() if s.startswith(key + " ")]
    def single(rec, key):
        values = lines(rec, key)
        require(len(values) == 1, key)
        return values[0]
    require(sorted(lines(replay, "CLIENT")) == sorted(clients), "kernel targets")
    require(sorted(lines(walk, "AUDIT")) == sorted(clients), "audited targets")
    original = (BASE / "ReplayFinal.log").read_text(encoding="utf-8-sig")
    retired = sorted(lines(replay, "RETIRED"))
    require(len(retired) == 8 and retired == sorted(lines(original, "RETIRED")), "eight replacements")
    axioms = sorted(lines(outside, "ALLOWED_AXIOM"))
    require(axioms == ["Classical.choice", "Quot.sound", "propext"], "axiom list")
    project = graph.names(graph.visit(clients))
    local = single(walk, "LOCAL_UNION").split()
    external = single(outside, "EXTERNAL_UNION").split()
    require(local[:2] == [str(len(project)), "SEEDS"] and len(local) == 3, "local walk")
    require(external[1:] == ["MISSING", "0", "REJECTED", "0"], "external walk")
    kernel = single(replay, "KERNEL_REPLAY")
    require(kernel.split()[2] == str(len(graph.ids) - len(graph.unsafe)), "eligible names")
    require(kernel.split()[5] == str(len(graph.stop)), "already present")
    return dict(kernel=kernel, project=len(project), seeds=int(local[2]), external=int(external[0]),
                missing=int(external[2]), rejected=int(external[4]), clients=len(clients),
                replacements=retired, axioms=axioms)


def verify_baseline(path, metadata):
    """Read the pinned baseline logs in place, with the same line-ending rule."""
    require(sha(path.read_bytes()) == metadata["sha256"], "baseline artifact digest")
    with zipfile.ZipFile(path) as z:
        require(len(z.namelist()) == len(set(z.namelist())), "duplicate baseline entry")
        require(sum(i.file_size for i in z.infolist()) <= 160_000_000, "baseline size")
        require(len(metadata["logs"]) == 13, "baseline scope")
        for n, digest in metadata["logs"].items():
            raw = z.read("logs/" + n).replace(b"\r\n", b"\n")
            require(sha(raw) == digest == sha((BASE / n).read_bytes().replace(b"\r\n", b"\n")),
                    "baseline artifact " + n)


def from_zip(path, checksum, ids, clients=None):
    """Read data only, never extract or run files from the archive."""
    require(sha(path.read_bytes()) == checksum, "original artifact digest")
    with zipfile.ZipFile(path) as z:
        require(len(z.namelist()) == len(set(z.namelist())), "duplicate entries")
        require(sum(i.file_size for i in z.infolist()) <= 160_000_000, "archive size")
        logs = {name + "Comparison": z.read("logs/" + name + "Comparison.log").decode()
                for name in ("Replay", "Walk", "Library")}
        files = {name: gzip.decompress(z.read("comparison-" + name + ".gz"))
                 for name in ("graph.tsv", "project.txt", "outside.txt", "resident.txt")}
        official = json.loads(z.read("Comparison.json"))
    raw = files["graph.tsv"]
    require(sha(raw) == official["graph_sha256"], "original graph digest")
    rows = numbered(ids, raw)
    resident = sorted(files["resident.txt"].decode().splitlines())
    g = pp.Graph(rows, resident)
    if clients is None:
        clients = selected()
    counts = report(logs, clients, g)
    require(g.names(g.visit(clients)) == set(files["project.txt"].decode().splitlines()), "project closure")
    require(counts["external"] == len(set(files["outside.txt"].decode().splitlines())), "external count")
    require(set(official["roots"]) == {n for n in clients if clients[n]}, "comparison entries")
    for n, record in official["roots"].items():
        require(g.counts(g.visit([n])) == tuple(record[k] for k in ("project", "tensor", "owners")), n)
    evidence = dict(walk=counts, log_sha256={name: sha(log.encode()) for name, log in logs.items()},
                    graph_sha256=sha(raw), normalized_sha256=sha(serial(rows)),
                    residents=resident, nodes=len(rows), price=measure(g))
    return rows, evidence


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="Optional ZIP of the exact joined job named in Replay.json")
    parser.add_argument("--baseline-archive", type=Path, help="Optional ZIP of the matching baseline job")
    args = parser.parse_args()
    receipt = json.loads((HERE / "Replay.json").read_text(encoding="utf-8"))
    data = receipt["comparison"]
    rows, ids = baseline()
    require(len(rows) == 80047 and data["changed_or_new"] == 698, "extension size")
    require(data["residents"] == sorted((BASE / "clients-Final/resident.txt").read_text(encoding="utf-8-sig").splitlines()),
            "resident set changed")
    apply_delta(rows, data)
    clients = selected()
    g = pp.Graph(rows, data["residents"])
    for name, owner in clients.items():
        row = rows[g.ids[name]]
        require(row[2] == "true" and (not owner or owner == row[0]), name)
    require(measure(g) == data["price"], "price comparison")
    counts = data["walk"]
    require(len(clients) == counts["clients"] and len(g.visit(clients)) == counts["project"], "project count")
    require(not counts["missing"] and not counts["rejected"] and len(counts["replacements"]) == 8, "audit")
    require(counts["axioms"] == ["Classical.choice", "Quot.sound", "propext"], "axioms")
    require(len(receipt["baseline"]["logs"]) == 13, "baseline logs")
    for name, digest in receipt["baseline"]["logs"].items():
        require(Path(name).name == name and name.endswith(".log"), "baseline name")
        require(sha((BASE / name).read_bytes().replace(b"\r\n", b"\n")) == digest, name)
    if args.baseline_archive:
        verify_baseline(args.baseline_archive, receipt["baseline"])
        print("Matched all 13 archived logs against the exact baseline artifact.")
    if args.archive:
        _, fresh = from_zip(args.archive, receipt["extras"]["sha256"], ids)
        require(all(fresh[k] == data[k] for k in fresh), "archive differs")
        print("Exact artifact, original graph and all 210 comparison records match.")
    print("Project comparison using the recorded", len(g.stop), "resident declarations")
    for name, x in data["price"]["roots"].items():
        print(name, x["tensor"], "Tensor declarations in", x["owners"], "modules")
    print("Checked the project graph for", len(clients), "targets.")
    print("The external walk and kernel results are records from GitHub Actions.")


if __name__ == "__main__":
    main()
