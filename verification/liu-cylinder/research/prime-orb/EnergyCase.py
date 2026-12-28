"""Bind the load, rank and energy proofs to their checked sources."""
from pathlib import Path
import re

import Replay as r
from Comparison import ALLOWED, registered
from PricePaths import Graph
import WidthCase

HERE = Path(__file__).resolve().parent / "width"
ROOT = "PrimeOrb.Direct.pair_by_energy"
FINAL = "PrimeOrbEnergy29"
AUDIT = "EnergyAudit"
RAW = "PrimeOrbRawWitness29"
RANK = "PrimeOrbRawRank29"
GAP = "PrimeOrbPatchGap29"
TRANSFER = "PrimeOrbPatchTransfer29"
CHILD = "PrimeOrbPatchChild29"
SIZES = {RAW: 5, RANK: 4, GAP: 9, TRANSFER: 5, CHILD: 2, FINAL: 10}
NO_AXIOMS = "PrimeOrb.Energy.four_sites"


def specification():
    audit = r.read(HERE / (AUDIT + ".lean"))
    def group(tag):
        body = audit.split("let " + tag + " : List Name := [", 1)[1].split("]", 1)[0]
        return re.findall(r"`([A-Za-z0-9_.]+)", body)
    banned, required = group("prohibited"), group("required")
    r.check(len(banned) == len(set(banned)) == 46 and
            len(required) == len(set(required)) == 18, "energy audit lists")
    r.check({WidthCase.ROOT, WidthCase.WIDTH, "sorryAx"} <= set(banned) and
            {"PrimeOrb.Energy.total_load", "PrimeOrb.PatchGap.drop_two",
             "PrimeOrb.Energy.least", WidthCase.CAPACITY} <= set(required), "energy scope")
    return set(banned), set(required)


def audit_result(log):
    r.check(re.fullmatch(re.escape(ROOT) + r" checked [1-9]\d* declarations including the root, "
                         r"missing 0, excluded 46, required 18", log.strip()), "energy closure")


def attach(roots, registry):
    modules = r.json_data(HERE / "Energy.json")["modules"]
    r.check(set(modules) == set(SIZES) | {AUDIT}, "energy inventory")
    specification()
    used = set().union(*(set(items) for items in registry.values()))
    for mod, record in modules.items():
        source = (HERE / (mod + ".lean")).read_bytes()
        r.check(r.digest(source) == record["source_sha256"], mod)
        local = source
        if mod == GAP:
            r.check(source.endswith(b"\n"), "line ending")
            local = source[:-1] + b"\r\n"
        if mod == TRANSFER:
            r.check(source.startswith(b"import OrbDirectPair\n"), "transfer imports")
            local = source.replace(b"import OrbDirectPair\n", b"import DirectProbe\n", 1)
        r.check(r.digest(local) == record["checked_sha256"], "local source " + mod)
        r.check(record["imports"] == re.findall(r"^import ([A-Za-z0-9_.]+)$", source.decode(), re.M),
                "import list " + mod)
        log = "\n".join(record["log"][1:])
        if mod == AUDIT:
            r.check(record["imports"] == [FINAL] and not record["axioms"], "audit inputs")
            audit_result(log)
            continue
        names = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", source.decode(), re.M)
        r.check(len(names) == len(set(names)) == SIZES[mod] and not used.intersection(names), mod)
        r.check(mod not in registry and mod not in roots, "duplicate module " + mod)
        records = {name: set(values) for name, values in record["axioms"].items()}
        r.check(records == {n: set() if n == NO_AXIOMS else ALLOWED for n in names}, "axioms " + mod)
        registered({mod: records}, log, mod)
        roots[mod], registry[mod] = source, records
        used.update(names)
    r.check(ROOT in registry[FINAL] and NO_AXIOMS in registry[FINAL], "energy targets")
    print("Matched six energy sources and 35 targets plus the separate audit.", flush=True)


def walk(run, libs):
    log = run(AUDIT, HERE, [AUDIT + ".lean"], libs)
    audit_result(log)
    print(log.strip(), flush=True)


def validate(g):
    banned, needed = specification()
    old, new = (g.visit([name]) for name in (WidthCase.ROOT, ROOT))
    uses = g.names(new)
    r.check(not uses.intersection(banned) and needed <= uses, "energy route changed")
    r.check(g.types[g.ids[ROOT]] == g.types[g.ids[WidthCase.ROOT]], "energy pair type edges")
    r.check(g.names(old) >= {n for n in banned if n.endswith("_by_budget")}, "width route")
    for name in ("PrimeOrb.RawWitness.exact_widths", "PrimeOrb.RawWitness.raw_witness"):
        r.check(not g.visit([name]).intersection(g.tensor), "raw proof used Tensor")
    print("ENERGY_PAIR project/tensor/owners", g.counts(new), "previous", g.counts(old), flush=True)


def check_export(out):
    folder = out / "work" / r.B.name / "walk-Comparison"
    rows = [s.split("\t") for s in r.read(folder / "graph.tsv").splitlines()]
    validate(Graph(rows, r.read(folder / "resident.txt").splitlines()))
