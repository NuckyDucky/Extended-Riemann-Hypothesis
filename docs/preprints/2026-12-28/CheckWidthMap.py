"""Compare the offline width map with the two independent graph records."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from CheckWidth import check_matrix, check_local
import CheckExits as ex


def build():
    case = ex.Interview(ex.graph())
    case.checks()
    rows = ex.records("Exits.tsv")
    case.verify(rows)
    check_matrix(case)
    check_local(case)
    g = case.g
    interviews = []
    for row in rows:
        def users(a, b):
            return [ex.short(name)+(" (type)" if role == a else "")
                    for role in (a, b) if row[role] != "-" for name in row[role].split(";")]
        def analogue(key):
            field, num = row[key].rsplit("@", 1)
            owner = g.records[g.ids[ex.ref(field)]][0]
            return [field,owner,int(num)]
        i = g.ids[row["declaration"]]
        if "._proof_" in row["declaration"]:
            j = next(x for x in rows if ex.short(x["declaration"]) == row["anchor"])
            job = j["role"]
        else:
            job = ""
        tier, rank = case.ranked.get(row["declaration"], ("Other", None))
        interviews.append(dict(name=ex.short(row["declaration"]), tier=tier, rank=rank,
            module=row["owner"].removeprefix(ex.DIAG),
            oldLine=int(row["old_line"]), first=analogue("first_analogue"), final=analogue("final_analogue"),
            anchor=row["anchor"], role=row["role"], job=job, reason=row["reason"],
            exit=row["exit"], before=users("original_type_users", "original_other_users"),
            last=users("last_type_users", "last_other_users"),
            entries=[ex.short(n) for n in row["entry_points"].split(";")],
            path=[ex.short(n) for n, _ in g.paths(ex.PAIRS[0],[case.name(i)])[case.name(i)]]))
    all_routes = [[case.compact(j).removeprefix("FieldTarget.").removeprefix("Patch.Polygon.")
                   for j in route] for route in case.routes]
    prefix = []
    for group in zip(*all_routes):
        if len(set(group)) != 1:
            break
        prefix.append(group[0])
    ex.check(len(prefix) == 8 and len(interviews) == 112, "common route and interviews")
    routes = [r[len(prefix):-1] for r in all_routes]
    parents = {"AxisTables.scale": 3, "AxisTables.column_bound": 1, "Spot.aux_card": 1, "Spot.child": 1}
    ex.check(Counter(r[-1] for r in routes) == parents, "width parents")
    return dict(exits=interviews, prefix=prefix, routes=routes, focus="Crossing.Term.width")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--render",action="store_true",help="Update the data block in the existing HTML")
    args = ap.parse_args()
    dest = HERE/"WidthMap.html"
    src = dest.read_text(encoding="utf-8")
    start = '<script type="application/json" id="evidence">'
    head, data = src.split(start)
    existing, tail = data.split("</script>",1)
    expected = json.dumps(build(),separators=(",",":"),ensure_ascii=False).replace("<",r"\u003c")
    if args.render:
        dest.write_bytes((head+start+expected+"</script>"+tail).encode())
    elif expected != existing:
        raise ValueError("WidthMap data differ")
    print("All 112 interviews and all six width routes matched.")


if __name__ == "__main__":
    main()
