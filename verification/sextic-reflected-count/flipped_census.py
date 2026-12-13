"""Check the frozen eighth-band counts using polygon winding and independent line brackets."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from census import count_slab

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    predicted = json.loads((HERE / "flipped_edges.json").read_text())
    previous = json.loads((HERE / "census.json").read_text())
    fresh = [count_slab(h) for h in (38,39)]
    brackets = [root for band in previous["bands"]+fresh for root in band["critical_line_root_brackets"]]
    for band in predicted["bands"]:
        a, b = (Fraction(k,8) for k in band["heights_over_8"])
        count = sum(a < Fraction(root["numerators"][0],root["denominator"]) and
                    Fraction(root["numerators"][1],root["denominator"]) < b for root in brackets)
        if count != band["zeros"]:
            raise ArithmeticError(f"Line count differs between heights {a} and {b}")
    result = {"class_count_at_37": previous["class_count_at_37"], "bands": fresh,
              "class_count_at_39": previous["class_count_at_37"]+sum(v["reflected_increment"] for v in fresh)}
    if args.check and result != json.loads(Path(__file__).with_suffix(".json").read_text()):
        raise SystemExit("Polygon and line cross-check differs from the saved result")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
