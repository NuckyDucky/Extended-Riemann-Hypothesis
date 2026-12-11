"""Cross-check the motion bounds with the earlier polygon winding and line-sign method."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MODELS = HERE.parent / "painted-disk-203"
sys.path.insert(0, str(MODELS))
from count32 import count_slab


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    prior = json.loads((MODELS / "count34.json").read_text())
    total = prior["class_factor_count_through_abs_height_34"]
    result = {"class_count_at_34": total, "bands": []}
    for ceiling in (35, 36, 37):
        band = count_slab(ceiling)
        total += band["reflected_increment"]
        result["bands"].append(band)
    result["class_count_at_37"] = total
    if args.check and result != json.loads((HERE / "census.json").read_text()):
        raise SystemExit("Winding and sign certificates differ from the stored census")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
