"""Replay the class-factor counts at heights 33 and 34."""

import argparse
import json
from pathlib import Path

from count32 import count_slab


def count(height=33):
    previous_path = Path(__file__).with_name(f'count{height-1}.json')
    previous = json.loads(previous_path.read_text())
    previous_count = previous[f'class_factor_count_through_abs_height_{height-1}']
    result = count_slab(height)
    result[f'class_factor_count_through_abs_height_{height}'] = previous_count + result['reflected_increment']
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int, choices=[33, 34], default=33)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = count(args.height)
    receipt = Path(__file__).with_name(f'count{args.height}.json')
    if args.check and result != json.loads(receipt.read_text()):
        raise SystemExit('Rerun differs from saved census')
    print(json.dumps(result, indent=2))
