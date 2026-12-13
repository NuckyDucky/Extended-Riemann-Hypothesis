"""Complete larger windows at the same two exponents as the initial eight windows."""
import json
from pathlib import Path
from check_restricted_area import check, prime_events
from check_rational_riesz import SCALE

SAMPLES = (20, 24, 32)


if __name__ == "__main__":
    support, events = prime_events(SAMPLES[-1]**5)
    boundaries = sorted(events)
    rows = [check(t, support, events, boundaries) for t in SAMPLES]
    result = {"delta": "1/4", "eta": "1/4", "startLog": "4 log t",
              "fixedPointScale": SCALE, "windows": rows}
    dest = Path(__file__).with_name("farther-positive-areas.json")
    dest.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    for row in rows:
        print(row["t"], row["positiveAreaScaled"], row["allowance"], row["verdict"])
