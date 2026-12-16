"""Check the actual fixed boxes and the two-cutoff arithmetic in LiuMomentReuse.

Usage: python liu_moment_reuse.py DottieFixedArcInputs.lean [signed-blocks.json [moments.json.gz]]
The optional second argument is the 2026-11-21 Gaussian rectangle archive.
Its decimal endpoints are used as data. They do not certify the underlying
Dirichlet sums. No moment collection is performed.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
import gzip
import json
import re
import sys

S = 2**64
M = 276824064
N = 1442840576
ARCHIVE_SHA256 = "d2ec499eee35504d6c4e83e3b92cf6506fedd5e65a774d31d51b8d9d7a5fc121"


def rows(lean, name, count):
    body = lean.split("def " + name + " (k : ℕ) : Rect :=", 1)[1].split("] : List Rect", 1)[0]
    raw = re.findall(r"⟨⟨(-?\d+), (-?\d+)⟩, ⟨(-?\d+), (-?\d+)⟩⟩", body)
    assert len(raw) == count
    return [[(int(r), int(i)) for r, i in (row[:2], row[2:])] for row in raw]


def ball(s):
    assert s.startswith("[") and s.endswith("]")
    mid, rad = map(F, s[1:-1].split(" +/- "))
    assert rad >= 0
    return mid-rad, mid+rad


def nearest_tick(x):
    return (x + F(1, 2)) // 1


def unpadded(j, a, b):
    pad = (S * 32**j + 999999) // 1000000
    return a+pad, b-pad


def check_boxes(lean_path):
    lean = lean_path.read_text(encoding="utf-8")
    sharp = rows(lean, "fixedSharpInput", 11)
    reference = rows(lean, "fixedReferenceInput", 6)
    for boxes in (sharp, reference):
        for j, pair in enumerate(boxes):
            for lo, hi in pair:
                radius = F(hi-lo, 2*S*32**j)
                assert F(1, 10**6) <= radius < F(1, 10**6) + F(1, S)
                a, b = unpadded(j, lo, hi)
                assert b-a == 1
                tick = nearest_tick(F(lo+hi, 2*32**j))
                assert tick == (lo+hi+32**j) // (2*32**j)
                assert max(abs(F(a,32**j)-tick), abs(F(b,32**j)-tick)) <= 1
    assert sharp[0][0] == (11387620083147453589, 11387656976635601010)
    print("All 34 normalized component radii lie in [10^-6, 10^-6 + 2^-64)")
    print("All 34 candidate unpadded components span exactly one unnormalized tick")
    print("First seven normalized sharp midpoint candidates",
          [[nearest_tick(F(a+b, 2*32**j)) for a, b in pair]
           for j, pair in enumerate(sharp[:7])])
    print("Sharp midpoint accuracy remains a separate input")
    return reference


def check_prefix(archive, prefix_path):
    """Rebuild the joint interval constraints from two independent archive files."""
    raw = gzip.decompress(prefix_path.read_bytes())
    assert sha256(raw).hexdigest() == archive["archived_moment_file_sha256"]
    start = archive["archived_prefix"]
    cutoff = archive["cutoffs"][str(start)]
    assert json.loads(raw)["cutoffs"][str(start)] == cutoff
    assert cutoff["norm_sha256"] == archive["archived_prefix_integer_sha256"]

    def intervals(record):
        assert record["divided_by_factorial"] is True
        assert len(record["moments"]) == 17
        return [ball(record["mass"])] + [
            ball(value) for pair in record["moments"] for value in pair
        ]

    # Every step restricts the running interval by the next printed endpoint.
    # Empty intersection means the prefix, block and endpoint cannot all hold.
    running = intervals(cutoff)
    count, previous = cutoff["nonzero"], start
    for i, end in enumerate(sorted(map(int, archive["blocks"])), 1):
        block = archive["blocks"][str(end)]
        assert previous == block["lo_excluded"] < end == block["hi_included"]
        cutoff = archive["cutoffs"][str(end)]
        count += block["nonzero"]
        assert count == cutoff["nonzero"]
        merged = []
        for (a, b), (c, d), (e, f) in zip(
                running, intervals(block), intervals(cutoff), strict=True):
            lo, hi = max(a+c, e), min(b+d, f)
            assert lo <= hi, (end, len(merged))
            merged.append((lo, hi))
        running, previous = merged, end
        if end == M:
            assert i == 8
            print("Reference cutoff joined to the original prefix through 8 signed blocks")
    assert start < M <= previous and str(M) in archive["blocks"]
    assert len(archive["blocks"]) == 24
    print("24 successive overlaps checked for 34 components and absolute mass")


def check_reference(reference, archive_path, prefix_path=None):
    raw = archive_path.read_bytes()
    assert sha256(raw).hexdigest() == ARCHIVE_SHA256
    archive = json.loads(raw)
    if prefix_path is not None:
        check_prefix(archive, prefix_path)
    record = archive["cutoffs"][str(M)]
    assert record["divided_by_factorial"] is True and len(record["moments"]) == 17
    stored, maxdist, largest = [], F(0), F(0)
    for j, pair in enumerate(record["moments"]):
        out = []
        for c, value in enumerate(pair):
            lo, hi = ball(value)
            lo, hi = lo*S/32**j, hi*S/32**j
            tick = nearest_tick((lo+hi)/2)
            assert max(abs(lo-tick), abs(hi-tick)) < F(1,2)
            largest = max(largest, hi-lo)
            out.append(tick)
            if j < 6:
                a, b = unpadded(j, *reference[j][c])
                assert F(a,32**j) <= lo <= hi <= F(b,32**j)
                midpoint = F(a+b, 2*32**j)
                maxdist = max(maxdist, abs(midpoint-lo), abs(midpoint-hi))
        stored.append(out)
    assert maxdist < F(154,1000)
    assert largest < F(3,10**19)
    print("All six reference moments fit the candidate unpadded components")
    print("All 17 archived reference intervals select unique normalized nearest ticks")
    print("First twelve normalized reference ticks", stored[:12])
    return stored


def check_budget():
    # Wider disk includes the reflected circle. Suffix logs lie in [19.4,21.1].
    assert 2**28 <= M and N <= 2**28 * F(27, 5)
    assert 28 * F(6931471805, 10**10) >= F(97,5)
    assert (28 * F(6931471808, 10**10) + 3 * F(10986122888, 10**10)
            - F(16094379123, 10**10)) <= F(211, 10)
    r = F(67,2048)
    prefix = 76000 * F(2054,1000) * (11*r)**12 / (2**11 * factorial(12))
    suffix = 76000 * F(2054,1000) * (F(17,20)*r)**7 / (2**6 * factorial(7))
    assert prefix < F(751,10**15)
    assert suffix < F(6223,10**15)
    epsilon = F(1, 2**47)
    tau = F(2, S)
    term = 2*epsilon*8 + (152000+2*epsilon)*tau
    assert F(6974,10**15) + 19*term + 2*tau < F(95,10**13)
    assert F(2*N,2**79) + F(1,S) <= epsilon
    print("Seven suffix moments, raw interpolation error < 6.223e-12")
    print("Split total < 9.5e-12 with complex input errors <= 2^-47")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O so the checks execute")
    if len(sys.argv) not in (2, 3, 4):
        raise SystemExit(__doc__)
    check_budget()
    inputs = check_boxes(Path(sys.argv[1]))
    if len(sys.argv) >= 3:
        check_reference(inputs, *map(Path, sys.argv[2:]))
