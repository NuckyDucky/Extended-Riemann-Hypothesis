"""Find certified large primes in each of the three Frobenius classes on 1 modulo 12."""
import json
from pathlib import Path
from check_restricted_area import multiply_mod_cubic

BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
SMALL = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
EXPONENTS = (128, 256, 512, 1024)


def frobenius_x(p):
    value, generator = (1, 0, 0), (0, 1, 0)
    exponent = p
    while exponent:
        if exponent & 1:
            value = multiply_mod_cubic(value, generator, p)
        generator = multiply_mod_cubic(generator, generator, p)
        exponent //= 2
    return value


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def gcd_degree(poly, divisor, p):
    poly, divisor = trim(poly[:]), trim(divisor[:])
    while divisor:
        inv = pow(divisor[-1], -1, p)
        while len(poly) >= len(divisor):
            gap = len(poly)-len(divisor)
            leading = poly[-1]*inv % p
            for i, a in enumerate(divisor):
                poly[gap+i] = (poly[gap+i]-leading*a) % p
            trim(poly)
        poly, divisor = divisor, poly
    return len(poly)-1


def search(exponent):
    found = {}
    for k in range(3, 2**exponent, 6):
        p = k*2**exponent+1
        if any(p % q == 0 for q in SMALL):
            continue
        # This first test only discards composites. Acceptance requires a Proth witness.
        if pow(2, p-1, p) != 1:
            continue
        witness = next((a for a in BASES if pow(a, (p-1)//2, p) == p-1), None)
        if witness is None:
            continue
        assert 0 < k < 2**exponent and k % 2 == 1 and p % 12 == 1
        f = frobenius_x(p)
        degree = gcd_degree([p-1, p-1, 0, 1], [f[0], (f[1]-1) % p, f[2]], p)
        square = pow(-23 % p, (p-1)//2, p) == 1
        assert degree in (0, 1, 3) and (degree != 1) == square
        assert (degree == 3) == (f == (0, 1, 0))
        if degree not in found:
            found[degree] = {"exponent": exponent, "k": k, "p": str(p), "bits": p.bit_length(),
                             "prothWitness": witness, "xToPModCubic": list(map(str, f)),
                             "numberOfCubicRoots": degree, "scoreCoefficient": 8*(1-degree)}
        if len(found) == 3:
            return [found[d] for d in (0, 1, 3)]
    raise RuntimeError("The specified search found an incomplete set of witnesses")


if __name__ == "__main__":
    rows = [row for e in EXPONENTS for row in search(e)]
    dest = Path(__file__).with_name("farther-cylinder-primes.json")
    dest.write_text(json.dumps(rows, indent=2)+"\n", encoding="utf-8", newline="\n")
    for row in rows:
        print(row["exponent"], row["k"], row["bits"], row["scoreCoefficient"], row["prothWitness"])
