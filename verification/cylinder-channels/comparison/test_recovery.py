"""Regression checks for the worked examples. No Lean executable required."""
import re
import unittest
from fractions import Fraction as F
from math import factorial
from pathlib import Path

import dottie_product
import half_example as half
import integer_example
import moment_example
import root_only
import shuffled_example as shuffled
import trace_example as trace

SOURCE = Path(__file__).resolve().parent / "source"


def literals(name, digits):
    text = (SOURCE / (name + ".lean")).read_text(encoding="utf8")
    return {int(x) for x in re.findall(r"(?<!\d)\d{%d}(?!\d)" % digits, text)}


class Recovery(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lo, cls.hi = trace.enclose(180, 120)
        cls.lower = F(cls.lo, 10**120)
        cls.upper = F(cls.hi, 10**120)

    def contains(self, box, units):
        self.assertLessEqual(F(box[0], units), self.lower)
        self.assertLessEqual(self.upper, F(box[1], units))

    def test_moments(self):
        # Square cos(sqrt(v)) directly, then divide the power series -D' by D.
        n = 12
        cos = [F((-1)**i, factorial(2*i)) for i in range(n+1)]
        d = [sum(cos[i]*cos[j-i] for i in range(j+1)) for j in range(n+1)]
        d[1] -= 1
        residual = [-j*d[j] for j in range(1, n+1)]
        for i in range(n):
            for j in range(i+1, n):
                residual[j] -= residual[i]*d[j-i]
        self.assertEqual(trace.moments(n), [0] + residual)
        self.assertEqual(residual[:4], [2, F(10, 3), F(92, 15), F(3538, 315)])
        self.contains(moment_example.enclose(n, 32)[-1], moment_example.R)

    def test_integer_endpoints(self):
        for name in ("OddTraceExact", "OddDottieCheck", "OddFirstDigits"):
            self.assertEqual(literals(name, 120), {self.lo, self.hi})
        self.assertEqual(self.hi - self.lo, 35697404)
        self.assertEqual(literals("OddFirstDigits", 110), {self.lo//10**10, self.hi//10**10})
        self.assertEqual(self.lo//10**10, self.hi//10**10)
        self.assertNotEqual(self.lo//10**9, self.hi//10**9)
        p, e = trace.moment(180), trace.error(180)
        self.assertLess(self.lower**360 * (p+e), 1)
        self.assertGreater(self.upper**360 * (p-e), 1)
        self.contains(half.dottie(), half.Q)

    def test_bands(self):
        for n in (4, 32, 128):
            r = integer_example.enclose(n)
            self.assertLess(r["q_N"][1], F(half.Q, half.PH))
            self.assertLessEqual(F(half.Q, half.PL), r["1/pi from q_N"][1])
            self.contains(dottie_product.enclose(n)[-1], half.Q)
            boxes = [half.root_box(k) for k in range(1, 2*n+1)]
            plain = root_only.enclose(n, boxes[:n], boxes[n:])
            scaled = [tuple(1000*x for x in box) for box in boxes]
            other = root_only.enclose(n, scaled[:n], scaled[n:], unknown_scale=True)
            for row in (plain, other):
                self.contains(row[-1], half.Q)
            # Outward rounding need not give identical endpoints in different units.
            self.assertLessEqual(max(plain[3][0], other[3][0]), min(plain[3][1], other[3][1]))
            self.assertGreater(other[4], plain[4])
        with self.assertRaises(ArithmeticError):
            root_only.enclose(n, boxes[:n-1], boxes[n:])

    def test_shuffled(self):
        reference = float(self.lower)
        entries = shuffled.generate(512, 1, 73)
        base = shuffled.recover_both(entries)
        self.assertLess(abs(base[2]-reference), 5e-6)
        for c in (1, -1, 1j, 2+3j, -0.25+0.5j, 1e-40, 1e40):
            data = [c*w for w in reversed(entries)]
            _, imag, root, scale = shuffled.recover_both(data)
            self.assertLess(abs(imag), 1e-12)
            self.assertLess(abs(root-base[2]), 1e-14)
            self.assertLess(abs(scale/c - 1), 0.003)
        # A missing complete pair can pass the imaginary-residual diagnostic.
        omitted = shuffled.generate(512, 2+3j, 73, omit=1)
        _, imag, root, _ = shuffled.recover_both(omitted)
        self.assertLess(abs(imag), 1e-12)
        self.assertGreater(abs(root-reference), 0.001)
        for bad in ([], [0], [complex("inf")], [1, -1]):
            with self.assertRaises(ValueError):
                shuffled.recover_both(bad)


if __name__ == "__main__":
    unittest.main(verbosity=2)
