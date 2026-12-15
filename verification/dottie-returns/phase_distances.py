"""Bound Q chord lengths and moduli for the slider at the 32-orbit sample."""
import argparse
import json
from interval_replay import SITE, acb, arb, ctx, records, verify, xs, ys


def shown(ball):
    # Check the actual published decimal, independently of float formatting.
    s = format(float(ball.mid()), '.6f')
    if not abs(ball - arb(s)) < arb(1) / 10**6:
        raise ArithmeticError(f"insufficient precision for {s}")
    return s


def measure(K, q, bits):
    # By contraction the initial exponent of the periodic point is in this box.
    eps = arb(2)**(12-bits)
    z = acb(arb(0, eps), arb(0, eps))
    start = z.exp()
    result = []
    for t in range(q):
        if z.real > 700:
            # If |start| < 2 and |value| > 4, the chord is between
            # |value|/2 and 2|value|. One extra decade encloses both.
            log10 = z.real / arb(10).log()
            lo, hi = "5.82381e322", "5.82382e322"
            if not (abs(start) < 2 and arb(lo) < log10-1 and log10+1 < arb(hi) and t+1 == q):
                raise ArithmeticError("log enclosure needs refinement")
            result.append({"lo":lo, "hi":hi})
            break
        value = z.exp()
        result.append([shown(abs(value - start)), shown(abs(value))])
        if t+1 < q:
            z = -K * (K * value).exp()
    # The next phase is phase zero by the scalar period theorem.
    return result


def build():
    row, = (r for r in records() if r[:2] == (115, 379))
    i, j, a, b, period, _ = row
    bits = verify(row)
    if not bits or (a,b,period) != (128,64,128):
        raise ValueError("reference point failed the two interval tests")
    with ctx.workprec(bits):
        L = acb(float(xs[i]), float(ys[j]))
        # At -conj L the Q readings are conjugates of the original P readings.
        data = {2048+i: measure(L,a//2,bits), 2048-i: measure(-L,b//2,bits)}
        print("Index, bits", i,j,bits)
        for t in (0,1,32,63):
            print(t, *data[2048+i][t])
    return "const phaseSamples=" + json.dumps(data,separators=(',',':')) + ";\n"


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--generate', action='store_true')
    args = ap.parse_args()
    expected = build()
    dest = SITE/'distances.js'
    if args.generate:
        dest.write_bytes(expected.encode())
    elif dest.read_text('utf8') != expected:
        raise ValueError("phase readings differ from published data")
