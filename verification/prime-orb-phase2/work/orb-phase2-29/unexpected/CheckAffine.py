"""Finite checks of thresholds and affine incidence. All arithmetic is integral."""
from itertools import product


def check(q):
    masks = [[(a*i+b) % q for i in range(q)] for a,b in product(range(q),repeat=2)]
    for i in range(q):
        for k in range(i):
            assert len({(m[i],m[k]) for m in masks}) == q*q
    n = q*q
    arrays = [
        [0]*n, [1]*n, [q]*n, [n]*n,
        list(range(n)), list(reversed(range(n))),
        [max(0, q-abs(i-n//2)) for i in range(n)],
        [min(i % q, q-(i % q)) for i in range(n)],
    ]
    checks = 0
    for b in arrays:
        assert max(b) <= n and max(abs(x-y) for x,y in zip(b,b[1:])) <= 1
        assert max(b)**2 <= 2*sum(b)
        totals = [sum(b[i*q+j] for i,j in enumerate(row)) for row in masks]
        assert sum(totals) == q*sum(b)
        # q^2 * (Z - mean) = q * total - sum(b)
        assert sum((q*t-sum(b))**2 for t in totals) <= q**3*max(b)*sum(b)
        for B in (1,2,q,2*q,n):
            count = 0
            for row,tot in zip(masks,totals):
                w = [b[i*q+j] for i,j in enumerate(row)]
                kept = sum(all(x < B*(1+k) for x,k in zip(w,thresholds))
                           for thresholds in masks)
                count += kept
                checks += 1
                fail = [min(q,x//B) for x in w]
                assert kept >= n-q*sum(fail)
                assert kept*(q+sum(fail)) <= n*q
                assert kept**2*(q+tot) <= 2*B*q*n*n
            # No mesh approximation in this finite check, so the right constant is 72.
            assert count*B*n >= n*n*(n*B-sum(b))
            assert count**2*(n+sum(b)) <= 72*B*n**5
    print("q",q,"passed",checks,"conditional threshold counts, each over",n,"offset pairs")


if __name__ == "__main__":
    for q in (2,3,5,7,11):
        check(q)
