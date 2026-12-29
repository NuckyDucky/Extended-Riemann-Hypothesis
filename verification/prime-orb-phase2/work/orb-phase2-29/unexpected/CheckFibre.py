"""Finite checks for the eight signed triangles. Python 3.11+, standard library."""
from itertools import product

def lattice():
    # For a centered triangle with an entry t, E >= 3*t^2/2.
    # At E <= 384 all three entries therefore lie in [-16,16].
    choices = []
    for x, y in product(range(-16, 17), repeat=2):
        z = -x-y
        E = x*x + y*y + z*z
        if x <= y <= z and E <= 384 and (x,y,z) != (-16,8,8):
            choices.append((E,3*x*y*z,(x,y,z)))
    # Excluding the one special triangle exactly excludes K rows, since
    # the special triangle alone consumes the entire squared norm.
    states = {0:(0,())}
    for n in range(1,9):
        new = {}
        for E, (cost, rows) in states.items():
            for e,t,v in choices:
                if E+e > 384:
                    continue
                cand = (cost+t,rows+(v,))
                if E+e not in new or cand < new[E+e]:
                    new[E+e] = cand
        states = new
    low, e, rows = min((cost,E,rows) for E,(cost,rows) in states.items())
    assert low == states[384][0] == -2616
    print('Sorted centered triangles other than special:',len(choices))
    print('Minimum cubic sum outside K:',low,'at squared norm',e)
    print('Nonzero triangles at norm squared 384:',[v for v in states[384][1] if v[0]])
    print('Gap:',low+3072)

def turn(p):
    return p[1:]+p[:1]

def dot(p,q):
    return sum(x*y for x,y in zip(p,q))

def tr(p,q):
    return sum(x*x*y for x,y in zip(p,q))

def code(p,q):
    return tr(p,p),tr(p,turn(p)),dot(q,p),dot(q,turn(p))

def orbit(p,q):
    return min((p,q),(turn(p),turn(q)),(turn(turn(p)),turn(turn(q))))

def test():
    slots = [(x,y,-x-y) for x,y in product(range(-4,5), repeat=2) if abs(x+y)<=4]
    book = {}
    for p,q in product(slots,repeat=2):
        if p == (0,0,0):
            continue
        orbit_id = orbit(p,q)
        assert book.setdefault(code(p,q),orbit_id) == orbit_id
    assert len(book)*3 == (len(slots)-1)*len(slots)
    print('Two-triangle signals with nonzero first face:',len(book)*3,
          'simultaneous-turn orbits:',len(book))
    for p in slots + [(-5,1,4)]:
        x,y,z = p
        low = min((x-y)**2,(y-z)**2,(z-x)**2)
        high = 9*min(x*x,y*y,z*z)
        assert 14*max(low,high) >= 3*dot(p,p)
    assert 14*max(low,high) == 3*dot(p,p)
    print('Gap sharp at',p)

if __name__ == '__main__':
    lattice()
    test()
