"""Independently verify the opening table by integer enumeration."""
from math import isqrt
from fractions import Fraction

def reps(p):
    ans = set()
    limit = isqrt(4*p*p//23)
    for y in range(-limit,limit+1):
        r = 4*p*p-23*y*y
        t = isqrt(r)
        if t*t == r:
            for sign in [-1,1]:
                if (sign*t-y)%2 == 0:
                    ans.add(((sign*t-y)//2,y))
    return ans

def main():
    for p,expected in [(5,(1,0,3,0,2)),(13,(0,1,0,3,2)),(59,(3,-2,3,0,6))]:
        f = sum((x**3-x-1)%p == 0 for x in range(p))
        m = 1-f
        cycles = {0:[3],1:[1,2],3:[1,1,1]}[f]
        f2 = sum(j for j in cycles if 2%j == 0)
        a = int((3-len(cycles))%2 == 0)
        e = int(len(cycles) == 3)
        solutions = reps(p)
        if (f,m,f2,3*max(0,m),len(solutions)) != expected or m != a-3*e or max(0,m) != a-e:
            raise ArithmeticError(p)
        if any(x*x+x*y+6*y*y != p*p for x,y in solutions):
            raise ArithmeticError(solutions)
        if p == 59 and solutions != {(s*x,s*y) for s in (-1,1) for x,y in [(59,0),(1,24),(-25,24)]}:
            raise ArithmeticError(solutions)
        if p == 13 and Fraction(3*max(0,m)*(p-1),p*p) != Fraction(36,169):
            raise ArithmeticError('turn weight')
        print('p =',p,'fixed points, mark, fixed points after squaring, turn, representations =',expected)
    print('All three rows, six signed representations at 59 and the turn weight at 13 agree.')
if __name__ == '__main__':
    main()
