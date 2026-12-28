"""Positroids of rank three (Section 3 of the note). Exact arithmetic; sympy only for the discriminant.

For each of the two matroids: all 3 x 3 minors of the matrix, the bases, a transversal presentation, the basis generating
polynomial and an exact zero with all imaginary parts positive. Then the family with m points on a line and f free points.
"""
import itertools
from fractions import Fraction as Fr
from math import comb

import sympy as sp


def cmul(p, q):
    return (p[0]*q[0] - p[1]*q[1], p[0]*q[1] + p[1]*q[0])


def minors(g, n):
    """Minors of the matrix with the columns (1, t, g(t)), t = 1..n."""
    out = {}
    for r, s, t in itertools.combinations(range(1, n + 1), 3):
        out[r, s, t] = (s - r)*(g(t) - g(s)) - (t - s)*(g(s) - g(r))
        rows = [[1, 1, 1], [r, s, t], [g(r), g(s), g(t)]]
        det = sum(sg * rows[0][p[0]] * rows[1][p[1]] * rows[2][p[2]] for p, sg in
                  (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((1, 0, 2), -1), ((2, 1, 0), -1)))
        assert det == out[r, s, t]
    return out


def transversals(sets, n):
    return {B for B in itertools.combinations(range(1, n + 1), 3)
            if any(all(x in A for x, A in zip(p, sets)) for p in itertools.permutations(B))}


def value(bases, z):
    total = (Fr(0), Fr(0))
    for B in bases:
        p = cmul(cmul(z[B[0]], z[B[1]]), z[B[2]])
        total = (total[0] + p[0], total[1] + p[1])
    return total


def derivs(bases, x, i, j):
    """Coefficients A, B, C, D of the polynomial written as A + B x_i + C x_j + D x_i x_j."""
    out = [Fr(0)] * 4
    for b in bases:
        p = Fr(1)
        for k in b:
            if k not in (i, j):
                p *= x[k]
        out[(i in b) + 2 * (j in b)] += p
    return out


# the matroid L(8;9)
gA = lambda t: max(0, t - 8) ** 2
MA = minors(gA, 17)
assert min(MA.values()) == 0
A = {B for B, d in MA.items() if d > 0}
assert A == {B for B in MA if B[2] >= 9} and len(A) == 624
assert A == transversals([range(1, 16), range(2, 17), range(9, 18)], 17)
assert A == {B for B in MA if B[0] <= 15 and 2 <= B[1] <= 16 and 9 <= B[2]}
by_line = [sum(1 for B in A if sum(x <= 8 for x in B) == k) for k in range(4)]
assert by_line == [84, 288, 252, 0] == [12*7, 12*24, 12*21, 0] and 24**2 - 4*21*7 == -12
r3 = sp.sqrt(3)*sp.I
s0 = (-12 + r3)/21
assert sp.expand(21*s0**2 + 24*s0 + 7) == 0
eps = sp.symbols("delta", positive=True)
im = sp.im(sp.expand(s0*(1 + sp.I*eps)))
assert sp.solve(im, eps) == [sp.sqrt(3)/12]
print("  L(8;9): 680 minors >= 0, 624 bases, lattice path and transversal, polynomial 252 s^2 + 288 s + 84")
half = {t: (Fr(-4, 7), Fr(1, 28)) if t <= 8 else (Fr(1), Fr(1, 16)) for t in range(1, 18)}
half[1] = (Fr(-13, 21), Fr(29, 224))
assert value(A, half) == (0, 0) and all(x[1] > 0 for x in half.values())
half[1] = (Fr(-13, 21), Fr(30, 224))                                                # control
assert value(A, half) != (0, 0)
x = {t: Fr(-4, 7) if t <= 8 else Fr(1) for t in range(1, 18)}
D = derivs(A, x, 1, 2)
assert D == [Fr(228, 49), Fr(36, 7), Fr(36, 7), 9] and D[1]*D[2] - D[0]*D[3] == Fr(-108, 7)
print("  L(8;9): exact zero with 17 positive imaginary parts; the strong Rayleigh difference -108/7")

# the matroid with 13 elements: lines {1..5}, {5..9}, {10..13}; the element 5 is the common point c
gB = lambda t: max(0, t - 5) + max(0, 2*t - 19)
MB = minors(gB, 13)
assert min(MB.values()) == 0
lines = [set(range(1, 6)), set(range(5, 10)), set(range(10, 14))]
Bs = {b for b, d in MB.items() if d > 0}
assert Bs == {b for b in MB if not any(set(b) <= L for L in lines)} and len(Bs) == 262
everything = set(range(1, 14))
assert Bs == transversals([everything - L for L in lines], 13)
a, c, w = sp.symbols("a c w")
P = sum(sp.prod([c if k == 5 else (a if k < 10 else w) for k in b]) for b in Bs)
assert sp.expand(P - 2*c*(8*a**2 + 16*a*w + 3*w**2) - 16*a*(3*a**2 + 7*a*w + 3*w**2)) == 0
a0, c0 = sp.Rational(-17, 10) + sp.I/10, sp.Rational(226, 65) + sp.I*sp.Rational(14, 65)
assert sp.expand(P.subs({a: a0, c: c0, w: 1})) == 0
assert sp.expand(8*a0**2 + 16*a0 + 3 + (29 + 28*sp.I)/25) == 0 and sp.expand(3*a0**2 + 7*a0 + 3 + (13 + 16*sp.I)/50) == 0
turn = (Fr(1), Fr(1, 20))
pts = {k: cmul(turn, (Fr(226, 65), Fr(14, 65)) if k == 5 else (Fr(-17, 10), Fr(1, 10)) if k < 10 else (Fr(1), Fr(0)))
       for k in range(1, 14)}
assert value(Bs, pts) == (0, 0) and all(x[1] > 0 for x in pts.values())
print("  13 elements: 286 minors >= 0, 262 bases, transversal, exact zero with 13 positive imaginary parts")

# the family: m points on a line and f free points
m, f, s = sp.symbols("m f s")
quad = f*m*(m - 1)/2*s**2 + m*f*(f - 1)/2*s + f*(f - 1)*(f - 2)/6
assert sp.expand(sp.discriminant(quad, s) - f**2*(f - 1)*m*(12 - (m - 4)*(f - 5))/12) == 0
for mm in range(3, 9):
    for ff in range(1, 8):
        cnt = [0] * 4
        for b in itertools.combinations(range(mm + ff), 3):
            cnt[sum(k < mm for k in b)] += 1
        assert cnt[:3] == [comb(ff, 3), mm*comb(ff, 2), ff*comb(mm, 2)]
bad = [(i, j) for i in range(3, 60) for j in range(1, 60) if (i - 4)*(j - 5) > 12]
least = min(i + j for i, j in bad)
assert least == 17 and sorted(p for p in bad if sum(p) == 17) == [(7, 10), (8, 9), (9, 8)]
print("  discriminant of the family; smallest failing members have 17 elements: (7,10), (8,9), (9,8)")
