"""Section 4 of the note: principal extensions, and the lattice path matroid 666333 of Alexandersson and Jal.

A principal extension on F is nice if one weight vector lambda >= 0 on F satisfies, for every basis B of the truncation,
    sum of lambda_x over the x in F for which B + x is a basis = 1.
"""
import itertools

import sympy as sp


def system(bases, n):
    """The equations for F = the whole ground set (free extension)."""
    k = len(next(iter(bases)))
    trunc = sorted({tuple(sorted(set(B) - {x})) for B in bases for x in B})
    assert all(len(B) == k - 1 for B in trunc)
    rows = [[1 if x not in B and tuple(sorted(B + (x,))) in bases else 0 for x in range(1, n + 1)] for B in trunc]
    return trunc, sp.Matrix(rows)


# Example 17 of the source: the lattice path matroid M[125, 356], bases b1 < b2 < b3 with b1 <= 3, b2 <= 5 and b3 >= 5
listed = {tuple(map(int, b)) for b in "125 126 135 136 145 146 156 235 236 245 246 256 345 346 356".split()}
M = {B for B in itertools.combinations(range(1, 7), 3) if B[0] <= 3 and 2 <= B[1] <= 5 and B[2] >= 5}
assert M == listed
trunc, R = system(M, 6)
nine = [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]          # those printed in the source
assert set(nine) <= set(trunc)
sums = R * sp.Matrix([sp.Rational(1, 6)] * 6)
assert sums[trunc.index((1, 2))] == sp.Rational(1, 3) and sums[trunc.index((1, 5))] == sp.Rational(2, 3)
lam = sp.symbols("l1:7")
print("  Example 17: with 1/6 the sums are 1/3 for {1,2} and 2/3 for {1,5}")
full = sp.linsolve((R, sp.ones(len(trunc), 1)), *lam)
print("    solutions for the", len(trunc), "bases of the truncation:", full)
third, half = sp.Rational(1, 3), sp.Rational(1, 2)
assert full == sp.FiniteSet((third, third, third, sp.Rational(-1, 6), half, half))
part = R.extract([trunc.index(B) for B in nine], range(6))
print("    solutions for the nine bases printed there:", sp.linsolve((part, sp.ones(9, 1)), *lam))


def line(m, f):
    return {B for B in itertools.combinations(range(1, m + f + 1), 3) if B[2] > m}


# the free extension L(m;f) -> L(m;f+1) is not nice for m, f >= 3
for m in range(3, 9):
    for f in range(3, 9):
        trunc, R = system(line(m, f), m + f)
        assert sorted(line(m, f + 1)) == sorted(line(m, f) | {B + (m + f + 1,) for B in trunc})
        solvable = R.rank() == R.row_join(sp.ones(R.rows, 1)).rank()
        assert not solvable
R = system(line(2, 5), 7)[1]                                        # control: uniform matroids are nice
assert R.rank() == R.row_join(sp.ones(R.rows, 1)).rank()
print("  L(m;f) -> L(m;f+1): no solution for 3 <= m, f <= 8, in particular for L(8;8) -> L(8;9)")

# 666333: ground set 1..12, six-element sets with at least three elements among 1..6
t = sp.symbols("t")
place = [sum(1 for B in itertools.combinations(range(1, 13), 6) if B[2] <= 6 and sum(x <= 6 for x in B) == k)
         for k in range(7)]
poly = sum(c * t**k for k, c in enumerate(place))
assert poly == t**6 + 36*t**5 + 225*t**4 + 400*t**3
assert sp.discriminant(sp.cancel(poly / t**3), t) == -602100
print("  666333: t^3 (t^3 + 36 t^2 + 225 t + 400), discriminant of the cubic -602100")
