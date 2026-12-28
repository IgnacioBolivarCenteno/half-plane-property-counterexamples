"""Bicircular matroids (Section 2 of the note). Exact arithmetic; needs sympy for the identities.

1. The formulas of Proposition 2.2 against an enumeration of all bases, for all multiplicities from 1 to 3 and random weights.
2. The product formula, its value for m equal edges, and the limit 16/15.
3. The examples with 14, 13 and 14 elements, and the simple graph with 24 edges, counted without the formulas.
4. The zero of the basis generating polynomial.
"""
import itertools
import random
from fractions import Fraction as Fr
from math import prod

import sympy as sp


def components(n, edges):
    """Lists of (number of vertices, number of edges) of the components of a graph with vertices 0..n-1."""
    parent = list(range(n))

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for u, v in edges:
        parent[find(u)] = find(v)
    size, count = {}, {}
    for v in range(n):
        size[find(v)] = size.get(find(v), 0) + 1
    for u, v in edges:
        count[find(u)] = count.get(find(u), 0) + 1
    return [(size[r], count.get(r, 0)) for r in size]


def is_basis(n, edges):
    """Every component has exactly one cycle, that is, as many edges as vertices."""
    return all(s == c for s, c in components(n, edges))


def table(n, edges, weights, e, f):
    """Weights of the bases with neither, only e, only f, both; e and f themselves have weight 1. Enumeration."""
    out = [0, 0, 0, 0]
    for B in itertools.combinations(range(len(edges)), n):
        if is_basis(n, [edges[i] for i in B]):
            out[(e in B) + 2 * (f in B)] += prod(weights[i] for i in B if i not in (e, f))
    return out


def table_by_states(n, edges, e, f):
    """The same numbers for weights 1 by another algorithm: add the edges one by one and keep, for each
    partition of the vertices with a mark on the blocks that have a cycle, the number of independent sets."""
    states = {(tuple(range(n)), (0,) * n, 0): 1}
    for i, (u, v) in enumerate(edges):
        new = dict(states)
        for (lab, cyc, k), c in states.items():
            a, b = lab[u], lab[v]
            if cyc[a] + cyc[b] + (a == b) * (1 - cyc[a]) > 1:
                continue
            if a == b:
                l2, c2 = lab, tuple(1 if r == a else x for r, x in enumerate(cyc))
            else:
                a, b = min(a, b), max(a, b)
                l2 = tuple(a if x == b else x for x in lab)
                c2 = tuple(0 if r == b else (max(cyc[a], cyc[b]) if r == a else x) for r, x in enumerate(cyc))
            key = (l2, c2, k + (i == e) + 2 * (i == f))
            new[key] = new.get(key, 0) + c
        states = new
    out = [0, 0, 0, 0]
    for (lab, cyc, k), c in states.items():
        if all(cyc[r] for r in set(lab)):
            out[k] += c
    return out


def ring(mult):
    """The graph of the note: path 0-1-2-3-4 with multiplicities, then the loop e at 2, then f = 04."""
    edges = [(i, i + 1) for i in range(4) for _ in range(mult[i])]
    return edges + [(2, 2), (0, 4)], len(edges), len(edges) + 1


def formulas(s, t):
    """Proposition 2.2: s_i = sum of the weights of class i, t_i = sum of the products of two of them."""
    (a, b, c, d), (A, B, C, D) = s, t
    Z = A*b*c*d + a*B*c*d + a*b*C*d + a*b*c*D + A*(C*d + c*D) + (A*b + a*B)*D
    Ze = (a*b + A) * (c*d + D)
    Zf = a*b*c*d + A*C + B*D
    for cut in range(4):
        for doubled in range(4):
            if doubled != cut:
                Zf += t[doubled] * prod(s[k] for k in range(4) if k not in (cut, doubled))
    Zef = b*c*d + a*c*d + a*b*d + a*b*c + A*d + a*D + D*b + A*c
    return [Z, Ze, Zf, Zef]


def diff(T):
    return T[1] * T[2] - T[0] * T[3]


# 1. formulas against enumeration
random.seed(1)
cases = 0
wrong_formula_seen = False
for mult in itertools.product((1, 2, 3), repeat=4):
    edges, e, f = ring(mult)
    w = [random.randint(1, 9) for _ in range(e)] + [1, 1]
    s, t, i = [], [], 0
    for m in mult:
        block = w[i:i + m]
        s.append(sum(block))
        t.append(sum(x * y for x, y in itertools.combinations(block, 2)))
        i += m
    T = table(5, edges, w, e, f)
    assert T == formulas(s, t), mult
    wrong_formula_seen |= T[2] != formulas(s, t)[2] - t[0] * t[2]     # control: a missing term is noticed
    cases += 1
assert wrong_formula_seen
print("  formulas of Proposition 2.2 = enumeration of the bases for", cases, "graphs with random weights")

# 2. identities
S, U, m = sp.symbols("s t m", positive=True)
Z, Ze, Zf, Zef = formulas([S] * 4, [U] * 4)
assert sp.expand(Z - 4*S*U*(S**2 + U)) == 0 and sp.expand(Ze - (S**2 + U)**2) == 0
assert sp.expand(Zf - (S**4 + 12*S**2*U + 2*U**2)) == 0 and sp.expand(Zef - 4*S*(S**2 + U)) == 0
assert sp.expand(Ze*Zf - Z*Zef - (S**2 + U)**2 * (S**4 - 4*S**2*U + 2*U**2)) == 0
val = {S: m, U: m*(m - 1)/2}
Zm = [sp.expand(x.subs(val)) for x in (Z, Ze, Zf, Zef)]
claimed = [m**3*(m - 1)*(3*m - 1), m**2*(3*m - 1)**2/4, m**2*(15*m**2 - 14*m + 1)/2, 2*m**2*(3*m - 1)]
assert all(sp.expand(x - y) == 0 for x, y in zip(Zm, claimed))
assert sp.expand(Zm[1]*Zm[2] - Zm[0]*Zm[3] - m**4*(3*m - 1)**2*(1 + 2*m - m**2)/8) == 0
ratio = sp.cancel(Zm[0]*Zm[3]/(Zm[1]*Zm[2]))
assert sp.simplify(ratio - 16*m*(m - 1)/(15*m**2 - 14*m + 1)) == 0
assert sp.limit(ratio, m, sp.oo) == sp.Rational(16, 15) and ratio.subs(m, 3) == sp.Rational(48, 47)
print("  product formula, values for m equal edges, ratio 48/47 for m = 3 and limit 16/15")

# 3. the examples; two algorithms
edges, e, f = ring((3, 3, 3, 3))
T14 = table(5, edges, [1] * 14, e, f)
assert T14 == table_by_states(5, edges, e, f) == [432, 144, 423, 144] and diff(T14) == -1296
total = sum(T14)
assert total == 1143 and T14[1] + T14[3] == 288 and T14[2] + T14[3] == 567 and 144*1143 > 288*567
assert 144*1143 == 164592 and 288*567 == 163296
for mm in (2, 4, 5):
    edges, e, f = ring((mm,) * 4)
    assert table_by_states(5, edges, e, f) == [int(x.subs(m, mm)) for x in claimed]
edges, e, f = ring((2, 3, 3, 3))
T13 = table(5, edges, [1] * 13, e, f)
assert T13 == table_by_states(5, edges, e, f) == [234, 84, 282, 102] and diff(T13) == -180
loopless = edges[:e] + [(2, 5), (0, 4), (2, 5)]                        # two parallel edges in place of the loop
TL = table(6, loopless, [1] * 14, e, f)
assert TL == table_by_states(6, loopless, e, f) == [318 - 84, 318, 282, 384] and diff(TL) == -180
print("  14 elements:", T14, " 13 elements:", T13, " 14 elements without loop:", TL)

# the simple graph: one edge of each class kept, two subdivided, a triangle 2-13-14 in place of the loop
simple, new = [], 5
for i in range(4):
    simple.append((i, i + 1))
    for _ in range(2):
        simple += [(i, new), (new, i + 1)]
        new += 1
simple += [(2, new), (new, new + 1), (new + 1, 2), (0, 4)]
n = new + 2
assert n == 15 and len(simple) == 24 and len({frozenset(x) for x in simple}) == 24 and all(u != v for u, v in simple)
TS = table_by_states(n, simple, 20, 23)
q = [x.subs({S: 2, U: sp.Rational(5, 4)}) for x in (Z, Ze, Zf, Zef)]
assert [int(256*x) for x in (q[0], 2*q[0] + q[1], q[2], 2*q[2] + q[3])] == TS
assert q == [sp.Rational(105, 2), sp.Rational(441, 16), sp.Rational(633, 8), 42]
assert TS == [13440, 33936, 20256, 51264] and diff(TS) == -1580544
print("  simple graph, 15 vertices, 24 edges:", TS, "difference", diff(TS))


# 4. zeros with all imaginary parts positive, by summing over all 1143 bases
def cmul(p, q):
    return (p[0]*q[0] - p[1]*q[1], p[0]*q[1] + p[1]*q[0])


def poly(n, edges, z):
    total = (Fr(0), Fr(0))
    for B in itertools.combinations(range(len(edges)), n):
        if is_basis(n, [edges[i] for i in B]):
            p = (Fr(1), Fr(0))
            for i in B:
                p = cmul(p, z[i])
            total = (total[0] + p[0], total[1] + p[1])
    return total


edges, e, f = ring((3, 3, 3, 3))
turn = (Fr(1), Fr(1, 48))
z = [cmul(turn, x) for x in [(Fr(1), Fr(0))] * 12 + [(Fr(-47, 16), Fr(1, 16)), (Fr(-1), Fr(1))]]
assert poly(5, edges, z) == (0, 0) and all(x[1] > 0 for x in z)
assert [z[k][1] for k in (0, f, e)] == [Fr(1, 48), Fr(47, 48), Fr(1, 768)]
zL = [(Fr(1), Fr(1, 20))] * 12 + [(Fr(-3), Fr(61, 128)), (Fr(-1), Fr(1, 20))]      # the zero used in the Lean proof
assert poly(5, edges, zL) == (0, 0) and all(x[1] > 0 for x in zL)
z[0] = (Fr(1), Fr(1, 47))                                                          # control
assert poly(5, edges, z) != (0, 0)
print("  zeros of the basis generating polynomial with 14 positive imaginary parts")
