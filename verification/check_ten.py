#!/usr/bin/env python3
"""Exact arithmetic checks for the ten-term identity and its Pell extension."""
from fractions import Fraction
from math import comb, gcd, prod
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run Python without -O or -OO so all assertions are enabled.")

certificate = Path(__file__).resolve().parents[1] / "certificates" / "Ten-term-identity.json"
data = json.loads(certificate.read_text(encoding="utf-8"))
rows = data["terms"]
assert data["columns"] == [
    "coefficient", "power_of_t", "power_of_t_minus_one", "power_of_t_plus_one"
]
assert rows == [
    [1, 0, 5, 27], [-1, 0, 27, 5], [-2**16, 27, 0, 0], [2**16, 5, 0, 0],
    [11*2**16, 15, 1, 1], [55*2**16, 13, 3, 3], [13*2**16, 11, 5, 5],
    [-13*2**10, 5, 11, 11], [-55*2**6, 3, 13, 13], [-11*2**2, 1, 15, 15],
]


def coefficients(row):
    """Expand c t^a (t-1)^b (t+1)^d in ascending powers of t."""
    c, a, b, d = row
    polynomial = [0]*a + [c]
    for sign in [-1]*b + [1]*d:
        polynomial = [x + sign*y for x, y in zip([0]+polynomial, polynomial+[0])]
    assert len(polynomial) <= 33
    return polynomial + [0]*(33-len(polynomial))


def determinant(matrix):
    """Fraction-free elimination, with row swaps and checked exact divisions."""
    m = [row.copy() for row in matrix]
    sign = previous = 1
    for j in range(len(m)-1):
        pivot_row = next((i for i in range(j, len(m)) if m[i][j]), None)
        if pivot_row is None:
            return 0
        if pivot_row != j:
            m[pivot_row], m[j] = m[j], m[pivot_row]
            sign = -sign
        pivot = m[j][j]
        for i in range(j+1, len(m)):
            for h in range(j+1, len(m)):
                numerator = pivot*m[i][h] - m[i][j]*m[j][h]
                m[i][h], remainder = divmod(numerator, previous)
                assert remainder == 0
        previous = pivot
    return sign*m[-1][-1]


def values(t):
    return [c*t**a*(t-1)**b*(t+1)**d for c, a, b, d in rows]


def subset_sums(entries, modulus=None):
    sums = [0]
    for term in entries:
        added = [s + term for s in sums]
        if modulus is not None:
            added = [s % modulus for s in added]
        sums.extend(added)
    return sums


def v2(n):
    n = abs(n)
    assert n != 0
    return (n & -n).bit_length() - 1


def power_coefficients(d):
    """Coefficients of the odd-power expansion in equation (5)."""
    return [comb(d-i, i) + (comb(d-i-1, i-1) if i else 0) for i in range(d//2+1)]


matrix = [coefficients(row) for row in rows]
assert [sum(column) for column in zip(*matrix)] == [0]*33
minor = data["minor"]
assert minor["term_numbers"] == list(range(1, 10))
assert minor["degrees"] == [0, 1, 3, 5, 7, 11, 13, 15, 27]
minor_value = determinant([[row[j] for j in minor["degrees"]] for row in matrix[:9]])
assert minor_value == int(minor["determinant"]) == 2**98 * 5**2 * 11**5 * 13**2
assert prod(row[0] for row in rows) == -(2**98 * 5**2 * 11**4 * 13**2)
assert [sum(column) for column in list(zip(*rows))[1:]] == [80, 80, 80]
assert max(a+b+d for _, a, b, d in rows) == 32
print("All 33 coefficients vanish. The signed product has the stated factorization.")
print("The nine-row minor is", minor_value)

# After t = 2+1/s each row is c s^(32-a-b-d) (2s+1)^a (s+1)^b (3s+1)^d.
assert all(values(2))
for root in (Fraction(0), Fraction(-1, 2), Fraction(-1), Fraction(-1, 3)):
    at_root = [c*root**(32-a-b-d)*(2*root+1)**a*(root+1)**b*(3*root+1)**d
               for c, a, b, d in rows]
    assert 0 in at_root and any(at_root)
print("The four transformed support points are distinct and none is a common zero.")

lines = [(a, v2(c)) for c, a, _, _ in rows]
assert lines[:2] == [(0, 0), (0, 0)]
order = [10, 9, 8, 4, 7, 6, 5, 3]
ordered = [lines[i-1] for i in order]
# Strict at k=1 with nondecreasing slopes means strict for every integer k>=1.
assert sum(ordered[0]) > 0
assert all(a <= c and a+b < c+d for (a, b), (c, d) in zip(ordered, ordered[1:]))
print("The 2-adic valuation ordering holds for every positive exponent.")

modulus = 8191
residues = [x % modulus for x in values(2)]
assert residues == [995, 7948, 8175, 256, 1056, 3689, 6318, 3231, 4925, 4362]
assert pow(2, 13, modulus) == 1
modular_sums = subset_sums(residues, modulus)
assert len(modular_sums) == 1024 and modular_sums[0] == modular_sums[-1] == 0
assert all(modular_sums[1:-1])
print("All 1,022 nonempty proper subset sums are nonzero modulo 8191.")

for k in (1, 2, 3, 4, 5, 10, 31, 64, 127, 256, 1024):
    t = 2**k
    entries = values(t)
    height = max(map(abs, entries))
    assert sum(entries) == 0 and gcd(*entries) == 1 and all(entries)
    assert all(subset_sums(entries)[1:-1])
    assert 32*height >= t**32
    if k >= 256:
        assert height**2 > (1430 * (t*t - 1))**31
print("The integer examples pass through k=1024.")

# A polynomial of degree at most m in each variable is determined by an
# (m+1)-point grid in each variable. These two grid checks are exact identities.
for x0 in range(3):
    for y0 in range(3):
        a0 = Fraction(x0+3, 8)
        D0 = (4*a0+1+y0)/2
        residual = D0*(D0-1) - 4*a0*(D0+a0-2)
        assert 8*residual == -(x0*x0-2*y0*y0-7)
        assert (17*x0+24*y0)**2 - 2*(12*x0+17*y0)**2 == x0*x0 - 2*y0*y0
for D0 in range(5):
    for a0 in range(5):
        h = D0+a0-2
        for u in range(5):
            numerator = (D0**2-4*u**2)*((D0-1)**2-4*u**2)
            denominator = 16*(a0**2-u**2)*(h**2-u**2)
            quadratic = 4*u**2*(4*a0**2+4*h**2-D0**2-(D0-1)**2)
            constant = (D0*(D0-1))**2 - (4*a0*h)**2
            assert numerator-denominator == quadratic+constant
print("The Pell parameter identity and consecutive-ratio expansion pass exact interpolation.")

assert power_coefficients(11) == [1, 11, 44, 77, 55, 11]
x, y = 13, 9
first_counts = []
for step in range(12):
    assert x*x - 2*y*y == 7 and x % 8 == 5 and y % 4 == 1
    a = (x+3)//8
    D = (4*a+1+y)//2
    d, c = D+2*a-2, D-2*a
    M = d+c
    assert a >= 2 and D % 2 == d % 2 == c % 2 == 1 and d > c > 0
    assert D*(D-1) == 4*a*(D+a-2) and M == 2*D-2
    if step < 4:
        first_counts.append(D+1)
    if step < 2:
        L = power_coefficients(d)
        def C(i):
            return L[i] if 0 <= i < len(L) else 0
        middle = {r: 4**r*C((d-r)//2) - 2**M*C((r-c)//2) for r in range(1, M, 2)}
        assert [r for r, b in middle.items() if b == 0] == [D-2, D]
        assert sum(b != 0 for b in middle.values())+4 == D+1
        if step == 0:
            assert {r:-b for r, b in middle.items() if b} == {r:f for f, r, _, _ in rows[4:]}
        print(f"n={D+1}: precisely the coefficients at r={D-2} and r={D} vanish.")
    x, y = 17*x+24*y, 12*x+17*y
assert first_counts == [10, 266, 8962, 304370]
print("All arithmetic checks passed.")
