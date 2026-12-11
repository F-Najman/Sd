"""Checks for Section 4.4 of the paper, with the gonality bound gon_Q X_H >= (p^2-1)/(120 #H)
(Theorem 1.2 of F. Najman, Lower bounds for the gonality and the minimum density degree of modular curves,
hexagon:2611.01082v1) and n <= 6 in Derickx-Stoll, Proposition 4.1 (l = 2 is allowed on X_1(p) by Theorem 1.6 of
F. Najman, P. Nie, J. Wei, W. Zhu and K. Zou, Rational torsion of modular Jacobians, arXiv:2612.16634v1),
i.e. with kappa = 720 in Proposition 4.8 (Derickx-Stoll, Corollary 7.5).

For every 9 <= d <= 22 and every prime p < 10^5 which is not in S(d) by Theorem 1.1, it checks that p is
  - excluded by Proposition 4.8 (p^2 > 720 d + 1), apart from the cases listed in the proof of Proposition 4.12,
  - or excluded by a row of Table 3 (Proposition 4.9), checking all the conditions used in the proof,
  - or excluded by Proposition 4.13 (rank zero) or Proposition 4.15 ((12,97), (10,101), (16,193)),
  - or listed for d in Table 4 (the local method),
and it checks the intersection matrices of Corollary 4.7 for d = 11, 12, the finite field computations of Lemma 4.14
and Lemma 6.6, the orders in Lemma 6.7 and Proposition 6.8, and the inequalities with the gonality bound used in
Section 4.4 and in Section 6.

Standard library only:  python3 gonality/verify_medium.py   (from the root of the repository)
"""
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
KAPPA = 720


def primes_below(n):
    s = bytearray([1]) * n
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n) if s[i]]


PRIMES = primes_below(10**5)
divisors = lambda n: [k for k in range(1, n + 1) if n % k == 0]


def gon(p, H=1):
    """The lower bound of Proposition 2.6 a) for gon_Q X_H, as an exact rational number."""
    return Fraction(p * p - 1, 120 * H)


def order(a, p):
    """Order of the class of a in Delta(p) = (Z/pZ)^x/{+-1}."""
    x, k = a % p, 1
    while x not in (1, p - 1):
        x, k = x * a % p, k + 1
    return k


# Theorem 1.1
P = lambda x: [q for q in PRIMES if q <= x]
S = {9: P(31), 11: P(31), 10: P(37), 13: P(37), 16: P(37), 12: P(37) + [43], 15: P(37) + [43],
     14: P(43), 17: P(43), 18: P(43), 19: P(43), 20: P(47) + [61], 21: P(47), 22: P(53) + [67]}

# str(p) for the strange primes p < 10^5, from Derickx-Stoll, Table 2 (parsed as in degree22/verify_prime_coverage.py)
STR, ps = {}, None
for line in (ROOT / "audit11/derickx_stoll_table2.txt").read_text().splitlines():
    if " p&" in line:
        ps = [int(v) for v in line.split(" p&", 1)[1].split("\\\\", 1)[0].split("&") if v]
    elif "\\ord(\\chi)&" in line:
        vv = [math.lcm(*map(int, v.split(","))) for v in line.split("\\ord(\\chi)&", 1)[1].split("\\\\", 1)[0].split("&") if v]
        assert len(ps) == len(vv)
        STR.update(zip(ps, vv))
assert len(STR) == 74 and [p for p in sorted(STR) if p < 200] == [61, 97, 101, 181, 193]
assert (STR[61], STR[97], STR[101], STR[181], STR[193]) == (6, 12, 10, 6, 12)
MAZUR = {11, 13, 17, 19, 37, 43, 67, 163}   # primes p with a non-cuspidal rational point on X_0(p)

# Table 4 (the primes treated by the local method)
R = lambda lo, hi: [q for q in PRIMES if lo <= q <= hi]
TABLE4 = {9: [37, 41, 43, 53, 61, 67, 73], 10: R(41, 67) + [73], 11: R(37, 67) + [73, 79], 12: [41] + R(47, 67) + [73, 79, 83],
          13: [41, 43, 47] + R(53, 67) + [73, 79, 83], 14: [47] + R(53, 97), 15: [41, 47] + R(53, 101),
          16: [41, 43, 47] + R(53, 101), 17: [47] + R(53, 101), 18: [47] + R(53, 103), 19: [47] + R(53, 103),
          20: [53, 59] + R(67, 109), 21: R(53, 109), 22: [59, 61] + R(71, 113)}
# Table 3: (p, a, l, n, degrees)
TABLE3 = [(79, 2, 2, 5, [9, 10]), (83, 2, 2, 5, [10, 11]), (89, 2, 2, 5, [11, 12, 13]), (103, 2, 2, 5, [15, 16, 17]),
          (107, 2, 2, 5, [16, 17, 18, 19]), (109, 2, 2, 5, [17, 18, 19]), (113, 2, 2, 5, [18, 19, 20, 21])]
# Proposition 4.13 (J_1(p)(Q) finite, 3d < gon) and Proposition 4.15 (subcovers)
GON_VARIVODA = {41: 22, 47: 29}            # Varivoda, Theorem D
RANK0 = {(9, 47), (9, 59)} | {(d, 71) for d in range(9, 14)}
SUBCOVER = {(12, 97): 4, (10, 101): 5, (16, 193): 8}     # (d, p): order of H = (p-1)/(2 str(p))
SINGLE_ORBIT = set()

# The rows of Table 3 satisfy the hypotheses of Proposition 4.9 and give a contradiction
row_of = {}
for p, a, l, n, ds in TABLE3:
    m = (p - 1) // 2
    assert p > 67 and l == 2 and p not in STR                              # Lemma 2.3 b); Lemma 2.4
    lin = pow(l, -1, p)
    assert n == (2 * l + 1 if a % p in (l, p - l, lin, p - lin) else 2 * l + 2)
    k = order(a, p)
    for d in ds:
        assert n * d < gon(p), (p, d)
        for dd in divisors(d):
            if dd % k == 0:                                                # orbits of length ord(a) divide dd
                assert dd == k and p not in MAZUR                          # single orbit, rational point on X_0(p)
                SINGLE_ORBIT.add((dd, p))
        row_of[(d, p)] = (a, l, n, k)
assert SINGLE_ORBIT == {(11, 89), (18, 109)}, SINGLE_ORBIT

# Proposition 4.13: 3d < gon_Q X_1(p) at the rank zero primes
for d, p in RANK0:
    assert p in (41, 47, 59, 71) and 3 * d < max(gon(p), GON_VARIVODA.get(p, 0)), (d, p)

# Lemma 4.14 and Proposition 4.15. A non-cuspidal point of X_H over F_q, q = ell^j, gives an endomorphism of degree q
# (Frobenius composed with an automorphism) of an elliptic curve over F_q acting on P by an element b of the preimage
# of H in (Z/pZ)^x, so b^2 - t b + q = 0 mod p for an integer t with t^2 <= 4q.
def traces(p, h, q):
    Hpre = [b for b in range(1, p) if pow(b, 2 * h, p) == 1]
    assert len(Hpre) == 2 * h
    return {t for t in range(-math.isqrt(4 * q), math.isqrt(4 * q) + 1) if any((b * b - t * b + q) % p == 0 for b in Hpre)}
def cusp_degree(p, h, ell):     # degree of the images of the non-rational cusps on X_H modulo ell
    return next(k for k in range(1, p) if pow(ell, 2 * h * k, p) == 1)
for (d, p), h in SUBCOVER.items():
    r, m = d // h, (p - 1) // 2
    assert m % h == 0 and m // h == STR[p] and d % h == 0                  # h = (p-1)/(2 str(p))
    assert p * p > KAPPA * d + 1 and p not in (2 * d + 1, 3 * d + 1)       # Proposition 4.8 c)
    assert all(not traces(p, h, 2 ** j) for j in range(1, r + 1))
    assert cusp_degree(p, h, 2) > r
    e = {97: 6, 101: 5, 193: 6}[p]      # u = sigma^e: chi(u) = zeta^e = -1 for the strange characters (order STR[p])
    assert e % STR[p] == STR[p] // 2
    assert 4 * d < gon(p) and m > 2 * d and d < (p - 1) // 3

# Every prime p < 10^5 and every 9 <= d <= 22
counts, exceptions = {"S(d)": 0, "Prop 4.8": 0, "Table 3": 0, "Prop 4.13": 0, "Prop 4.15": 0, "Table 4": 0}, []
for d in range(9, 23):
    for p in PRIMES:
        if p in S[d]:
            counts["S(d)"] += 1
            continue
        where = [w for w, x in (("Table 3", (d, p) in row_of), ("Prop 4.13", (d, p) in RANK0),
                                ("Prop 4.15", (d, p) in SUBCOVER), ("Table 4", p in TABLE4[d])) if x]
        assert len(where) <= 1, (d, p, where)
        if p * p > KAPPA * d + 1:
            assert where in ([], ["Prop 4.15"]), (d, p, where)
            for dd in divisors(d):
                assert not (dd % 2 == 0 and p in (2 * dd + 1, 3 * dd + 1))   # case b) would put p in S(d)
                # case c), with str(p) = 1 for the primes that are not strange (then it needs p <= 2dd+1, which
                # does not happen here as p^2 > 720 d + 1); p > 37 is not in S(dd) for dd <= 8
                if dd % ((p - 1) // (2 * STR.get(p, 1))) == 0 and not (dd < 9 and p > 37):
                    exceptions.append((d, p, dd, dd * 2 * STR.get(p, 1) // (p - 1)))
            counts[where[0] if where else "Prop 4.8"] += 1
        else:
            assert len(where) == 1 and where[0] != "Prop 4.15", (d, p)
            counts[where[0]] += 1
# The cases c) of Proposition 4.8: image of degree 1 on X_H (Mazur), and the three of Proposition 4.15
assert sorted(exceptions) == [(10, 101, 10, 2), (12, 97, 12, 3), (15, 181, 15, 1), (16, 193, 16, 2),
                              (17, 409, 17, 1), (17, 1021, 17, 1)], exceptions
assert all(p not in MAZUR for d, p, dd, e in exceptions)
assert sum(len(v) for v in TABLE4.values()) == 160

# Corollary 4.7 for d = 11, 12: the first 2d rows of the matrices of Lemma 4.1 for M = 157 have rank 2d modulo 2 for
# all u (they are rows of the matrices for d = 13), and the 2-admissible primes for d <= 12 are at most (2^6+1)^2.
def rank2(rows):
    basis = {}
    for row in rows:
        v = int("".join(map(str, row)), 2)
        while v:
            top = v.bit_length() - 1
            if top in basis:
                v ^= basis[top]
            else:
                basis[top] = v
                break
    return len(basis)
M = 157
eps = lambda x: int(2 * (x % M) > M)
for u in range(1, M):
    rows = [[(eps(n * a) - eps(n * u * pow(a, -1, M))) % 2 for a in range(1, M)] for n in range(1, 27)]
    assert rank2(rows[:22]) == 22 and rank2(rows[:24]) == 24 and rank2(rows) == 26
assert (2 ** 6 + 1) ** 2 == 4225 < 2 * 22 * M == 6908 and 2 * 24 * M == 7536
assert all(2 ** f + 1 <= 4225 for f in range(1, 12))                       # toric orders 2^f +- 1, f < d <= 12

# The inequalities of Section 6 (Lemma 2.9 needs gon_Q X_1(p) > d + c)
v5 = lambda n: next(k for k in range(60) if n % 5 ** (k + 1))
assert all(v5(j) == 0 and v5(j - 1728) == 1 for j in (-7 * 11 ** 3, -7 * 137 ** 3 * 2083 ** 3))   # Prop 6.1 (37)
assert GON_VARIVODA[41] > 16 and 13 + 1 < 24 and 16 + 4 < 24                                 # Props 6.2, 6.3
assert [d for d in TABLE4 if 53 in TABLE4[d]] == list(range(9, 22))
assert order(10, 53) == 13 and 10 in [pow(4, k, 53) for k in range(26)] + [53 - pow(4, k, 53) for k in range(26)]
assert all(21 - d >= 0 and (d - 13) + (21 - d) == 8 for d in range(13, 22)) and 21 < 2 * 13 == 21 + 5   # Prop 6.4
# Lemma 6.6: Y = X_1(73)/<2> modulo 3
assert traces(73, 9, 3) == set() and traces(73, 9, 9) == {0} and cusp_degree(73, 9, 3) == 2
assert order(3, 73) == 6 and pow(9, 9, 73) in (1, 72) and gon(73, 9) > 4 and 2 * 9 < (73 - 1) // 3
# Lemma 6.7: Y = X_1(89)/<2>; U = preimage of <2> in F_89^x has order 22 and index 4, lifts of quadratic points
# of Y have degree <= 22 < (89 - 1)/3
assert order(2, 89) == 11 and len({pow(2, k, 89) * s % 89 for k in range(11) for s in (1, 88)}) == 22
assert 88 // 22 == 4 and 3 * 22 < 89 - 1 and 89 not in MAZUR
assert math.ceil(gon(61)) == 31 and all(2 * d - 15 < 31 for d in (16, 17, 18, 19, 21, 22))   # Prop 6.5
assert 22 + 2 < 31 and 30 < 31                                                               # Prop 6.5
# Proposition 6.8: <2> at the primes p >= 73 of Table 4 other than 97 and 101
ORD2 = {73: 9, 79: 39, 83: 41, 89: 11, 103: 51, 107: 53, 109: 18, 113: 14}
assert sorted({p for v in TABLE4.values() for p in v if p >= 73} - {97, 101}) == sorted(ORD2)
assert {97, 101} <= set(STR) and not set(ORD2) & set(STR)
hits = []
for p, o in ORD2.items():
    ds = [d for d in TABLE4 if p in TABLE4[d]]
    assert order(2, p) == o and 2 * max(ds) < gon(p) and 3 * max(ds) < p - 1
    hits += [(d, p) for d in ds if d % o == 0]
assert hits == [(9, 73), (18, 73), (22, 89)]
assert all(2 * (2 * d - 16) < gon(97) for d in range(16, 23)) and all(2 * d % 24 for d in range(16, 23))   # Prop 6.9
assert order(5, 97) == 48 and order(pow(5, 2, 97), 97) == 24 and 22 < (97 - 1) // 3          # Prop 6.9
# Proposition 5.2, Z = 0 without formal immersions: J_1(p)(Q) finite and d < gon at 41, 47, 59, 71; at 101 the
# diamond of order 5 (5 | d leaves 15, 20, then Prop 4.15 with e = 5); at 97 the diamond of order 4 (leaves 16, 20,
# both covered by the degree-20 formal immersion, degree20/check_fi.log)
for p in (41, 47, 59, 71):
    assert p not in STR and all(d < max(gon(p), GON_VARIVODA.get(p, 0)) for d in TABLE4 if p in TABLE4[d])
assert sum(p in TABLE4[d] for d in TABLE4 for p in (41, 47, 59, 71)) == 39
for p, o in ((101, 5), (97, 4)):
    ds = [d for d in TABLE4 if p in TABLE4[d]]
    assert ((p - 1) // 2) // STR[p] == o and all(2 * d < gon(p) for d in ds)
    assert [d for d in ds if d % o == 0] == ([15, 20] if p == 101 else [16, 20])
assert all(4 * d < gon(101) and 2 * d < 50 for d in (15, 20)) and STR[101] == 10
assert all(2 * (44 - e) < gon(113) for e in (8, 15, 16, 22)) and order(40, 113) == 8           # Prop 6.10
print("Primes p < 10^5, 9 <= d <= 22:", counts)
print("Cases c) of Proposition 4.8:", sorted(exceptions))
print("Single orbits (Mazur) in Table 3:", sorted(SINGLE_ORBIT))
print("SECTION_4_4_MEDIUM_CHECK_PASS")
