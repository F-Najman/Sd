"""Checks for Section 4.4 of the paper, with the gonality bound gon_Q X_H >= (p^2-1)/(120 #H)
(Theorem 1.2 of F. Najman, Lower bounds for the gonality and the minimum density degree of modular curves,
hexagon:2611.01082v1), i.e. with kappa = 960 in Proposition 4.8 (Derickx-Stoll, Corollary 7.5).

For every 9 <= d <= 22 and every prime p < 10^5 which is not in S(d) by Theorem 1.1, it checks that p is
  - excluded by Proposition 4.8 (p^2 > 960 d + 1), apart from the cases listed in the proof of Proposition 4.15,
  - or excluded by a row of Table 3 (Proposition 4.9), checking all the conditions used in the proof,
  - or listed for d in Table 4 (the local method),
and it checks the inequalities with the gonality bound used in Proposition 4.18 and in Section 6.

Standard library only:  python3 gonality/verify_medium.py   (from the root of the repository)
"""
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
KAPPA = 960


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
TABLE4 = {9: R(37, 73), 10: R(41, 73) + [101], 11: R(37, 79), 12: [41] + R(47, 83) + [97],
          13: [41, 43, 47] + R(53, 83), 14: [47] + R(53, 97), 15: [41, 47] + R(53, 101),
          16: [41, 43, 47] + R(53, 101), 17: [47] + R(53, 101), 18: [47] + R(53, 103), 19: [47] + R(53, 103),
          20: [53, 59] + R(67, 109), 21: R(53, 109), 22: [59, 61] + R(71, 113)}
# Table 3: (p, a, l, n, degrees)
TABLE3 = [(79, 2, 2, 5, [9, 10]), (83, 2, 2, 5, [9, 10, 11]), (89, 2, 2, 5, [9, 10, 11, 12, 13]),
          (97, 33, 2, 6, [10, 11, 13]), (101, 6, 2, 6, [11, 12, 13, 14]), (103, 2, 2, 5, list(range(12, 18))),
          (107, 2, 2, 5, list(range(12, 20))), (109, 2, 2, 5, list(range(13, 20))), (113, 2, 2, 5, list(range(14, 22))),
          (127, 3, 2, 6, list(range(17, 23))), (131, 2, 2, 5, list(range(18, 23))), (137, 2, 2, 5, [20, 21, 22]),
          (139, 2, 2, 5, [21, 22])]
SINGLE_ORBIT = set()

# The rows of Table 3 satisfy the hypotheses of Proposition 4.9 and give a contradiction
row_of = {}
for p, a, l, n, ds in TABLE3:
    m = (p - 1) // 2
    assert 67 < p <= 157 and l == 2                                       # Lemma 2.3 b); Lemma 2.5 b)
    lin = pow(l, -1, p)
    assert n == (2 * l + 1 if a % p in (l, p - l, lin, p - lin) else 2 * l + 2)
    k = order(a, p)
    if p in STR:
        assert (m // STR[p]) % k == 0                                      # <a> is trivial on the strange characters
    for d in ds:
        assert n * d < gon(p), (p, d)
        for dd in divisors(d):
            if dd % k == 0:                                                # orbits of length ord(a) divide dd
                assert dd == k and p not in MAZUR                          # single orbit, rational point on X_0(p)
                SINGLE_ORBIT.add((dd, p))
        row_of[(d, p)] = (a, l, n, k)
assert SINGLE_ORBIT == {(11, 89), (18, 109), (14, 113)}, SINGLE_ORBIT

# Every prime p < 10^5 and every 9 <= d <= 22
counts, exceptions = {"S(d)": 0, "Prop 4.8": 0, "Table 3": 0, "Table 4": 0}, []
for d in range(9, 23):
    for p in PRIMES:
        if p in S[d]:
            counts["S(d)"] += 1
            continue
        in3, in4 = (d, p) in row_of, p in TABLE4[d]
        assert not (in3 and in4)
        if p * p > KAPPA * d + 1:
            assert not in3 and (not in4 or (d, p) == (10, 101)), (d, p)
            for dd in divisors(d):
                assert not (dd % 2 == 0 and p in (2 * dd + 1, 3 * dd + 1))   # case b) would put p in S(d)
                if p in STR and dd % ((p - 1) // (2 * STR[p])) == 0 and not (dd < 9 and p > 37):
                    exceptions.append((d, p, dd, dd * 2 * STR[p] // (p - 1)))
            counts["Table 4" if in4 else "Prop 4.8"] += 1
        else:
            assert in3 or in4, (d, p)
            counts["Table 3" if in3 else "Table 4"] += 1
# The cases c) of Proposition 4.8: image of degree 1 on X_H (Mazur), and (16,193), (10,101) (degree 2)
assert sorted(exceptions) == [(10, 101, 10, 2), (15, 181, 15, 1), (16, 193, 16, 2), (17, 409, 17, 1), (17, 1021, 17, 1)]
assert all(p not in MAZUR for d, p, dd, e in exceptions)
assert sum(len(v) for v in TABLE4.values()) == 169

# Proposition 4.18: the quotient X_1(193)/H_16 and the characters trivial on H_16
assert gon(193, 16) > 8 * 2 and (96 // 16) % STR[193] != 0 and 16 < (193 - 1) // 3

# The inequalities of Section 6 (Lemma 2.9 with 2y = 0 needs gon > 2(d+c), with y = 0 gon > d+c)
assert math.ceil(gon(53)) == 24 and all(2 * d - 13 < 24 for d in range(14, 19))               # Prop 6.6
assert math.ceil(gon(61)) == 31 and all(2 * d - 15 < 31 for d in (16, 17, 18, 19, 21, 22))   # Prop 6.8
assert 22 + 2 < 31 and 30 < 31                                                               # Prop 6.8
assert all(2 * d - e < gon(73) for d in range(9, 23) for e in (6, 9, 12, 15, 18, 21) if e <= d)   # Prop 6.10
assert all(2 * d - 11 < gon(89) for d in range(14, 23))                                     # Prop 6.11 (y = 0)
assert all(2 * (2 * d - 16) < gon(97) for d in range(16, 23)) and gon(97, 8) > 4             # Prop 6.13, Lemma 6.12
assert all(2 * (2 * d) < gon(103) for d in range(18, 23))                                    # Prop 6.14 at 103
assert all(2 * (2 * d - e) < gon(109) for d in (20, 21, 22) for e in (9, 18, 21) if e <= d)  # Prop 6.15
assert all(2 * (44 - e) < gon(113) for e in (8, 14, 15, 16, 21))                             # Prop 6.16
print("Primes p < 10^5, 9 <= d <= 22:", counts)
print("Cases c) of Proposition 4.8:", sorted(exceptions))
print("Single orbits (Mazur) in Table 3:", sorted(SINGLE_ORBIT))
print("SECTION_4_4_MEDIUM_CHECK_PASS")
