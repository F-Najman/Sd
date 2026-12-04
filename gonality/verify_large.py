"""Checks for Corollary 4.7 and Proposition 4.11 of the paper (Section 4.1 and Section 4.3).

1. Corollary 4.7: for M = 157 and m = 26, and for M = 229 and m = 44, the m x (M-1) matrices of Lemma 4.1 have rank m
   modulo 2 for every u in (Z/MZ)^x. They are rebuilt here and compared with the stored degree13/dyadic_jets.json and
   degree22/dyadic_jets.json. For 11 <= d <= 13 (resp. 14 <= d <= 22) the matrix for m = 2d consists of the first m
   rows of the first (resp. second) family, so it also has rank m. The cutoffs 2mM are at most B(d) and below 10^5.
2. Proposition 4.11: for each of the N(d) candidate primes p of Corollary 4.7 (degree18, ..., degree22
   large_selected_orders.json) let m = (p-1)/2, let E_p be the set of character orders n | m for which Lemma 4.10
   shows (in any degree) that the characters of order n are not strange, and let L_p be the lcm of the divisors of m
   that are not in E_p. Then str(p) | L_p, and we check that m/L_p does not divide d. The certified orders are taken
   from the verification records of the five degrees (degree18/large_order_coverage_verified.json, made by
   degree18/verify_coverage.py, and degreeNN/large_verified.json for NN = 19, ..., 22, made by degreeNN/verify_large.py,
   degree22/verify_large_simd.py), and we check that each record covers exactly the orders selected for its degree.

Standard library only:  python3 gonality/verify_large.py   (from the root of the repository)
"""
import json
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def rank2(rows):
    basis = {}
    for v in rows:
        while v:
            top = v.bit_length()
            if top not in basis:
                basis[top] = v
                break
            v ^= basis[top]
    return len(basis)


def intersection_rows(M, m, u):
    """Rows n = 1..m of the matrix of Lemma 4.1 modulo 2, column a - 1 for a = 1..M-1, as integers."""
    eps = lambda x: 2 * (x % M) > M
    inv = [pow(a, -1, M) for a in range(1, M)]
    return [sum((eps(n * a) ^ eps(n * u * ia)) << (a - 1) for a, ia in zip(range(1, M), inv)) for n in range(1, m + 1)]


# 1. Corollary 4.7
for degree, M in ((13, 157), (22, 229)):
    m = 2 * degree
    saved = json.loads((ROOT / f"degree{degree}/dyadic_jets.json").read_text())
    assert (saved["m"], saved["M"]) == (m, M)
    assert [r["u"] for r in saved["classes"]] == list(range(1, M))
    for record in saved["classes"]:
        rows = intersection_rows(M, m, record["u"])
        assert rows == [int(x, 16) for x in record["rows"]], (M, record["u"])
        assert rank2(rows) == m
    print(f"M = {M}, m = {m}: all {M - 1} matrices have rank {m} modulo 2 (equal to degree{degree}/dyadic_jets.json)")
B = {11: 6908, 12: 7536, 13: 8374, 14: 16641, 15: 33131, 16: 66049, 17: 66049, 18: 263169, 19: 525313,
     20: 525313, 21: 1050024, 22: 2099200}                                  # Table 2
for d, b in B.items():
    M = 157 if d <= 13 else 229
    assert 2 * (2 * d) * M <= b and 2 * (2 * d) * M < 10 ** 5
    if d <= 12:
        assert b == 4 * d * M                                               # B(d) = 2mM for d = 11, 12

# 2. Proposition 4.11
def divisors(n):
    small = [k for k in range(1, int(n ** 0.5) + 1) if n % k == 0]
    return sorted(set(small + [n // k for k in small]))

candidates, certified = {}, {}
for d, n_orders in zip(range(18, 23), (615, 1147, 3020, 5289, 10065)):
    rows = json.loads((ROOT / f"degree{d}/large_selected_orders.json").read_text())["primes"]
    candidates[d] = [r["p"] for r in rows]
    selected = {(r["p"], n) for r in rows for n in r["orders"]}
    if d == 18:
        record = json.loads((ROOT / "degree18/large_order_coverage_verified.json").read_text())
        assert record["status"] == "PASS" and record["character_orders"] == n_orders
        verified = {(r["p"], n) for r in record["selected_prime_data"] for n in r["orders"]}
    else:
        record = json.loads((ROOT / f"degree{d}/large_verified.json").read_text())
        assert record["status"] == "PASS" and record["missing"] == [] and record["required"] == record["verified"] == n_orders
        verified = {(r["p"], r["order"]) for r in record["results"]}
        assert len(verified) == len(record["results"])
    assert selected == verified and len(selected) == n_orders, d
    for p, n in verified:
        certified.setdefault(p, set()).add(n)
assert sum(map(len, certified.values())) == 10991
print("Proposition 4.11: the verification records for d = 18, ..., 22 cover exactly the 615, 1147, 3020, 5289 and 10065 "
      "selected character orders (10991 pairs (p, n) in total)")
N = {18: 81, 19: 196, 20: 444, 21: 850, 22: 1488}                           # Table 2
assert {d: len(v) for d, v in candidates.items()} == N
pairs = 0
for d, ps in candidates.items():
    for p in ps:
        m = (p - 1) // 2
        divs = divisors(m)
        assert certified[p] <= set(divs) and p > 10 ** 5 and p > 3 * d + 1
        L = lcm(*(n for n in divs if n not in certified[p]))
        assert d % (m // L) != 0, (d, p)
        pairs += 1
print(f"Proposition 4.11: m/L_p does not divide d for all {pairs} pairs (d, p), at {len(certified)} primes, "
      f"with {sum(len(v) for v in certified.values())} certified pairs (p, n)")
print("SECTION_4_LARGE_CHECK_PASS")
