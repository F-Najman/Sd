"""Proposition 6.4 (p = 53): the computations with t = (<10>-1)A_3 alone.

The Magma computations relative53.m and full_cusps53.m use t = ((<10>-1)A_q) for q = 2, 3, 5, 7. Here we rebuild
(<10>-1)A_3 from the q-expansions in full53/units_data.m (SHA256 19272045..., as in proof_manifest.json), check that it
is the q = 3 block of the stored relative53_data.m, and run the profile checks of profile_kernels.py with it alone:
  * the supersingular closed point SS_13 (from ../degree16/sources53.m) plus degree 8 on the rational cusps: the relative
    rank condition, with the 13 geometric points of SS_13 forming one fibre of X_1(53) -> X_1(53)/<10>;
  * degree 21 on the rational cusps: the formal immersion criterion, and the relative rank condition at the divisors
    containing a full orbit of <10> (the two orbits are the even and the odd powers of the generator).

Run with Sage's python3 from this folder:  python3 verify53_q3.py
"""
import re
import sys
import time
from pathlib import Path

W = Path(__file__).resolve().parent
sys.path.insert(0, str(W))
from sage.all import GF, matrix
from intrinsic_model import Model, bm, coeff
from unit_arithmetic import lit, matbits
from profile_kernels import Span, profiles, check_profile

F2 = GF(2)


class Model53(Model):
    def __init__(self):
        p = self.p = 53
        s = (W / 'full53/units_data.m').read_text()
        self.g = g = int(re.search(r'genus:=(\d+)', s)[1])
        self.prec = prec = int(re.search(r'precision:=(\d+)', s)[1])
        self.root = int(re.search(r'DiamondRoot:=(\d+)', s)[1])
        self.m = (p - 1) // 2
        self.Q = bm(matbits(s, 'qcoeffs'), prec)
        self.D = bm(matbits(s, 'DiamondMatrix'), g)
        self.I = matrix.identity(F2, g)
        assert self.D ** self.m == self.I
        self.RX = bm(matbits(s, 'UnitXRelations'), 2 * g)
        self.RY = bm(matbits(s, 'UnitYRelations'), 2 * g)
        self.cache = {}
        src = (W.parent / 'degree16/sources53.m').read_text().replace('true', 'True').replace('false', 'False')
        self.sources = lit(src, 'AuditSources')


t0 = time.monotonic()
M = Model53()
g = M.g
assert g == 92 and M.m == 26
h = M.D ** M.log(10)
assert h != M.I and h ** 13 == M.I and M.D ** M.log(4) in [h ** k for k in range(13)]   # <10> generates <4>
A3 = M.operators(10, [3])[0]
assert A3 == M.operators(10, [2, 3, 5, 7])[1]

# the q = 3 block of the stored export (blocks in the order q = 2, 3, 5, 7)
stored = lit((W / 'relative53_data.m').read_text(), 'RelativeCuspJets')
assert len(stored) == 26
for k, rr in enumerate(stored):
    mine = A3 * M.D ** k * M.Q[:, 1:9]
    assert len(rr) == 4 * g and matrix(F2, rr[g:2 * g]) == mine, k
print('the q = 3 block of relative53_data.m equals (<10>-1)A_3 rebuilt from the q-expansions', flush=True)

F, z, orb = M.point(13)                       # SS_13, fixed by Delta(53)
assert orb == 1
B = coeff(A3.change_ring(F) * z, 13)
assert B.rank() == 12
stored_ss = matrix(F2, lit((W / 'relative53_data.m').read_text(), 'RelativeSSMatrices')[0])[g:2 * g]
assert B.column_space() == stored_ss.column_space()
orbits = [list(range(s, 26, 2)) for s in range(2)]
counts = {}
for name, base, c in (('SS_13 + C_8', [sum(int(B[i, j]) << i for i in range(g)) for j in range(13)], 8),
                      ('C_21', [], 21)):
    span = Span()
    for v in base:
        span.add(v)
    assert len(span.b) == (12 if base else 0)
    jets = [A3 * M.D ** k * M.Q[:, 1:c + 1] for k in range(26)]
    cols = [[span.red(sum(int(J[i, j]) << i for i in range(g))) for j in range(c)] for J in jets]
    n = 0
    for pr in profiles(26, c, 3):
        r = check_profile(cols, pr, c, orbits, 3)
        assert r['status'] == 'PASS', (name, pr, r)
        n += 1
    counts[name] = n
    print(f'{name}: all {n} profiles PASS with t = (<10>-1)A_3 ({round(time.monotonic() - t0)} s)', flush=True)
assert counts == {'SS_13 + C_8': 26, 'C_21': 78626}
print('PROP_6_4_Q3_PASS')
