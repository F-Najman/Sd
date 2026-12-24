"""Compare Theorem 1.1 and Table 4 in paper/sections/ with the evaluated Lean lists."""
import ast, re, subprocess
from pathlib import Path

package = Path(__file__).resolve().parents[1]
tex = package.parent / 'paper'
if not __debug__:
    raise SystemExit('Do not disable assertions for this check.')
def primes_upto(n):
    a = bytearray([1]) * (n + 1); a[0] = a[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if a[i]: a[i*i::i] = bytes((n - i*i) // i + 1)
    return [i for i, x in enumerate(a) if x]
PR = primes_upto(1000)
ints = lambda s: list(map(int, re.findall(r'[0-9]+', s)))

intro = (tex / 'sections/01_intro.tex').read_text()
thm = intro.split(r'\label{thm:main}')[1].split(r'\end{theorem}')[0]
want = {}
for line in thm.splitlines():
    if '&=' not in line: continue
    lhs, rhs = line.split('&=')
    ds = ints(lhs); b, *extra = ints(rhs)
    for d in ds: want[d] = [p for p in PR if p <= b] + extra
assert sorted(want) == list(range(9, 23)), sorted(want)

glob = (tex / 'sections/04_global.tex').read_text()
tab = glob.split(r'\label{table:local}')[0].split(r'\midrule')[-1].split(r'\bottomrule')[0]
want_local = {}
for line in tab.splitlines():
    if '&' not in line: continue
    d, row = line.split('&', 1)
    items = re.split(r',', row.replace('\\\\', '').replace('$', ''))
    items = [x.strip() for x in items if x.strip()]
    out = []
    for i, x in enumerate(items):
        if x == r'\dots':
            out += [p for p in PR if out[-1] < p < int(items[i + 1])]
        else:
            out.append(int(x))
    want_local[int(d.replace('$', ''))] = out
assert sorted(want_local) == list(range(9, 23))

res = subprocess.run(['lake', 'env', 'lean', 'Paper57/Checks.lean'], cwd=package, capture_output=True, text=True)
assert res.returncode == 0, res.stdout + res.stderr
blocks = [b for b in re.split(r'\n(?=\[)', res.stdout.strip()) if b.startswith('[')]
got, got_local = (dict(ast.literal_eval(b.replace('\n', ' '))) for b in blocks)
assert got == want, (got, want)
assert got_local == want_local, (got_local, want_local)
print('Theorem 1.1: 14 rows agree,', sum(map(len, want.values())), 'pairs;',
      'Table 4: 14 rows agree,', sum(map(len, want_local.values())), 'pairs at',
      len({p for v in want_local.values() for p in v}), 'primes')
print('TABLES_MATCH_TEX')
