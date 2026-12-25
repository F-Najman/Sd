"""Generate Lean sources for one Stage 4 sieve run in a temporary directory.

Invoked by regenerate.py. Level 37 uses the archived matrices. Levels 41 and
43 use matrices from a fresh run on the degree-16 census. Check the rank
certificates and the assembled rows before emitting the Lean modules.
"""
import sys, json, gzip, hashlib
from pathlib import Path

if not __debug__:
    raise SystemExit('Please run with assertions enabled.')

SD = Path(__file__).resolve().parents[3] / 'audit11'
N = int(sys.argv[1])
W = Path(sys.argv[2]).resolve()
variant = sys.argv[3]
if N not in (37, 41, 43) or (N == 37 and variant != 'single-source'):
    raise SystemExit('Unexpected sieve level or variant')
FRESH = N != 37
SRCFILE = (SD.parent / ('degree16' if FRESH else 'audit11') / f'sources{N}.m')
srcname = SRCFILE.relative_to(SD.parent).as_posix()
suffix, SUF, CHUNK = {
    'single-source': ('', '', 10 if FRESH else 7),
    'mixed': ('m', '_mixed', 8),
    'pair': ('p', '_pair', 9),
}[variant]
TAG = f'L{N}{suffix}'
origin = ('These matrices were regenerated from the degree-16 census.' if FRESH else
          'The matrices agree with `audit11/full37/matrices.json.gz`.')
OPEN = '' if TAG == f'L{N}' else f'open Paper57.Stage4.Sieve.L{N} (n N T)\n'
ex = json.loads((W / f'full{N}/mult_export{SUF}.json').read_text())
arch = None if FRESH else json.load(gzip.open(SD / f'full{N}/matrices.json.gz', 'rt'))
n, nprod = ex['n'], ex['nprod']
T = [[int(x, 16) for x in row] for row in ex['T']]
assert len(T) == n and all(len(r) == n for r in T)
srcs = ex['sources']
if not FRESH:
    assert [s['source'] for s in srcs] == [a['source'] for a in arch]
    for s, a in zip(srcs, arch):
        assert s['rows'] == a['rows'], (N, s['source'])

def sel(f, R):
    a = 0
    for m, r in enumerate(R):
        if f >> m & 1: a ^= r
    return a

def blk(lam, r, row, hs, off):
    a = 0
    for h in hs:
        a ^= sel(sel(h, row), lam) << off; off += r
    return a

def cert(rows):
    """pivot columns c_j and X = S^{-1} (rows x_j over the row indices), S_ij = bit c_j of rows[i]"""
    m = len(rows); M = list(rows); E = [1 << i for i in range(m)]; piv = []
    r = 0
    for i in range(m):
        # pick pivot: lowest set bit among remaining rows
        k = None
        for j in range(r, m):
            if M[j]:
                b = (M[j] & -M[j]).bit_length() - 1
                if k is None or b < k[0]: k = (b, j)
        assert k is not None, 'rank deficient'
        b, j = k
        M[r], M[j] = M[j], M[r]; E[r], E[j] = E[j], E[r]
        for t in range(m):
            if t != r and M[t] >> b & 1:
                M[t] ^= M[r]; E[t] ^= E[r]
        piv.append(b); r += 1
    # now M[j] has bit piv[j] and no other pivot bit: E S = I with S = rows restricted to piv
    out = list(zip(piv, E))
    for i, v in enumerate(rows):
        acc = 0
        for c, x in out:
            if v >> c & 1: acc ^= x
        assert acc == 1 << i
    return out

def check(C):
    assert len(C['lam']) == nprod and len(C['bp']) == n and len(C['bm']) == n and len(C['rows']) == n
    assert C['f'] % (1 << n) != 0
    assert sel(C['f'], C['bp']) == 0 and all(sel(h, C['bp']) == 0 for h in C['hs'])
    assert all(sel(sel(C['f'], row), C['lam']) == 0 for row in T)
    for i in range(n):
        assert C['rows'][i] == C['bm'][i] ^ blk(C['lam'], C['r'], T[i], C['hs'], C['nw']), i
    return True

def key(C):   # Lean key of a source: `i`, or `(i, j, off)` for a pair task
    v = C['source']
    return f'({v[0]}, {v[1]}, {v[2]})' if isinstance(v, list) else str(v)
def nm(C):    # Lean name suffix
    v = C['source']
    return f'{v[0]}_{v[1]}_{v[2]}' if isinstance(v, list) else str(v)
PAIR = isinstance(srcs[0]['source'], list) if srcs else False
KT = 'ℕ × ℕ × ℕ' if PAIR else 'ℕ'
KTP = f'({KT})' if PAIR else KT
certs = []
for s in srcs:
    C = {'source': s['source'], 'degree': s['degree'], 'orbit': s['orbit'], 'f': int(s['F'], 16),
         'hs': [int(h, 16) for h in s['H']], 'bp': [int(x, 16) for x in s['bp']],
         'bm': [int(x, 16) for x in s['bm']], 'nw': s['nw'], 'r': s['r'],
         'lam': [int(x, 16) for x in s['lam']], 'rows': [int(x, 16) for x in s['rows']]}
    C['cert'] = cert(C['rows'])
    check(C)
    certs.append(C)
print('GEN_CHECK_PASS', N, 'sources', len(certs), 'n', n, 'nprod', nprod, flush=True)

sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
inputs = {
    f'audit11/full{N}/build.m': sha(SD / f'full{N}/build.m'),
    f'audit11/full{N}/stage2.m': sha(SD / f'full{N}/stage2.m'),
    srcname: sha(SRCFILE),
    'audit11/full_sieve.py': sha(SD / 'full_sieve.py'),
    'audit11/unit_arithmetic.py': sha(SD / 'unit_arithmetic.py'),
    f'{W.name}/full{N}/units_data.m (regenerated)': sha(W / f'full{N}/units_data.m'),
    f'{W.name}/full{N}/hecke_jets.m (regenerated)': sha(W / f'full{N}/hecke_jets.m'),
    f'{W.name}/full{N}/mult_export{SUF}.json (regenerated)': sha(W / f'full{N}/mult_export{SUF}.json'),
}
if not FRESH:
    inputs[f'audit11/full{N}/matrices.json.gz'] = sha(SD / f'full{N}/matrices.json.gz')
    inputs[f'audit11/full{N}/sieve.json'] = sha(SD / f'full{N}/sieve.json')
H = lambda x: hex(x)
L = W / 'generated' / TAG
L.mkdir(parents=True, exist_ok=True)
def lst(xs, ind='  '):
    return '[' + (',\n' + ind).join(H(x) for x in xs) + ']'
hdr_inputs = '\n'.join(f'* `{k}`: `{v}`' for k, v in inputs.items())
tab = f'''import Paper57.Stage4.Sieve.Cert

/-!
# Paper 57, Stage 4, track S: the multiplication table at `{N}`

Generated by `scripts/sieve/gen_lean.py` for level {N}. `T[i][m]` (bitmask over
`N = {nprod}`) are the coordinates of `s_i s_m` in the archive's product basis `p_0, …, p_{{N-1}}`,
where `s_0, …, s_{{n-1}}` (`n = {n}`) is the archive's basis of `H⁰(X₁({N})_{{𝔽₂}}, {'2K' if ex['section_degree'] == 2 else 'K'})`
(`audit11/full_sieve.py`, function `tensor`, recomputed from the regenerated `units_data.m`).
Inputs and their SHA-256:

{hdr_inputs}
-/

set_option maxRecDepth 8000

namespace Paper57.Stage4.Sieve.L{N}

/-- `n = dim H⁰(X, 𝓛)` at `{N}`. -/
def n : ℕ := {n}

/-- `N`, the number of product basis elements at `{N}`. -/
def N : ℕ := {nprod}

''' + ''.join(f'''/-- Row `{i}` of the multiplication table at `{N}`. -/
def T{i} : List ℕ := {lst(row)}

''' for i, row in enumerate(T)) + f'''/-- The multiplication table at `{N}`. -/
def T : List (List ℕ) := [{', '.join(f'T{i}' for i in range(n))}]

end Paper57.Stage4.Sieve.L{N}
'''
if TAG == f'L{N}':
    (L / 'Table.lean').write_text(tab)
else:
    old = json.loads((W / f'full{N}/mult_export.json').read_text())
    assert old['T'] == ex['T'] and old['n'] == n and old['nprod'] == nprod, 'table differs from the main run'
mods = []
for ci in range(0, len(certs), CHUNK):
    chunk = certs[ci:ci + CHUNK]; k = ci // CHUNK; mods.append((k, chunk))
    body = f'''import Paper57.Stage4.Sieve.L{N}.Table

/-!
# Paper 57, Stage 4, track S: `lem:mult` certificates at `{N}`, part {k}

Generated from `{srcname}` using the sieve scripts under `audit11/`.
{origin}
Each `SrcCert` for this {variant} sieve is checked against `L{N}.T`.
-/

set_option maxRecDepth 8000

namespace Paper57.Stage4.Sieve.{TAG}

open Paper57.Stage4.Sieve
{OPEN}
'''
    for C in chunk:
        si = nm(C)
        body += f'''/-- Source `{si}` at `{N}` (degree {C['degree']}, orbit {C['orbit']}): the certificate of `lem:mult` for
`α A₃ x` (`full{N}/sieve.json`, source {si}; `full{N}/matrices.json.gz`, entry of source {si}). -/
def src{si} : SrcCert where
  f := {H(C['f'])}
  hs := {lst(C['hs'])}
  bp := {lst(C['bp'])}
  bm := {lst(C['bm'])}
  nw := {C['nw']}
  r := {C['r']}
  lam := {lst(C['lam'])}
  rows := {lst(C['rows'])}
  cert := [{', '.join(f'({c}, {H(x)})' for c, x in C['cert'])}]

/-- Kernel check of the certificate of source `{si}` at `{N}`. -/
theorem src{si}_check : src{si}.check n N T = true := by decide +kernel

'''
    body += f'''/-- The certificates of part {k} at `{N}`. -/
def certs{k} : List ({KTP} × SrcCert) := [{', '.join(f'({key(C)}, src{nm(C)})' for C in chunk)}]

theorem certs{k}_check : ∀ e ∈ certs{k}, e.2.check n N T = true := by
  intro e he
  simp only [certs{k}, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {' | '.join('rfl' for _ in chunk)}
''' + '\n'.join(f'  · exact src{nm(C)}_check' for C in chunk) + '\n\n'
    body += f'end Paper57.Stage4.Sieve.{TAG}\n'
    (L / f'Src{k}.lean').write_text(body)
imports = '\n'.join(f'import Paper57.Stage4.Sieve.{TAG}.Src{k}' for k, _ in mods)
data = f'''{imports}

/-!
# Paper 57, Stage 4, track S: all `lem:mult` certificates at `{N}`

Generated by `scripts/sieve/gen_lean.py` for level {N}. `certs`: the pairs
(census source, certificate) for the {len(certs)} certified sources at `{N}`
(`{srcname}`); `certs_check`: every certificate passes
`SrcCert.check` (kernel checks in `Src*.lean`).
-/

namespace Paper57.Stage4.Sieve.{TAG}

open Paper57.Stage4.Sieve
{OPEN}
/-- The certified sources at `{N}` with their certificates. -/
def certs : List ({KTP} × SrcCert) := {' ++ '.join(f'certs{k}' for k, _ in mods)}

/-- The census sources at `{N}` with a certificate. -/
def sources : List {KTP} := [{', '.join(key(C) for C in certs)}]

theorem sources_eq : certs.map Prod.fst = sources := by decide +kernel

/-- Every certificate at `{N}` passes the check. -/
theorem certs_check : ∀ e ∈ certs, e.2.check n N T = true := by
  intro e he
''' + (f'''  exact certs0_check e he''' if len(mods) == 1 else f'''  simp only [certs, List.mem_append, or_assoc] at he
  rcases he with {' | '.join('h' for _ in mods)}
''' + '\n'.join(f'  · exact certs{k}_check e h' for k, _ in mods)) + f'''

end Paper57.Stage4.Sieve.{TAG}
'''
(L / 'Data.lean').write_text(data)
print('LEAN', L, 'modules', len(mods) + 2)
