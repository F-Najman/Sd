"""Check the per-pair records of the degree-18 non-strangeness computations (large_order.m, large_order_special.m).

For each of the 615 pairs (p, n) of large_order_coverage_verified.json (81 primes), large_orders/p{p}_n{n}.log must be a
complete run: it loads strange_primes.magma, starts with the auxiliary prime q (prime, q = 1 mod n, q not dividing
6p(p-1)), reports dim S = linear complexity on trial 1, and ends with NONSTRANGE ... rigorously_verified=true; the record
large_orders/p{p}_n{n}.json must have status PASS. The SHA256 of the log must agree with the hash recorded in
degree19/large_verified.json for the 555 pairs inherited there. Runs from the repository root or from degree18/:
    python3 -I degree18/verify_large_orders.py
No Magma is run: this checks the stored records, not the linear algebra.
"""
import hashlib, json, math, re, sys
from pathlib import Path

D = Path(__file__).resolve().parent
R = D.parent
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def prime(n): return n >= 2 and all(n % k for k in range(2, math.isqrt(n) + 1))

sel = json.loads((D / 'large_order_coverage_verified.json').read_text())['selected_prime_data']
pairs = sorted((int(v['p']), int(n)) for v in sel for n in v['orders'])
assert len(pairs) == len(set(pairs)) == 615 and len({p for p, _ in pairs}) == 81
inherited = {(r['p'], r['order']): r['log_sha256']
             for r in json.loads((R / 'degree19/large_verified.json').read_text())['results'] if r.get('inherited')}
assert len(inherited) == 555 and set(inherited) <= set(pairs)
special = {(r['p'], r['order']) for r in json.loads((D / 'large_orders/special_results.json').read_text())['results']
           if r['status'] == 'PASS'}
first = {(r['p'], r['order']): r['status'] for r in json.loads((D / 'large_orders/all_results.json').read_text())['results']}
assert set(first) == set(pairs)

matched = reconstructed = 0
for p, n in pairs:
    log = D / f'large_orders/p{p}_n{n}.log'
    lines = log.read_text().splitlines()
    assert len(lines) == 4, log
    assert lines[0].startswith('Loading "') and lines[0].endswith('/strange_primes.magma"'), log
    m = re.fullmatch(rf'S18_SELECTED_CHARACTER_START p={p} order={n} auxiliary_prime=(\d+)', lines[1])
    assert m, log
    q = int(m[1])
    assert prime(p) and n > 1 and (p - 1) % (2 * n) == 0, log
    assert prime(q) and (q - 1) % n == 0 and (6 * p * (p - 1)) % q != 0, log
    t = re.fullmatch(rf'\s*order {n}: dim S = (\d+), linear complexity (\d+) \(trial (\d+); setup .*\)', lines[2])
    assert t and int(t[1]) > 0 and t[1] == t[2] and t[3] == '1', log
    assert re.fullmatch(rf'S18_SELECTED_CHARACTER_NONSTRANGE p={p} order={n} auxiliary_prime={q} '
                        r'rigorously_verified=true elapsed=[0-9.]+', lines[3]), log
    rec = json.loads(log.with_suffix('.json').read_text())
    assert (rec['p'], rec['order'], rec['status']) == (p, n, 'PASS'), log
    if rec['exit_code'] != 0:
        assert rec['exit_code'] is None and rec.get('bookkeeping_reconstructed_from_completed_log') \
            and rec.get('log_sha256') == sha(log), log
        reconstructed += 1
    if (p, n) in inherited:
        assert inherited[p, n] == sha(log), log
        matched += 1

failed_first = sorted(k for k, s in first.items() if s != 'PASS')
assert all(k in special for k in failed_first)
print(f'S18_LARGE_ORDER_RECORDS_VERIFIED pairs={len(pairs)} primes=81 trial1_full_dimension={len(pairs)} '
      f'degree19_hashes_matched={matched} no_degree19_reference={len(pairs) - matched} reconstructed_bookkeeping={reconstructed}')
print(f'first batch (all_results.json): {len(first) - len(failed_first)} PASS, {len(failed_first)} not PASS '
      f'(at p = {sorted({p for p, _ in failed_first})}); special batch (special_results.json): {len(special)} PASS; '
      f'not-PASS first-batch pairs covered by the special batch: {sum(1 for k in failed_first if k in special)}')
print('strange_primes.magma sha256', sha(D / 'strange_primes.magma'))
