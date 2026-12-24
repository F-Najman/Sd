"""Scan Paper57 sources for proof placeholders and trust-sensitive constructs.

This supplementary check excludes comments and string literals. Lines labeled
'review' are reported for manual inspection and do not count as errors.
"""
import re, sys
from pathlib import Path

FORBIDDEN = [r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b', r'^\s*(private\s+|protected\s+|noncomputable\s+)*axiom\b',
             r'\bopaque\b', r'\bimplemented_by\b', r'@\[\s*extern', r'\bofReduceBool\b', r'\bunsafe\b',
             r'\bdebug\.skipKernelTC\b', r'\bLean\.trustCompiler\b', r'\bcsimp\b']
REVIEW = [r'^\s*elab\b', r'\belab_rules\b', r'^\s*macro\b', r'\bmacro_rules\b', r'\bset_option\s+(?!maxRecDepth|maxHeartbeats|linter|synthInstance|exponentiation|pp)\S+',
          r'\bimport\s+(?!Mathlib|Paper57)\S+']

def strip(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append('""' + ' ' * max(0, j - i - 1)); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)

root = Path(__file__).resolve().parents[1] / 'Paper57'
files = sorted(root.rglob('*.lean')) + ([root.parent / 'Paper57.lean'] if (root.parent / 'Paper57.lean').exists() else [])
bad = 0
for f in files:
    code = strip(f.read_text())
    for ln, line in enumerate(code.splitlines(), 1):
        for pat in FORBIDDEN:
            if re.search(pat, line):
                print(f'FORBIDDEN {f.relative_to(root.parent)}:{ln}: {line.strip()[:120]}'); bad += 1
        for pat in REVIEW:
            if re.search(pat, line):
                print(f'review    {f.relative_to(root.parent)}:{ln}: {line.strip()[:120]}')
print(f'{len(files)} files scanned, {bad} forbidden hits')
sys.exit(1 if bad else 0)
