"""Index the declarations used by Stage 4 from Lean docstrings and TeX labels.

This is a navigation aid. The elaborated types in Lean take precedence.
Run python3 scripts/inventory.py > INPUTS.md from the Lean package.
"""
import re
from pathlib import Path

package = Path(__file__).resolve().parents[1]
tex = package.parent / 'paper'
root = package / 'Paper57'
labels = {}
for f in sorted((tex / 'sections').glob('*.tex')):
    for i, line in enumerate(f.read_text().splitlines(), 1):
        for m in re.finditer(r'\\label\{([^}]*)\}', line):
            labels[m.group(1)] = f'../paper/sections/{f.name}#L{i}'

anchors = {}
structs = {}  # name -> (file, header, fields)
METHODS = set()  # keys `T.X` of structures referenced as `x.X` through a variable `x : T` (`Link`, `Valid`, ...)
READ = []  # field types of the structures reached so far
FILETEXT = {}  # source text of the file of each structure
CUR = ['']  # source text of the file of the structure being expanded
for f in sorted(root.rglob('*.lean')):
    s = f.read_text()
    # innermost namespace component at each position (for structures declared inside `namespace DivCurve` etc.)
    nss = [(m.start(), m[1], m[2]) for m in re.finditer(r'^(namespace|end) ([\w.]+)', s, re.M)]
    for m in re.finditer(r'^structure ([\w.]+)((?:[^\n]|\n    )*?)\bwhere\n(.*?)(?=\n(?:/-|\S)|\Z)', s, re.S | re.M):
        name, header, body = m.group(1), m.group(2), m.group(3)
        stack = []
        for pos, kw, ns in nss:
            if pos > m.start():
                break
            if kw == 'namespace':
                stack.append(ns)
            elif stack and stack[-1] == ns:
                stack.pop()
        fields = []
        # split body into field chunks: optional docstring followed by '  name :' (or '  [inst : ...]')
        for fm in re.finditer(r'(?:  /--(.*?)-/\n)?  (\w+) :(.*?)(?=\n  /--|\n  \w+ :|\Z)', body, re.S):
            doc = ' '.join((fm.group(1) or '').split()); fname = fm.group(2); ftype = ' '.join(re.sub(r'--[^\n]*', '', fm.group(3)).split())
            fields.append((fname, ftype, doc))
        if '.' not in name and stack and not stack[-1].startswith('Paper57'):
            name = stack[-1].split('.')[-1] + '.' + name   # e.g. `structure Valid` inside `namespace GCurve`
        key = name if name not in structs else f'{name}@{f.relative_to(root)}'
        if '.' in key and '@' not in key:
            METHODS.add(key)
        structs[key] = (str(f.relative_to(root.parent)), header, fields)
        FILETEXT[key] = s
        anchors[key] = s.count('\n', 0, m.start()) + 1

# Prop-valued definitions used as hypotheses (their body is the content of the hypothesis)
propdefs = {}
for f in sorted(root.rglob('*.lean')):
    s = f.read_text()
    for m in re.finditer(r'(?:/--((?:(?!-/).)*?)-/\n)?(?:noncomputable )?def (\w+)((?:[^\n]|\n    )*?): Prop :=\n?(.*?)(?=\n\n|\n/-|\Z)', s, re.S):
        propdefs.setdefault(m.group(2), (str(f.relative_to(root.parent)), ' '.join((m.group(1) or '').split()), ' '.join((m.group(3) + ' : Prop := ' + m.group(4)).split())))

# concrete data types (records of explicit data, frozen definitions): reached but not inputs
CONCRETE = {'PointOfOrder', 'CensusBlock', 'TypeRec', 'MixLevel', 'OrdLevel', 'SingleRec', 'PairRec', 'AlphaShape', 'LargeRow', 'Table3Row'}

def refs(text):
    out = {n for n in structs if '@' not in n and n not in METHODS
           and re.search(r'(?<![\w.])(?:[\w]+\.)*' + re.escape(n) + r'\b', text)}
    # `D.fnCurve.Link`, `hA : A.Link`: a link structure reached through a variable (all candidates are listed)
    # `(D.fd z).Valid`, `D.fnCurve.Link D.gon`: a structure `T.X` reached through a variable of type `T`; it is
    # included if `T` occurs in the field types of a structure already reached (READ) or in `text` itself.
    for n in METHODS:
        head, last = n.rsplit('.', 1)
        if re.search(r'\.' + re.escape(last) + r'\b', text) and \
                re.search(r'(?<![\w.])' + re.escape(head) + r'\b', text + ' ' + ' '.join(READ) + ' ' + CUR[0]):
            out.add(n)
    return out

start = 'Inputs@' + 'Stage4/Main.lean'
if start not in structs:
    start = next(k for k, v in structs.items() if k.startswith('Inputs') and v[0].endswith('Stage4/Main.lean'))
inherited = {}
CAT = r'\((E/O|E/F|E/M|O/E|M/F|O\+E|M\+O\+F|M, E|M, and \(E\)[^)]*|F, resting on[^)]*|E|O|M|F)(?=[;):]|, ?(?:E|O|M|F|uses|with|and|the|from)\b|,? (?!±))'
def bfs(read_all):
    """Reachability from `start`; `read_all` is the list of field types used to resolve `x.X` references."""
    READ[:] = list(read_all)
    inherited.clear()
    order, seen, todo = [], {start}, [start]
    while todo:
        n = todo.pop(0); order.append(n)
        file, header, fields = structs[n]
        CUR[0] = FILETEXT[n]
        # Structure parameters are instantiated by the referencing field (e.g. `StabInputs` built by `Core3.stab`), so only
        # the `extends` clause of the header is followed, not the parameter list.
        ext = header.split('extends', 1)[1] if 'extends' in header else ''
        for fname, ftype, doc in fields + [('extends', ext, '')]:
            fc = re.findall(CAT, doc + ' ')
            for r in sorted(refs(ftype)):
                if r in CONCRETE:
                    continue
                inherited.setdefault(r, set()).update(c.split(',')[0].split(' ')[0] for c in fc)
                if r not in seen:
                    seen.add(r); todo.append(r)
    return order


# Fixed point: a structure `T.X` reached through a variable `x : T` needs `T` to occur in some reached field type.
order = bfs([])
while True:
    read_all = [t for n in order for _, t, _ in structs[n][2]]
    order2 = bfs(read_all)
    if order2 == order:
        break
    order = order2

def cell(value):
    """Escape table separators without changing the displayed formula."""
    return value.replace('|', r'\|')


def manuscript_link(label):
    if label in labels:
        return f'[`{label}`]({labels[label]})'
    return f'`{label}`'


out = ['# Inputs to `Paper57.Stage4.main`', '',
       'Start with [`Stage4.Inputs`](Paper57/Stage4/Main.lean). Each heading links to the Lean',
       'declaration. The labels in the third column link to the [manuscript](../paper/sections/).',
       '', '## How to read the index', '',
       '| Tag | Meaning |', '|---|---|',
       '| E | Result from the literature |',
       '| O | Mathematical argument in the paper |',
       '| M | Identification of a model or of the objects used in a calculation |',
       '| F | Finite computational evidence |',
       '| data | An object or function supplied as input |',
       '| untagged | See the field type in the linked Lean declaration |', '',
       f'[`inventory.py`](scripts/inventory.py) finds {len(order)} structures by following field types and',
       '`extends` clauses. It extracts tags from documentation comments. This is a heuristic index.',
       'It skips structure parameters and can include extra structures when several share a name.',
       'For example, the index includes `DivCurve.Link`, `DivRed.Link` and `DivAction.Link` even',
       'though their instances are constructed from other inputs. Consult the Lean types for the',
       'exact hypotheses.', '']
for n in order:
    file, header, fields = structs[n]
    out += [f'## [`{n.split("@")[0]}`]({file}#L{anchors[n]})', '']
    if 'extends' in header:
        out += [f'Extends `{header.split("extends", 1)[1].split(":")[0].strip()}`', '']
    out += ['| Field | Tag | Paper or source | Description or field type |', '|---|---|---|---|']
    for fname, ftype, doc in fields:
        cats = re.findall(CAT, doc + ' ')
        cat = ', '.join(dict.fromkeys(c.split(',')[0].split(' ')[0] if c.startswith(('F, resting', 'M, and')) else c for c in cats))
        is_struct = bool(refs(ftype) - CONCRETE)
        is_propish = ': Prop' in header or bool(re.search(r'[=≠∣≤<↔¬∧∨∈]|\.Finite\b|\bLink\b|Lemma\b|Equiv\b|Records|Census|NoGeneric|LemFiniteGen|DSt22', ftype))
        is_data0 = bool(re.match(r'^(\{[^}]*\}\s*→\s*)*(\([^)]*\)\s*→\s*)*(Type|Set|ℕ|Multiset|List|Finset|Prop)\b', ftype)) or \
            'Abstract data' in doc or (not cats and re.search(r'\b(X1Model|X1Geom|X1Quot|X1Pic|F2Model|RedModel|HeckeF2|ExcSets)\b', ftype))
        is_data = (is_data0 or not is_propish) and not is_struct
        if not cat and is_struct:
            cat = 'structure'
        if not cat:
            if is_data:
                cat = 'data'
            elif inherited.get(n):
                cat = ', '.join(sorted(inherited[n])) + ' (from the referencing field)'
            else:
                cat = 'untagged'
        labs = sorted(set(re.findall(r'`((?:lem|prop|cor|thm|table|sec):[A-Za-z0-9]+)`', doc)))
        locs = ', '.join(map(manuscript_link, labs))
        cites = ', '.join(dict.fromkeys(re.findall(r'\[[A-Za-z][A-Za-z0-9]*(?:, [^\]]*)?\]', doc)))
        src = ', '.join(x for x in (locs, cites) if x)
        d = doc or ('`' + ftype + '`')
        out.append(f'| `{fname}` | {cat} | {cell(src)} | {cell(d)} |')
    out.append('')
used_defs = sorted(d for d in propdefs if any(re.search(r'(?<![\w.])(?:\w+\.)*' + re.escape(d) + r'\b', structs[n][1] + ' ' + ' '.join(t for _, t, _ in structs[n][2])) for n in order))
if used_defs:
    out += ['## Prop-valued definitions occurring in the field types above', '',
            'These entries expand predicates used in the field types.', '',
            '| Definition | File | Description | Body |', '|---|---|---|---|']
    for d in used_defs:
        f, doc, body = propdefs[d]
        out.append(f'| `{d}` | [`{f}`]({f}) | {cell(doc)} | `{cell(body)}` |')
    out.append('')
print('\n'.join(out).rstrip())
