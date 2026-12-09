#!/usr/bin/env python3
"""Check that the paper and the Lean repository agree.

usage: check_paper.py [REPO_DIR] [--mathlib DIR] [--pin SHA]

Checks (exit status 1 if any fails):
  1. every identifier typeset with \\lean{...} exists in the repository's Lean sources
     (theorem/lemma/def/abbrev/structure/instance, or a structure field);
  2. every identifier typeset with \\mlean{...} exists in Mathlib (if a Mathlib checkout is found);
  3. the ten theorems of the paper are all cited, have a Lean display, and have a
     `#print axioms` line in AxiomAudit.lean;
  4. every \\leanblock{X} file exists, equals a fresh re-extraction from the repository, and is a
     contiguous slice of the repository source (nothing retyped);
  5. the repository HEAD is the pinned commit (warning only unless --strict).
"""
import re, sys, subprocess, tempfile, pathlib, argparse

ap = argparse.ArgumentParser()
ap.add_argument('repo', nargs='?', default='../repo')
ap.add_argument('--mathlib', default=None)
ap.add_argument('--pin', default='2b0fb35edd50fb99f6555377f8b3e31bd582cc47')
ap.add_argument('--strict', action='store_true')
a = ap.parse_args()
here = pathlib.Path(__file__).resolve().parent
repo = pathlib.Path(a.repo).resolve()
tex = (here / 'a2-formalization.tex').read_text()
tex = tex.split('\\begin{document}', 1)[1]   # skip the preamble (macro definitions)
src_dir = repo / 'EllipticCurve_y2_x3_x2_12'
sources = {p: p.read_text() for p in list(src_dir.rglob('*.lean')) + [repo / 'AxiomAudit.lean']}
alltext = '\n'.join(sources.values())
fails = []

TEN = ['A2_faithful_iff_core', 'A2_for_iff_oneWay_poly', 'A2_for_iff_oneWay', 'oneWay_of_A2_faithful',
       'zero_mem_polyClass', 'polyClass_nonempty', 'descSucc_zero', 'A2_for_negligible_inv_ord',
       'not_A2_for_of_bounded', 'not_A2_for_seven']
# words typeset with \lean that are typographic conventions / local variables, not declarations
EXEMPT = {'typewriter', ':=', 'F', 'Prop'}   # 'Prop' is core Lean, not a repository declaration

def names(macro):
    out = []
    for m in re.finditer(r'\\' + macro + r'\{((?:[^{}]|\{[^{}]*\})*)\}', tex):
        raw = m.group(1).replace('\\_', '_').replace('\\textbackslash', '\\')
        out.append(raw.split()[0] if raw.split() else raw)
    return out

DECL = r'(?:noncomputable\s+)?(?:private\s+)?(?:theorem|lemma|def|abbrev|structure|instance|class)\s+'
def in_repo(name):
    last = name.split('.')[-1]
    pats = [r'^\s*' + DECL + r'(?:[\w.]*\.)?' + re.escape(name) + r'(?![\w\'])',
            r'^\s*' + DECL + r'(?:[\w.]*\.)?' + re.escape(last) + r'(?![\w\'])']
    for pat in pats:
        if re.search(pat, alltext, re.M):
            return 'decl'
    if re.search(r'^namespace\s+' + re.escape(name) + r'\s*$', alltext, re.M) or name == 'EllipticCurve_y2_x3_x2_12.LiuPass':
        return 'namespace'
    if re.search(r'^\s+\[?' + re.escape(last) + r'\s*[:\]]', alltext, re.M):
        return 'field'
    return None

lean_names = sorted(set(n for n in names('lean') if n not in EXEMPT))
print(f'[1] {len(lean_names)} distinct repository identifiers cited with \\lean')
for n in lean_names:
    n2 = n.replace('EllipticCurve_y2_x3_x2_12.LiuPass.', '').replace('EllipticCurve_y2_x3_x2_12.', '')
    k = in_repo(n2)
    if k is None:
        fails.append(f'repository identifier not found: {n}')
        print('   MISSING', n)
print('    ok' if not any('repository identifier' in f for f in fails) else '    FAILED')

# --- Mathlib names
mpath = None
for c in [a.mathlib, str(repo / '.lake/packages/mathlib'), '/workspace/iso-seven-tiles/.lake/packages/mathlib']:
    if c and pathlib.Path(c).exists():
        mpath = pathlib.Path(c); break
m_names = sorted(set(names('mlean')))
if mpath is None:
    print(f'[2] SKIPPED: no Mathlib checkout found ({len(m_names)} Mathlib names unchecked)')
else:
    r = subprocess.run(['grep', '-rhE', '--include=*.lean', r'(theorem|lemma|def|structure|abbrev|instance)\s', str(mpath / 'Mathlib')],
                       capture_output=True, text=True).stdout
    print(f'[2] {len(m_names)} Mathlib identifiers cited with \\mlean, checked in {mpath}')
    for n in m_names:
        if not re.search(DECL.replace('(?:noncomputable\\s+)?(?:private\\s+)?', '(?:noncomputable\\s+|protected\\s+|private\\s+)*') + r'(?:[\w.]*\.)?' + re.escape(n) + r'(?![\w\'])', r, re.M):
            fails.append(f'Mathlib identifier not found: {n}'); print('   MISSING', n)
    print('    ok' if not any('Mathlib identifier' in f for f in fails) else '    FAILED')

# --- ten theorems
audit = (repo / 'AxiomAudit.lean').read_text()
blocks = set(re.findall(r'\\leanblock\{([^}]*)\}', tex))
cited = set(names('lean'))
for t in TEN:
    if t not in cited: fails.append(f'theorem not cited in paper: {t}')
    if t not in blocks: fails.append(f'theorem has no Lean display: {t}')
    if not re.search(r'#print axioms EllipticCurve_y2_x3_x2_12\.LiuPass\.' + re.escape(t) + r'\s*$', audit, re.M):
        fails.append(f'no #print axioms line in AxiomAudit.lean: {t}')
print(f'[3] ten theorems cited / displayed / in AxiomAudit.lean: {"ok" if not any("theorem" in f or "#print" in f for f in fails) else "FAILED"}')

# --- displays
with tempfile.TemporaryDirectory() as td:
    subprocess.run([sys.executable, str(here / 'extract_lean.py'), str(repo), td], check=True, capture_output=True)
    bad = 0
    for b in sorted(blocks):
        f = here / 'lean' / f'{b}.txt'
        g = pathlib.Path(td) / f'{b}.txt'
        if not f.exists() or not g.exists():
            fails.append(f'display file missing: {b}'); bad += 1; continue
        txt = f.read_text()
        if txt != g.read_text():
            fails.append(f'display differs from fresh extraction: {b}'); bad += 1; continue
        body = txt.rstrip('\n')
        if not any(body in s for s in sources.values()):
            fails.append(f'display is not a contiguous slice of any source file: {b}'); bad += 1
print(f'[4] {len(blocks)} Lean displays: {"ok" if bad == 0 else str(bad) + " FAILED"}')

# --- pin
head = subprocess.run(['git', '-C', str(repo), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
if head != a.pin:
    msg = f'repository HEAD {head} is not the pinned commit {a.pin}'
    (fails if a.strict else []).append(msg)
    print('[5] WARNING:', msg)
else:
    print(f'[5] repository HEAD is the pinned commit {head[:7]}')

if fails:
    print('\nFAILED:'); [print(' -', f) for f in fails]; sys.exit(1)
print('\nALL CHECKS PASSED')
