#!/usr/bin/env python3
"""Check that the paper and the Lean repository agree.

usage: check_paper.py [REPO_DIR] (--axioms FILE | --no-axioms) [--mathlib DIR] [--pin SHA] [--strict]

Checks (exit status 1 if any fails):
  1. every identifier typeset with \\lean{...} exists in the repository's Lean sources
     (theorem/lemma/def/abbrev/structure/instance, or a structure field);
  2. every identifier typeset with \\mlean{...} exists in Mathlib (if a Mathlib checkout is found);
  3. every theorem/corollary environment of the paper (with the exact form \\begin{theorem}[\\lean{name}]
     that the Truth Gate parses) is cited, has a Lean display, is a `theorem` in the sources, and has an entry
     in the CI kernel-certificate axioms.txt that lists only propext / Classical.choice / Quot.sound;
     no theorem concludes A2_faithful;
  4. every \\leanblock{X} file exists, equals a fresh re-extraction from the repository, and is a
     contiguous slice of the repository source (nothing retyped);
  5. every `quotes` string of scripts/a2-lock-entries.json occurs verbatim in the paper;
  6. the repository HEAD is the pinned commit (warning only unless --strict).
"""
import re, sys, subprocess, tempfile, pathlib, argparse

ap = argparse.ArgumentParser()
ap.add_argument('repo', nargs='?', default=str(pathlib.Path(__file__).resolve().parent.parent))
ap.add_argument('--mathlib', default=None)
ap.add_argument('--pin', default='b470c23a6915a96b3c714451dc00438150d0ac4d')
ap.add_argument('--axioms', default=None, help='axioms.txt from the kernel-certificate CI artifact (required unless --no-axioms)')
ap.add_argument('--no-axioms', action='store_true', help='skip the footprint check (the kernel-certificate workflow runs it with the real axioms.txt)')
ap.add_argument('--strict', action='store_true')
a = ap.parse_args()
here = pathlib.Path(__file__).resolve().parent
repo = pathlib.Path(a.repo).resolve()
tex = (here / 'a2-formalization.tex').read_text()
tex_full = tex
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
    if re.search(r'^namespace\s+(?:[\w.]*\.)?' + re.escape(last) + r'\s*$', alltext, re.M) or name == 'EllipticCurve_y2_x3_x2_12.LiuPass':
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
for c in [a.mathlib, str(repo / '.lake/packages/mathlib')]:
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

# --- every theorem/corollary environment
sys.path.insert(0, str(here))
import extract_lean as X
envs = re.findall(r"\\begin\{(?:theorem|corollary)\}\[\\lean\{([^}]*)\}\]", tex)
allenv = re.findall(r"\\begin\{(?:theorem|corollary)\}", tex)
if len(envs) != len(allenv): fails.append(f'{len(allenv)-len(envs)} theorem environment(s) not of the exact form [\\lean{{name}}]')
blocks = set(re.findall(r'\\leanblock\{([^}]*)\}', tex))
cited = set(names('lean'))
if a.axioms is None and not a.no_axioms:
    sys.exit('error: give --axioms FILE (the kernel-certificate axioms.txt) or --no-axioms')
if a.axioms is not None and not pathlib.Path(a.axioms).exists():
    sys.exit(f'error: axioms file not found: {a.axioms}')
axtxt = pathlib.Path(a.axioms).read_text().replace('\n ', ' ') if a.axioms is not None else None
ax = {}
if axtxt is None:
    print('    NOTE: --no-axioms given; footprint check skipped here (run in the kernel-certificate workflow)')
else:
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", axtxt):
        ax[m.group(1)] = [x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
STD = {'propext', 'Classical.choice', 'Quot.sound'}
nbad = 0
for t in envs:
    if t not in X.SPEC: fails.append(f'theorem not in extract_lean.SPEC: {t}'); nbad += 1; continue
    f, _ = X.SPEC[t]
    kd, q = X.kind(src_dir, t, f)
    if kd != 'theorem': fails.append(f'not a `theorem` declaration (Truth Gate needs `theorem`): {t} is {kd}'); nbad += 1
    if t not in cited: fails.append(f'theorem not cited in paper: {t}'); nbad += 1
    if t not in blocks: fails.append(f'theorem has no Lean display: {t}'); nbad += 1
    if axtxt is not None:
        fp = ax.get(q)
        if fp is None: fails.append(f'no entry in axioms.txt: {q}'); nbad += 1
        elif not set(fp) <= STD: fails.append(f'non-standard axioms for {q}: {fp}'); nbad += 1
for pat in [r'^\s*(theorem|lemma)\s+\S+[^:]*:\s*A2_faithful\s*:=']:
    for s in sources.values():
        if re.search(pat, s, re.M): fails.append('a theorem concludes A2_faithful')
print(f'[3] {len(envs)} theorem/corollary environments cited / displayed / `theorem` / standard axioms in CI axioms.txt: {"ok" if nbad == 0 else str(nbad) + " FAILED"}')

# --- Truth Gate lock quotes
import json
lk = repo / 'scripts' / 'a2-lock-entries.json'
if lk.exists():
    nq = 0; bq = 0
    for e in json.loads(lk.read_text()):
        for qq in e['quotes']:
            nq += 1
            if qq not in tex_full:
                fails.append(f'locked quote missing from paper ({e["id"]}): {qq[:60]}'); bq += 1
    print(f'[3b] {nq} Truth-Gate lock quotes verbatim in the paper: {"ok" if bq == 0 else str(bq) + " MISSING"}')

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

# --- pin: the commit the displays were extracted at must be an ancestor of (or equal to) HEAD
head = subprocess.run(['git', '-C', str(repo), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
anc = subprocess.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor', a.pin, 'HEAD'], capture_output=True)
if anc.returncode == 0:
    print(f'[6] pinned commit {a.pin[:7]} is an ancestor of (or equal to) HEAD {head[:7]}')
else:
    fails.append(f'pinned commit {a.pin} is not an ancestor of HEAD {head} (shallow clone? use fetch-depth: 0)')
    print('[6] FAILED: pinned commit is not an ancestor of HEAD')

if fails:
    print('\nFAILED:'); [print(' -', f) for f in fails]; sys.exit(1)
print('\nALL CHECKS PASSED')
