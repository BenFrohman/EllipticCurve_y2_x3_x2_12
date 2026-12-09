#!/usr/bin/env python3
"""Extract the Lean statements quoted in the paper, verbatim, from the repository sources.

usage: extract_lean.py REPO_DIR [OUT_DIR]   (default OUT_DIR: lean/ next to this script)

theorem/lemma: text from the declaration keyword up to (not including) the first ':='.
def/abbrev/structure: text up to the first blank line (or an explicit cut marker).
Nothing is retyped: every excerpt is a contiguous slice of the source file.
"""
import re, sys, pathlib
repo = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else 'repo')
src = repo / 'EllipticCurve_y2_x3_x2_12'
out = pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else pathlib.Path(__file__).parent / 'lean'
out.mkdir(parents=True, exist_ok=True)
# name -> (file, cut-marker or None)
SPEC = {
 # Framework.lean
 'GenFamily': ('LiuPass/Framework.lean', None),
 'GenFamily.ord': ('LiuPass/Framework.lean', None),
 'GenFamily.gen': ('LiuPass/Framework.lean', None),
 'GenFamily.minDesc': ('LiuPass/Framework.lean', None),
 'Adv': ('LiuPass/Framework.lean', None),
 'invSucc': ('LiuPass/Framework.lean', None),
 'descSucc': ('LiuPass/Framework.lean', None),
 'reduce': ('LiuPass/Framework.lean', None),
 'AdvClass': ('LiuPass/Framework.lean', None),
 'Negligible': ('LiuPass/Framework.lean', None),
 'OneWay': ('LiuPass/Framework.lean', None),
 'MinDescHard': ('LiuPass/Framework.lean', None),
 'GenFamily.ord_pos': ('LiuPass/Framework.lean', None),
 'invSucc_eq_descSucc_reduce': ('LiuPass/Framework.lean', None),
 'descSucc_le_invSucc': ('LiuPass/Framework.lean', None),
 'minDesc_gen': ('LiuPass/Framework.lean', None),
 'not_minDescHard_allAdv': ('LiuPass/Framework.lean', None),
 # Curve.lean
 'E': ('LiuPass/Curve.lean', None),
 'CurveInstance': ('LiuPass/Curve.lean', None),
 'curveFamily': ('LiuPass/Curve.lean', None),
 'CurveInstance.finOrd': ('LiuPass/Curve.lean', None),
 'liuPass_style_equivalence': ('LiuPass/Curve.lean', None),
 'instanceSeven': ('LiuPass/Curve.lean', None),
 # A2.lean
 'finEncodingListBool': ('LiuPass/A2.lean', None),
 'sdNat': ('LiuPass/A2.lean', None),
 'encPoint': ('LiuPass/A2.lean', None),
 'advInput': ('LiuPass/A2.lean', None),
 'PolyTimeAdv': ('LiuPass/A2.lean', None),
 'polyClass': ('LiuPass/A2.lean', '  closed_reduce'),
 'A2_for': ('LiuPass/A2.lean', None),
 'Samplable': ('LiuPass/A2.lean', None),
 'A2_faithful': ('LiuPass/A2.lean', None),
 'A2_for_iff_oneWay_poly': ('LiuPass/A2.lean', None),
 'A2_for_iff_oneWay': ('LiuPass/A2.lean', None),
 'A2_faithful_iff_core': ('LiuPass/A2.lean', None),
 'oneWay_of_A2_faithful': ('LiuPass/A2.lean', None),
 # A2Audit.lean
 'zero_mem_polyClass': ('LiuPass/A2Audit.lean', None),
 'polyClass_nonempty': ('LiuPass/A2Audit.lean', None),
 'descSucc_zero': ('LiuPass/A2Audit.lean', None),
 'A2_for_negligible_inv_ord': ('LiuPass/A2Audit.lean', None),
 'not_A2_for_of_bounded': ('LiuPass/A2Audit.lean', None),
 'ord_seven': ('LiuPass/A2Audit.lean', None),
 'not_A2_for_seven': ('LiuPass/A2Audit.lean', None),
}
KW = r'(?:noncomputable\s+)?(?:private\s+)?(?:theorem|lemma|def|abbrev|structure|instance)'
def extract(name, fname, cut):
    lines = (src / fname).read_text().split('\n')
    short = name.split('.')[-1] if name.startswith('GenFamily.') else name
    pat = re.compile(r'^' + KW + r'\s+' + re.escape(name) + r'(?=[\s(:{\[]|$)')
    for i, l in enumerate(lines):
        if pat.match(l):
            break
    else:
        raise SystemExit(f'declaration {name} not found in {fname}')
    is_thm = re.match(r'^(theorem|lemma)\b', lines[i]) is not None
    buf = []
    for l in lines[i:]:
        if cut is not None and l.startswith(cut):
            break
        if is_thm and ':=' in l:
            buf.append(l[:l.index(':=')].rstrip())
            break
        if not is_thm and l.strip() == '' :
            break
        buf.append(l)
    return '\n'.join(buf).rstrip() + '\n'
for name, (f, cut) in SPEC.items():
    (out / (name.replace('.', '_') + '.txt')).write_text(extract(name, f, cut))
print(f'wrote {len(SPEC)} excerpts to {out}')
