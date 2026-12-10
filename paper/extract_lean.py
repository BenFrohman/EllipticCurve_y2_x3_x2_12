#!/usr/bin/env python3
"""Extract the Lean statements quoted in the paper, verbatim, from the repository sources.

usage: extract_lean.py REPO_DIR [OUT_DIR]   (default OUT_DIR: lean/ next to this script)

theorem/lemma: text from the declaration keyword up to (not including) the first ':=' that is at
parenthesis depth 0. def/abbrev/structure: text up to the first blank line (or an explicit cut marker).
Nothing is retyped: every excerpt is a contiguous slice of the source file.
Also usable as a module (see make_locks_list.py).
"""
import re, sys, pathlib

L, F, A, C = 'LiuPass/Framework.lean', 'LiuPass/Curve.lean', 'LiuPass/A2.lean', 'LiuPass/A2Audit.lean'
ASM = 'LiuPass/Assumptions.lean'
SC, BA, TH, TB = 'A2Follow/SanityChecks.lean', 'A2Follow/BitAdequacy.lean', 'A2Follow/TM2Hyp.lean', 'A2Follow/TM2Bounds.lean'
BL, GG = 'A2Follow/Blinding.lean', 'A2Follow/GGMCounting.lean'
SH = 'A2Follow/ShoupGGM.lean'
SP = 'A2Follow/ShoupPMF.lean'
ZM = 'LiuPass/ZeroMachine.lean'
# name -> (file relative to EllipticCurve_y2_x3_x2_12/, cut-marker or None)
SPEC = {
 # Framework.lean
 'GenFamily': (L, None), 'GenFamily.ord': (L, None), 'GenFamily.gen': (L, None),
 'GenFamily.minDesc': (L, None), 'GenFamily.ord_pos': (L, None), 'Adv': (L, None),
 'invSucc': (L, None), 'descSucc': (L, None), 'reduce': (L, None), 'AdvClass': (L, None),
 'Negligible': (L, None), 'OneWay': (L, None), 'MinDescHard': (L, None),
 'invSucc_eq_descSucc_reduce': (L, None), 'descSucc_le_invSucc': (L, None),
 'minDesc_gen': (L, None), 'not_minDescHard_allAdv': (L, None),
 # Curve.lean
 'E': (F, None), 'CurveInstance': (F, None), 'CurveInstance.finOrd': (F, None),
 'curveFamily': (F, None), 'liuPass_style_equivalence': (F, None), 'instanceSeven': (F, None),
 'E_Δ_ne_zero': (F, None), 'addOrderOf_T₂': (F, None), 'pointCoords_injective': (F, None),
 'not_oneWay_allAdv_curve': (F, None),
 # A2.lean
 'finEncodingListBool': (A, None), 'sdNat': (A, None), 'encPoint': (A, None), 'advInput': (A, None),
 'PolyTimeAdv': (A, None), 'polyClass': (A, '  closed_reduce'), 'A2_for': (A, None),
 'Samplable': (A, None), 'A2_faithful': (A, None), 'reduce_reduce': (A, None),
 'A2_for_iff_oneWay_poly': (A, None), 'A2_for_iff_oneWay': (A, None),
 'A2_faithful_iff_core': (A, None), 'oneWay_of_A2_faithful': (A, None),
 # ZeroMachine / A2Audit
 'zeroTM_run': (ZM, None), 'decodeNat_nil': (ZM, None),
 'zero_mem_polyClass': (C, None), 'polyClass_nonempty': (C, None), 'descSucc_zero': (C, None),
 'A2_for_negligible_inv_ord': (C, None), 'not_A2_for_of_bounded': (C, None),
 'ord_seven': (C, None), 'not_A2_for_seven': (C, None),
 # Assumptions.lean
 'minDescHard_blindAdv': (ASM, None), 'superPoly_cyclicFamily': (ASM, None),
 'SuperPoly': (ASM, None), 'blindAdv': (ASM, '  closed_reduce'), 'cyclicFamily': (ASM, None),
 # A2Follow
 'Bits': (SC, None), 'KtWitness': (SC, None), 'KtCompressible': (SC, None),
 'image_preimage_exists': (SC, None), 'card_KtCompressible_le': (SC, None),
 'inverter_implies_compressible': (SC, None), 'uniform_inversion_bound': (SC, None),
 'inverter_gives_distinguisher_advantage': (SC, None),
 'BitCodec': (BA, None), 'ImplementsOnBits': (BA, None), 'implements_comp': (BA, None),
 'distinguisher_matches_bits': (BA, None),
 'PolyTimeComp': (TH, None), 'PolyTimeSelfEq': (TH, None),
 'distinguisher_is_polytime': (TH, None), 'full_prg_distinguisher_reduction': (TH, None),
 'finTM2_evalsToInTime_length_le': (TB, None), 'poly_comp_eval_bound': (TB, None),
 'id_smoke_test_comp': (TB, None), 'id_smoke_test_self_eq': (TB, None),
 'blinding_bijective': (BL, None), 'blinding_uniform': (BL, None),
 'curve_blinding_bijective': (BL, None), 'curve_blinding_uniform': (BL, None),
 'blindMap': (BL, None),
 'card_collisions_pair_le_one': (GG, None), 'BadSecrets': (GG, None), 'card_BadSecrets_le': (GG, None),
 'sqrt_query_bound': (GG, None), 'exp_query_bound': (GG, None),
 'GenericAlg': (SH, None), 'run': (SH, None), 'realRun': (SH, None), 'output': (SH, None),
 'linear_forms_agree_le_one': (SH, None), 'card_collisionSecrets_le': (SH, None),
 'prob_collision_le_sq': (SH, None), 'prob_dlog_success_le': (SH, None),
 'prob_dlog_success_le_sq': (SH, None),
 'withSecret': (SP, None), 'RandGenericAlg': (SP, None), 'tab': (SP, None), 'realTab': (SP, None), 'simTab': (SP, None),
 'play': (SP, None),
 'outcome': (SP, None), 'realGame': (SP, None), 'idealGame': (SP, None), 'Bad': (SP, None),
 'prob_collision_pmf_le': (SP, None), 'prob_collision_pmf_le_sq': (SP, None),
 'real_ideal_dist_le_bad': (SP, None), 'real_ideal_advantage_le': (SP, None), 'sqrt_le_of_rand_dlog_success_ge': (SP, None),
 'prob_rand_dlog_success_le_sq': (SP, None),
}
KW = r'(?:noncomputable\s+)?(?:private\s+)?(?:theorem|lemma|def|abbrev|structure|instance)'

def split_stmt(text):
    """cut a theorem at the first ':=' at parenthesis/bracket depth 0"""
    d = 0
    for i, ch in enumerate(text):
        if ch in '([{⟨': d += 1
        elif ch in ')]}⟩': d -= 1
        elif ch == ':' and text[i:i+2] == ':=' and d == 0:
            return text[:i]
    return None

def find_decl(src, fname, name):
    lines = (src / fname).read_text().split('\n')
    pat = re.compile(r'^' + KW + r'\s+' + re.escape(name) + r'(?=[\s(:{\[]|$)')
    for i, l in enumerate(lines):
        if pat.match(l):
            return lines, i
    raise SystemExit(f'declaration {name} not found in {fname}')

def qualified(lines, i, name):
    ns = []
    for l in lines[:i]:
        m = re.match(r'^namespace\s+(\S+)\s*$', l)
        if m: ns.append(m.group(1))
        m = re.match(r'^end\s+(\S+)\s*$', l)
        if m and ns and ns[-1] == m.group(1): ns.pop()
    return '.'.join(ns + [name])

def extract(src, name, fname, cut):
    lines, i = find_decl(src, fname, name)
    is_thm = re.match(r'^(theorem|lemma)\b', lines[i]) is not None
    if is_thm:
        buf = []
        for l in lines[i:]:
            buf.append(l)
            s = split_stmt('\n'.join(buf))
            if s is not None:
                return s.rstrip() + '\n'
        raise SystemExit(f'no statement end for {name}')
    buf = []
    for l in lines[i:]:
        if cut is not None and l.startswith(cut): break
        if l.strip() == '': break
        buf.append(l)
    return '\n'.join(buf).rstrip() + '\n'

def kind(src, name, fname):
    lines, i = find_decl(src, fname, name)
    return re.match(r'^(?:noncomputable\s+)?(?:private\s+)?(\w+)', lines[i]).group(1), qualified(lines, i, name)

if __name__ == '__main__':
    repo = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else 'repo')
    src = repo / 'EllipticCurve_y2_x3_x2_12'
    out = pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else pathlib.Path(__file__).parent / 'lean'
    out.mkdir(parents=True, exist_ok=True)
    for name, (f, cut) in SPEC.items():
        (out / (name.replace('.', '_') + '.txt')).write_text(extract(src, name, f, cut))
    print(f'wrote {len(SPEC)} excerpts to {out}')
