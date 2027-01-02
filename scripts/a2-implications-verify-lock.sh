#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. Released under Apache 2.0 license.
# Truth Gate for the conditional implication A2_implies_P_ne_NP
# (Hyp_DL_verifier_in_NP -> Hyp_NP_witness_finder -> HardCurveGenerator -> PneNP).
# Red on a failed lake build, a missing or aliased semantics lock, an rfl correspondence,
# sorry/admit/native_decide, nonstandard axioms, a statement/paper hash mismatch, a missing
# explicit hypothesis on either side, or any unconditional proof of A2_faithful or PneNP.
set -uo pipefail
cd "$(dirname "$0")/.."
REQUIRE_LOCKED=0
for a in "$@"; do [ "$a" = "--require-locked" ] && REQUIRE_LOCKED=1; done
export REQUIRE_LOCKED
reject() { echo "IMPLICATIONS TRUTH GATE: REJECT $1"; exit 1; }
stage() { echo "== $1"; }
LOCK=a2-implications-truth-gate.lock.json; SEM=EllipticCurve_y2_x3_x2_12/A2ImplicationsSemantics.lean
[ -f "$LOCK" ] || reject missing-lock
[ -f "$SEM" ] || reject missing-semantics

stage "static checks"
python3 - "$LOCK" "$SEM" <<'PY' || exit 1
import glob, hashlib, json, os, re, sys
lock = json.load(open(sys.argv[1], encoding="utf-8")); sem = open(sys.argv[2], encoding="utf-8").read()
def die(m): print("IMPLICATIONS TRUTH GATE: REJECT " + m); sys.exit(1)
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
flat = lambda s: re.sub(r"\s+", " ", s).strip()
NS = "EllipticCurve_y2_x3_x2_12"
def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m: die("missing-%s-%s" % (kind, name))
    return m.group(1).rstrip() + "\n"
rm = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S)
if not rm: die("missing-paper-transcription-region")
region = rm.group(1)
code = re.sub(r"/-.*?-/", "", region, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)
for bad in [r"formal_claim", r"LiuPass", r"curveFamily", r"CurveInstance", r"GenFamily", r"advInput",
            r"\bSamplable\b", r"\bA2_for\b", r"\bA2_faithful\b", r"HardCurveGenerator",
            r"Hyp_DL_verifier_in_NP", r"Hyp_NP_witness_finder", r"\bpairBits\b", r"\bInP\b", r"\bInNP\b",
            r"\bPeqNP\b", r"\bPneNP\b", r"finEncodingListBool", r"intended_correspondence", r"_locked",
            r"\btoRepo\b", r"\bofRepo\b", r"\bsorry\b", r"\badmit\b", r"native_decide", r"\baxiom\b"]:
    if re.search(bad, code): die("alias: paper transcription mentions %s" % bad)
if sha(region) != lock["transcriptionRegionSha256"]: die("hash-transcription-region")
paper = lock["paper"]
pbytes = open(paper["path"], "rb").read()
if hashlib.sha256(pbytes).hexdigest() != paper["sha256"]: die("paper-sha256-mismatch")
tex = pbytes.decode("utf-8")
ids = set()
for e in lock["entries"]:
    i, n = e["id"], e["leanTheorem"].split(".")[-1]
    if i in ids: die("duplicate-id-" + i)
    ids.add(i)
    pc, fc = block("def", "paper_claim_" + i), block("def", "formal_claim_" + i)
    ic, tl = block("theorem", "intended_correspondence_" + i), block("theorem", n + "_locked")
    if not re.search(r"theorem intended_correspondence_%s\s*:\s*formal_claim_%s\s*↔\s*paper_claim_%s\s*:=" % (i, i, i), ic):
        die("correspondence-type-" + i)
    body = ic.split(":=", 1)[1]
    if re.search(r"\bIff\.rfl\b|^\s*rfl\s*$|by\s+rfl\b|by\s+exact\s+rfl\b|\bIff\.of_eq\b|⟨id, id⟩|Iff\.intro id id", body, re.M):
        die("rfl-correspondence-" + i)
    if "constructor" not in body: die("correspondence-not-two-directional-" + i)
    if not re.search(r"\(intended_correspondence_%s\)\.mp\s+@?%s(?![\w.'])" % (i, re.escape(e["leanTheorem"])), tl):
        die("public-theorem-not-via-mp-" + i)
    if re.search(r"formal_claim", pc): die("alias-paper-claim-mentions-formal-" + i)
    if flat(pc.split(":=", 1)[1]) == flat(fc.split(":=", 1)[1]): die("paper-claim-equals-formal-claim-" + i)
    # all three hypotheses stay explicit on both sides, and the conclusion is P != NP
    pcb, fcb = pc.split(":=", 1)[1], fc.split(":=", 1)[1]
    for need in e["paperSideHypotheses"]:
        if need not in pcb: die("paper-claim-missing-hypothesis-%s-%s" % (i, need))
    for need in e["formalSideHypotheses"]:
        if need not in fcb: die("formal-claim-missing-hypothesis-%s-%s" % (i, need))
    if pcb.count("→") != 3 or fcb.count("→") != 3: die("claim-not-three-hypotheses-" + i)
    if sha(pc) != e["paperClaimSha256"]: die("hash-paperClaim-" + i)
    if sha(fc) != e["formalClaimSha256"]: die("hash-formalClaim-" + i)
    if sha(ic) != e["correspondenceSha256"]: die("hash-correspondence-" + i)
    if sha(tl) != e["publicTheoremSha256"]: die("hash-publicTheorem-" + i)
    docm = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    if not docm: die("missing-provenance-doc-" + i)
    doc = docm.group(1)
    if "@paper: " + paper["path"] not in doc: die("provenance-paper-" + i)
    if "@sha256: " + paper["sha256"] not in doc: die("provenance-sha-" + i)
    if not e["quotes"]: die("no-quote-" + i)
    for q in e["quotes"]:
        if '@quote: "%s"' % q not in doc: die("quote-not-in-semantics-%s: %s" % (i, q))
        if q not in tex: die("quote-not-in-paper-%s: %s" % (i, q))
lean_files = sorted(glob.glob(NS + "/**/*.lean", recursive=True)) + [NS + ".lean"]
allsrc = "\n".join(open(f, encoding="utf-8").read() for f in lean_files)
if re.search(r"^\s*(theorem|lemma)\s+\S+[^:]*:\s*A2_faithful\s*(:=|where|$)", allsrc, re.M):
    die("A2_faithful-is-proved")
if re.search(r"^\s*(theorem|lemma)\s+\S+[^:]*:\s*(PneNP|HardCurveGenerator)\s*(:=|where|$)", allsrc, re.M):
    die("PneNP-or-HardCurveGenerator-is-proved-unconditionally")
print("static checks: PASS (%d entries)" % len(lock["entries"]))
_unlocked = lambda e: e.get("lockStatus", "LOCKED") != "LOCKED"
_appr = [e["id"] for e in lock["entries"] if not _unlocked(e)]
_unlocked_ids = [e["id"] for e in lock["entries"] if _unlocked(e)]
print("per-entry lock: %d LOCKED (%s); %d NOT LOCKED (%s)" % (len(_appr), ", ".join(_appr) or "-", len(_unlocked_ids), ", ".join(_unlocked_ids) or "-"))
if os.environ.get("REQUIRE_LOCKED") == "1":
    if _unlocked_ids: die("require-locked: entries not LOCKED: " + ", ".join(_unlocked_ids))
    if lock["lockRecord"].get("status") != "LOCKED": die("require-locked: lock-level status is not LOCKED")
    print("require-locked: PASS (every entry is LOCKED)")
PY

stage "scan: sorry / admit / native_decide / axiom"
python3 - <<'PY' || reject forbidden-token
import re, subprocess, sys
def strip(s):
    out = []; i = 0; d = 0
    while i < len(s):
        if s.startswith('/-', i): d += 1; i += 2; continue
        if d and s.startswith('-/', i): d -= 1; i += 2; continue
        if d: out.append('\n' if s[i] == '\n' else ' '); i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; continue
        if s[i] == '"':
            j = i + 1
            while j < len(s) and s[j] != '"': j += 2 if s[j] == '\\' else 1
            out.append('""'); i = j + 1; continue
        out.append(s[i]); i += 1
    return ''.join(out)
files = subprocess.check_output(['git', 'ls-files', '*.lean']).decode().split()
bad = []
for f in files:
    for n, l in enumerate(strip(open(f, encoding='utf-8').read()).split('\n'), 1):
        if re.search(r'\b(sorry|admit|native_decide|unsafe|opaque|implemented_by)\b', l) or \
           re.match(r'\s*(@\[[^\]]*\]\s*)?(private\s+|protected\s+|noncomputable\s+)*axiom\s', l):
            bad.append("%s:%d: %s" % (f, n, l.strip()))
print("scanned %d tracked .lean files" % len(files))
print("\n".join(bad))
sys.exit(1 if bad else 0)
PY
echo "ok: none found"

stage "lake build"
lake build 2>&1 | tee /tmp/a2_implications_lake_build.log
[ "${PIPESTATUS[0]}" -eq 0 ] || reject lake-build-failed
if grep -Eq "declaration uses 'sorry'|error:" /tmp/a2_implications_lake_build.log; then reject lake-build-reported-error-or-sorry; fi

stage "axiom audit"
lake env lean EllipticCurve_y2_x3_x2_12/A2ImplicationsTruthGateAudit.lean > /tmp/a2_implications_axioms.txt 2>&1 || { cat /tmp/a2_implications_axioms.txt; reject axiom-audit-failed; }
python3 - /tmp/a2_implications_axioms.txt "$LOCK" <<'PY' || reject nonstandard-axioms
import json, re, sys
text = open(sys.argv[1], encoding="utf-8").read()
lock = json.load(open(sys.argv[2], encoding="utf-8"))
ok = re.compile(r"depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*)?\]$|does not depend on any axioms$")
lines = []
for l in text.splitlines():
    if lines and l[:1].isspace(): lines[-1] += " " + l.strip()
    else: lines.append(l)
lines = [l for l in lines if l.strip()]
bad = [l for l in lines if not ok.search(l)]
names = {e["publicTheorem"] for e in lock["entries"]} | {e["leanTheorem"] for e in lock["entries"]}
names |= {"EllipticCurve_y2_x3_x2_12.A2ImplicationsSemantics.intended_correspondence_" + e["id"] for e in lock["entries"]}
seen = {m.group(1) for l in lines for m in [re.match(r"'([^']+)' ", l)] if m}
print(f"axiom audit: {len(lines)} reports, {len(bad)} not a standard-axiom report")
for b in bad: print("BAD:", b)
if "sorryAx" in text: print("sorryAx present"); sys.exit(1)
if names - seen: print("missing reports for:", sorted(names - seen)); sys.exit(1)
sys.exit(1 if bad else 0)
PY
cat /tmp/a2_implications_axioms.txt
echo "IMPLICATIONS TRUTH GATE PASS at $(git rev-parse HEAD 2>/dev/null || echo unknown)"
