#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Truth Gate static checks (no Lean needed). Reads TRUTH_GATE.lock and FAILS, naming each problem,
unless all of these hold:
  * the paper file exists and its sha256 equals the lock, the PAPER_SHA256 line of Semantics.lean
    and the sha256 recorded in TRUTH_GATE.md; PAPER_PATH and PAPER_SECTION are present;
  * there is at least one PAPER_QUOTE block, and every quote occurs verbatim in the paper and in
    TRUTH_GATE.md;
  * whole-paper coverage: every theorem, proposition, lemma and corollary environment of the paper,
    and its "Scope of claims" paragraph, is one of the quotes;
  * the text between the TRUTH-GATE LOCK markers hashes to lock_region_sha256;
  * the body of paper_claim does not mention formal_claim, and intended_correspondence is not
    proved by Iff.rfl or rfl alone;
  * every main theorem of the lock is listed in TruthGateAudit.lean;
  * lean-toolchain equals the toolchain recorded in the lock;
  * no tracked .lean file contains sorry, admit, native_decide or an axiom declaration
    (comments and string literals ignored)."""
import hashlib, json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
fails = []

def fail(msg):
    fails.append(msg)
    print("FAIL: " + msg)

def ok(msg):
    print("ok:   " + msg)

lock = json.load(open("TRUTH_GATE.lock", encoding="utf-8"))
sem_path = lock["semantics_file"]
audit_path = lock["audit_file"]
paper_path = lock["paper_path"]
sem = open(sem_path, encoding="utf-8").read()
audit = open(audit_path, encoding="utf-8").read()
md = open("TRUTH_GATE.md", encoding="utf-8").read()

# paper hash
if not os.path.isfile(paper_path):
    fail(f"paper {paper_path} missing")
    paper_bytes = b""
else:
    paper_bytes = open(paper_path, "rb").read()
paper = paper_bytes.decode("utf-8")
sha = hashlib.sha256(paper_bytes).hexdigest()
if sha == lock["paper_sha256"]:
    ok(f"paper sha256 {sha} matches TRUTH_GATE.lock")
else:
    fail(f"paper sha256 {sha} != lock {lock['paper_sha256']}")
for key, want in [("PAPER_PATH", paper_path), ("PAPER_SHA256", sha)]:
    m = re.search(rf"^{key}: (\S+)\s*$", sem, re.M)
    if not m:
        fail(f"{sem_path} has no {key} line")
    elif m.group(1) != want:
        fail(f"{sem_path} {key} is {m.group(1)}, expected {want}")
    else:
        ok(f"{sem_path} {key} = {want}")
if not re.search(r"^PAPER_SECTION: \S.*$", sem, re.M):
    fail(f"{sem_path} has no PAPER_SECTION line")
for want in [paper_path, sha]:
    if want in md:
        ok(f"TRUTH_GATE.md records {want}")
    else:
        fail(f"TRUTH_GATE.md does not record {want}")

# quotes
quotes = re.findall(r"PAPER_QUOTE_BEGIN\n(.*?)\nPAPER_QUOTE_END", sem, re.S)
if not quotes:
    fail("no PAPER_QUOTE blocks in " + sem_path)
for i, q in enumerate(quotes, 1):
    if q not in paper:
        fail(f"quote {i} does not occur verbatim in the paper: {q[:80]!r}")
    if q not in md:
        fail(f"quote {i} is not recorded in TRUTH_GATE.md: {q[:80]!r}")
ok(f"{len(quotes)} quotes checked against the paper and TRUTH_GATE.md")

# whole-paper coverage
envs = [m.group(0) for m in re.finditer(
    r"\\begin\{(theorem|proposition|lemma|corollary)\}.*?\\end\{\1\}", paper, re.S)]
uncovered = [e for e in envs if not any(e in q for q in quotes)]
for e in uncovered:
    fail("paper result not covered by the lock: " + e[:100].replace("\n", " "))
scope = re.search(r"\\paragraph\{Scope of claims\.\}.*?\n", paper)
if not scope:
    fail("paper has no 'Scope of claims' paragraph")
elif not any(scope.group(0).rstrip("\n") in q for q in quotes):
    fail("the 'Scope of claims' paragraph is not quoted in the lock")
if not envs:
    fail("paper has no theorem environments (vacuous coverage)")
ok(f"coverage: {len(envs)} theorem/proposition environments, {len(envs) - len(uncovered)} quoted")

# lock region
m = re.search(r"^-- TRUTH-GATE LOCK BEGIN\n(.*?)^-- TRUTH-GATE LOCK END\n", sem, re.S | re.M)
if not m:
    fail("lock markers missing in " + sem_path)
    region = ""
else:
    region = m.group(1)
    h = hashlib.sha256(region.encode("utf-8")).hexdigest()
    if h == lock["lock_region_sha256"]:
        ok(f"lock region sha256 {h} matches")
    else:
        fail(f"lock region sha256 {h} != lock {lock['lock_region_sha256']}")

# no alias, no rfl correspondence
pc = re.search(r"^def paper_claim : Prop :=\n(.*?)^/--", region, re.S | re.M)
if not pc:
    fail("def paper_claim not found inside the lock region")
elif "formal_claim" in pc.group(1):
    fail("paper_claim mentions formal_claim (alias)")
else:
    ok("paper_claim does not mention formal_claim")
ic = re.search(r"^theorem intended_correspondence : formal_claim ↔ paper_claim :=(.*)", region,
               re.S | re.M)
if not ic:
    fail("theorem intended_correspondence : formal_claim ↔ paper_claim not found in the lock region")
else:
    body = " ".join(ic.group(1).split())
    trivial = {"Iff.rfl", "rfl", "by rfl", "by exact Iff.rfl", "by exact rfl", "⟨id, id⟩",
               "by unfold formal_claim paper_claim; rfl", "by unfold formal_claim paper_claim; exact Iff.rfl"}
    if body in trivial or len(body) < 40:
        fail("intended_correspondence is proved by a trivial term: " + body)
    else:
        ok(f"intended_correspondence has a {len(body)}-character proof")

# mains listed in the audit
for name in lock["main_theorems"]:
    short = name.split("EllipticCurve_y2_x3_x2_12.", 1)[-1]
    if f"pre ++ `{short}" in audit:
        ok(f"audit lists main theorem {name}")
    else:
        fail(f"main theorem {name} is not listed in {audit_path}")

# toolchain
tc = open("lean-toolchain", encoding="utf-8").read().strip()
if tc == lock["toolchain"]:
    ok(f"toolchain {tc}")
else:
    fail(f"lean-toolchain {tc} != lock toolchain {lock['toolchain']}")

# forbidden tokens
def strip(s):
    out = []; i = 0; d = 0
    while i < len(s):
        if s.startswith("/-", i): d += 1; i += 2; continue
        if d and s.startswith("-/", i): d -= 1; i += 2; continue
        if d: out.append("\n" if s[i] == "\n" else " "); i += 1; continue
        if s.startswith("--", i):
            j = s.find("\n", i); i = len(s) if j < 0 else j; continue
        if s[i] == '"':
            j = i + 1
            while j < len(s) and s[j] != '"': j += 2 if s[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(s[i]); i += 1
    return "".join(out)
files = subprocess.check_output(["git", "ls-files", "*.lean"]).decode().split()
hits = 0
for f in files:
    for n, l in enumerate(strip(open(f, encoding="utf-8").read()).split("\n"), 1):
        if re.search(r"\b(sorry|admit|native_decide)\b", l) or \
           re.match(r"\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable)\s+)*axiom\s", l):
            fail(f"forbidden token {f}:{n}: {l.strip()}"); hits += 1
if not files:
    fail("no tracked .lean files (vacuous scan)")
ok(f"forbidden-token scan of {len(files)} tracked .lean files: {hits} hits")

if fails:
    print(f"TRUTH GATE STATIC: FAIL ({len(fails)} problems)")
    sys.exit(1)
print("TRUTH GATE STATIC: PASS")
