#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Released under Apache 2.0 license.
"""Regenerate a2-followup-truth-gate.lock.json."""
import hashlib, json, re, sys

SEM_PATH = "EllipticCurve_y2_x3_x2_12/A2FollowupSemantics.lean"
PAPER = "paper/a2-followup.tex"
NS = "EllipticCurve_y2_x3_x2_12"
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()

def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"

region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
entries = json.load(open("scripts/a2-followup-lock-entries.json", encoding="utf-8"))
lock = {
    "schema": 2,
    "repo": "BenFrohman/EllipticCurve_y2_x3_x2_12",
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "lockRecord": {
        "status": "LOCKED",
        "standingRule20261215": "STANDING RULE (author, 2026-12-15 4:44 PM CT): no paper waits on the author to publish; once the paper is verified to match the repository's proven Lean statements, the lock entries are recorded LOCKED under this rule.",
        "note": "The kernel certifies equivalence of repository theorems to independently transcribed "
                "statements of paper/a2-followup.tex. It does not prove A2_faithful or P != NP.",
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read()),
              "section": "The full chain (see each entry's @section)"},
    "openHypothesis": "A2_faithful / Paper.open_hypothesis is open; PneNP is not proved",
    "transcriptionRegionSha256": sha(region.encode()),
    "entries": [],
}
for e in entries:
    i, n = e["id"], e["name"]
    lock["entries"].append({
        "id": i, "leanTheorem": e.get("lean", NS + ".A2Follow." + n),
        "publicTheorem": NS + ".A2FollowupSemantics.%s_locked" % n,
        "quotes": e["quotes"],
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", n + "_locked").encode()),
        "lockStatus": e.get("lockStatus", "LOCKED"),
    })
json.dump(lock, open("a2-followup-truth-gate.lock.json", "w"), indent=2, ensure_ascii=False)
open("a2-followup-truth-gate.lock.json", "a").write("\n")
print("wrote a2-followup-truth-gate.lock.json with %d entries" % len(lock["entries"]))
