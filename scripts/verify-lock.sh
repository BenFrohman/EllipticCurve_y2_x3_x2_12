#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
# Truth Gate: static lock checks, full lake build with a whole-log scan, the Lean kernel audit
# (EllipticCurve_y2_x3_x2_12/TruthGateAudit.lean, which is also built as a library module), and a
# final TRUTH GATE VERDICT block. Every failure exits non-zero. Reports go to truth-gate-report/.
set -euo pipefail
cd "$(dirname "$0")/.."
OUT=truth-gate-report
mkdir -p "$OUT"
verdict() {
  {
    echo "TRUTH GATE VERDICT"
    echo "  result:    $1"
    echo "  commit:    $(git rev-parse HEAD)"
    echo "  toolchain: $(cat lean-toolchain)"
    echo "  paper:     $(python3 -c 'import json;l=json.load(open("TRUTH_GATE.lock"));print(l["paper_path"], l["paper_sha256"])')"
    echo "  detail:    $2"
  } | tee "$OUT/verdict.txt"
  if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
    { echo '```'; cat "$OUT/verdict.txt"; echo '```'; } >> "$GITHUB_STEP_SUMMARY"
  fi
}
if ! python3 scripts/truth_gate_check.py 2>&1 | tee "$OUT/static.txt"; then
  verdict FAIL "static lock checks failed (see static.txt)"; exit 1
fi
if ! lake build 2>&1 | tee "$OUT/build.log"; then
  verdict FAIL "lake build failed (see build.log)"; exit 1
fi
if grep -nE "declaration uses 'sorry'|error:" "$OUT/build.log"; then
  verdict FAIL "sorry or error in the full build log"; exit 1
fi
if ! lake env lean EllipticCurve_y2_x3_x2_12/TruthGateAudit.lean 2>&1 | tee "$OUT/audit.log"; then
  verdict FAIL "kernel audit failed (see audit.log)"; exit 1
fi
if grep -nE "TRUTH GATE FAIL|error:|declaration uses 'sorry'" "$OUT/audit.log"; then
  verdict FAIL "kernel audit reported a failure"; exit 1
fi
if ! grep -q "TRUTH GATE AUDIT PASS" "$OUT/audit.log"; then
  verdict FAIL "kernel audit printed no PASS line"; exit 1
fi
verdict PASS "static checks, lake build (0 sorry, 0 errors), kernel audit: $(grep -o 'TRUTH GATE AUDIT PASS.*' "$OUT/audit.log" | head -1)"
