#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Released under Apache 2.0 license.
"""Fail unless every tracked .lean file is either a library module (built via the lakefile
globs and imported by the root file) or AxiomAudit.lean (compiled in CI). No skip list."""
import re, subprocess, sys
root = 'EllipticCurve_y2_x3_x2_12'
files = subprocess.check_output(['git', 'ls-files', '*.lean']).decode().split()
imports = set(re.findall(r'^import\s+(\S+)', open(root + '.lean').read(), re.M))
bad = []
for f in files:
    if f in (root + '.lean', 'AxiomAudit.lean'):
        continue
    if not f.startswith(root + '/'):
        bad.append(f"{f}: outside the library directory"); continue
    mod = f[:-5].replace('/', '.')
    if mod not in imports:
        bad.append(f"{f}: not imported by {root}.lean")
print(f"{len(files)} tracked .lean files")
print("\n".join(bad) if bad else "OK: every .lean file is built")
sys.exit(1 if bad else 0)
