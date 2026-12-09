# Security and integrity policy

© 2026 Benjamin Stanley Frohman. Licensed under CC BY 4.0.

This repository is a mathematical formalization. Its "security" is the integrity of its claims:
a green check must mean that the Lean kernel accepted exactly the statements the paper makes,
with only the standard axioms.

## What to report

* any way to make a CI check (Lean CI, Kernel certificate, truth-gate, Layout and headers, Lake
  manifest, Paper PDF) pass while a proof contains `sorry`, `admit`, `native_decide`, an added
  `axiom`, or a non-standard axiom in `#print axioms`;
* a mismatch between the paper and the Lean statements, or a `paper_claim` in
  `EllipticCurve_y2_x3_x2_12/Semantics.lean` that misreads the paper's English;
* a weakness in the Truth Gate checks (`scripts/truth_gate_check.py`, `scripts/verify-lock.sh`,
  `EllipticCurve_y2_x3_x2_12/TruthGateAudit.lean`);
* a compromised dependency (Lean toolchain, Mathlib revision, GitHub Actions) or a tampered
  `lake-manifest.json`.

## How to report

Open a private security advisory on GitHub (Security → Report a vulnerability) or contact the
author through https://orcid.org/0009-0006-7068-3718. Please do not open a public issue for an
exploitable CI bypass until it is fixed.

## Supported versions

Only the `main` branch. Every claim is tied to a commit SHA, the pinned toolchain
(`leanprover/lean4:v4.22.0`, Mathlib `v4.22.0`) and the CI run that certified it.
