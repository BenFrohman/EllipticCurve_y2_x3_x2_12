# EllipticCurve_y2_x3_x2_12

[![Lean CI](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lean.yml) [![Kernel certificate](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/kernel-certificate.yml) [![truth-gate](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/truth-gate.yml) [![Paper PDF](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/paper.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/paper.yml) [![Layout and headers](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/layout.yml) [![Lake manifest](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lake-manifest.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lake-manifest.yml)
[![Code: Apache-2.0](https://img.shields.io/badge/code-Apache%202.0-blue.svg)](LICENSE) [![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/) [![Lean 4.22.0](https://img.shields.io/badge/Lean-v4.22.0-purple.svg)](lean-toolchain) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

© 2026 Benjamin Stanley Frohman. Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718)
(ORCID 0009-0006-7068-3718), Independent Researcher, Texas, United States.

A Lean 4 / Mathlib formalization, kernel-checked with only the standard axioms `propext`,
`Classical.choice` and `Quot.sound` (no `sorry`, no `native_decide`, no added axioms), of the
paper [`paper/elliptic_curve_y2_x3_x2_12.tex`](paper/elliptic_curve_y2_x3_x2_12.tex) on the
elliptic curve

    E : y² = x³ + x² − 12      ([a₁, a₂, a₃, a₄, a₆] = [0, 1, 0, 0, −12]).

The whole paper is under the [Truth Gate](TRUTH_GATE.md): every theorem and proposition it states
is transcribed independently in Lean (`EllipticCurve_y2_x3_x2_12/Semantics.lean`) and proved
equivalent to the statements of the Lean theorems, and CI fails if the paper and the kernel drift.

## What is proved (kernel-checked)

| Paper | Statement | Lean |
|---|---|---|
| Thm 1 | Δ = −61440 = −2¹²·3·5; the model is singular mod p iff p ∈ {2, 3, 5} | `Torsion.discriminant_eq`, `Torsion.singular_reduction_iff` |
| Thm 2 | #E(𝔽₇) = 8, #E(𝔽₁₃) = 16 (exhaustive enumeration) | `point_count_F7`, `point_count_F13` |
| Thm 3 | T = (2,0) nonsingular, 2T = O; x = 2 the only rational root; every P with 2P = O is O or T | `Torsion.T2_facts`, `Torsion.cubic_rat_root_unique`, `Torsion.two_torsion` |
| Thm 4 | no P ∈ E(ℚ) with 2P = T; no point of order 4 | `Torsion.no_half_T2`, `Torsion.no_order_four` |
| Thm 5 | if E(ℚ)_tors injects into a group of order 8, then E(ℚ)_tors = {O, T} | `Torsion.torsion_of_injective_red` |
| Thm 6–7 | translation to y² = X(X²+7X+16); congruence obstructions for C₋₁, C₋₂, C₂ and C′₃ | `Rank.translate_model`, `Rank.phi_space_*`, `Rank.dual_phi_space_3_insoluble_mod64` |
| Thm 8 | rank 0 **given** the descent identity and Selmer orders as hypotheses | `Rank.rank_eq_zero_of_two_descent` |
| Thm 9 | Liu–Pass-style bridge: under (A1), one-way ⇔ (A2); mild version; any downward-closed notion | `LiuPass.liuPass_style_equivalence`, `…_mild`, `LiuPass.liuPass_curve_hard_iff` |
| Prop 10 | (A2) fails for all adversaries | `LiuPass.allAdv_curve_nonvacuous` |
| Prop 11 | (A1) holds for blind and for output-bounded adversaries | `LiuPass.blind_closed_reduce`, `LiuPass.bounded_closed_reduce` |
| Prop 12 | (A2) holds for blind adversaries on super-polynomial families, which exist | `LiuPass.minDescHard_blindAdv`, `LiuPass.superPoly_cyclicFamily` |

## What is NOT proved

* **(A2) for an efficient adversary class** (e.g. probabilistic polynomial time) is an open, named
  hypothesis of the bridge, never an axiom. Proving it would give a one-way function and hence
  P ≠ NP. The bridge is not the Liu–Pass theorem.
* The injectivity of reduction on torsion (a hypothesis of Thm 5), the minimality of the model, the
  passage from the congruences of Thm 7 to local insolubility, the descent identity and the Selmer
  orders (hypotheses of Thm 8), and the rank of E(ℚ). No unconditional rank statement is claimed.

## Reproducibility

Pinned: `lean-toolchain` = `leanprover/lean4:v4.22.0`; Mathlib `v4.22.0`
(rev `79e94a093aff4a60fb1b1f92d9681e407124c2ca`) in the committed `lake-manifest.json`.

```bash
# install elan (it reads lean-toolchain)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
git clone https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12.git && cd EllipticCurve_y2_x3_x2_12
lake exe cache get          # prebuilt Mathlib for the pinned revision
lake build                  # builds every module, including the Truth Gate audit
lake env lean AxiomAudit.lean   # #print axioms for every theorem
bash scripts/verify-lock.sh     # Truth Gate verdict (truth-gate-report/)
```

Do not run `lake update`: it would move the pinned manifest. CI (`.github/workflows/`): Lean CI
(build, source scan, axiom audit), Kernel certificate (full-log sorry scan, `collectAxioms` on every
theorem, `leanchecker` replay of every module, artifact `kernel-certificate`), truth-gate,
Paper PDF (artifact `paper-pdf` with SHA256SUMS), Layout and headers, Lake manifest.

## Citation

Benjamin Stanley Frohman, *Point Counts, Rational 2-Power Torsion and a Liu–Pass-Style Bridge for
the Curve y² = x³ + x² − 12*, Lean 4 formalization, 2026, https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12. See [CITATION.cff](CITATION.cff).

```bibtex
@software{frohman_ec_y2_x3_x2_12_2026,
  author  = {Frohman, Benjamin Stanley},
  title   = {Point Counts, Rational 2-Power Torsion and a Liu--Pass-Style Bridge for the Curve $y^2 = x^3 + x^2 - 12$ (Lean 4 formalization)},
  year    = {2026},
  url     = {https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12},
  note    = {ORCID 0009-0006-7068-3718}
}
```

## License

* Code (all Lean, scripts and workflows): [Apache License 2.0](LICENSE).
* Paper (`paper/`) and documentation: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

© 2026 Benjamin Stanley Frohman. See [NOTICE](NOTICE) (please retain it and cite the author) and
[SECURITY.md](SECURITY.md).
