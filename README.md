# EllipticCurve_y2_x3_x2_12

[![Lean CI](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lean.yml) [![Kernel certificate](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/kernel-certificate.yml) [![Lake manifest](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lake-manifest.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lake-manifest.yml) [![Layout and headers](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/layout.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).


Verified point counts and classical torsion for the elliptic curve
\[ E : y^2 = x^3 + x^2 - 12. \]

## Verified facts

- Over \(\mathbb{F}_7\): 8 points (including the point at infinity).
- Over \(\mathbb{F}_{13}\): 16 points (including the point at infinity).
- Discriminant \(\Delta = -61440 = -2^{12}\cdot 3\cdot 5\). Good reduction at both primes.
- Rational torsion: \(E(\mathbb{Q})_{\mathrm{tors}} = \{\mathcal{O}, (2,0)\} \cong \mathbb{Z}/2\mathbb{Z}\).

These counts correct earlier incorrect figures of 10 and 19. The reduction homomorphism and formal-group arguments that would make the torsion conclusion fully formal in Lean remain unformalized.

## Reproduce

The toolchain and every dependency are pinned and committed: `lean-toolchain` is
`leanprover/lean4:v4.22.0`, and `lake-manifest.json` pins Mathlib to commit
`79e94a093aff4a60fb1b1f92d9681e407124c2ca` (tag `v4.22.0`). Do **not** run `lake update`; it would
move the pins. From a fresh clone:

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
git clone https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12.git
cd EllipticCurve_y2_x3_x2_12
lake exe cache get          # prebuilt Mathlib for the pinned commit
lake build                  # builds every module; must report no errors and no 'sorry'
lake env lean AxiomAudit.lean   # prints the axioms each audited theorem uses
```

Every audited theorem must report only `propext`, `Classical.choice` and `Quot.sound` (some use
fewer). CI runs exactly these steps (`.github/workflows/lean.yml`) and an independent
`kernel-certificate.yml` re-check.

## License

Apache License 2.0. Copyright (c) 2026 Benjamin Stanley Frohman.

## Status

Point enumeration and the order-2 torsion point are classical and verified by direct computation. No Lean term for the injective reduction map or the full rational torsion subgroup is present.

## Liu–Pass-style bridge (draft)

`EllipticCurve_y2_x3_x2_12/LiuPass/` proves, kernel-checked with standard axioms only, an
equivalence between one-wayness of the point generator `k ↦ k • Pₙ` on `E(𝔽_{pₙ})` and the
average-case hardness of computing the minimal generation index, for an abstract adversary class
closed under reduction mod `ord Pₙ`. It is a formal bridge, not the Liu–Pass theorem, and not a
resolution of P vs NP. See `docs/liu-pass-notes.md` for scope and caveats.

## Assumption (A2): stated, audited, and reduced (not proved)

`LiuPass/A2.lean` states assumption (A2) faithfully over polynomial-time Turing machines
(`A2_faithful`). **(A2) is not proved here and remains open.** What is kernel-checked:

- `A2_faithful_iff_core`: (A2) is equivalent to one statement, that no polynomial-time Turing
  machine inverts the point generator except with negligible probability. That statement is as
  strong as P ≠ NP, so proving it would settle P ≠ NP. It is **unsettled**.
- `A2_for_iff_oneWay_poly`: for each family, (A2) is exactly one-wayness against polynomial-time
  adversaries.
- The faithfulness audit (`LiuPass/A2Audit.lean`): the adversary class is non-empty, the success
  measure is a genuine probability, and (A2) is **false** for every family of bounded order
  (`not_A2_for_of_bounded`, `not_A2_for_seven`), so it cannot hold by a loophole.

This reduces (A2) to an open problem; it does not solve one.
