# EllipticCurve_y2_x3_x2_12

[![Lake manifest](https://github.com/BenFrohman/./actions/workflows/lake-manifest.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/lake-manifest.yml) [![Layout and headers](https://github.com/BenFrohman/./actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/layout.yml) [![Lean CI](https://github.com/BenFrohman/./actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/lean.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).


Verified point counts and classical torsion for the elliptic curve
\[ E : y^2 = x^3 + x^2 - 12. \]

## Verified facts

- Over \(\mathbb{F}_7\): 8 points (including the point at infinity).
- Over \(\mathbb{F}_{13}\): 16 points (including the point at infinity).
- Discriminant \(\Delta = -61440 = -2^{12}\cdot 3\cdot 5\). Good reduction at both primes.
- Rational torsion: \(E(\mathbb{Q})_{\mathrm{tors}} = \{\mathcal{O}, (2,0)\} \cong \mathbb{Z}/2\mathbb{Z}\).

These counts correct earlier incorrect figures of 10 and 19. The reduction homomorphism and formal-group arguments that would make the torsion conclusion fully formal in Lean remain unformalized.

## Toolchain

Standard stack: elan + Lake + Lean 4.22.0 + Mathlib v4.22.0.

```bash
elan override set leanprover/lean4:v4.22.0
lake update
lake exe cache get
lake build
```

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
