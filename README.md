# EllipticCurve_y2_x3_x2_12

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25012252.svg)](https://doi.org/10.5281/zenodo.25012252)

[![Lean CI](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lean.yml) [![Kernel certificate](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/kernel-certificate.yml) [![truth-gate](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/truth-gate.yml) [![Paper PDF](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/paper.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/paper.yml) [![Layout and headers](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/layout.yml) [![Lake manifest](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lake-manifest.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/lake-manifest.yml) [![A2 Truth Gate](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/a2-truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12/actions/workflows/a2-truth-gate.yml)
[![Code: Apache-2.0](https://img.shields.io/badge/code-Apache%202.0-blue.svg)](LICENSE) [![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/) [![Lean 4.22.0](https://img.shields.io/badge/Lean-v4.22.0-purple.svg)](lean-toolchain) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25373397.svg)](https://doi.org/10.5281/zenodo.25373397)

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

* **Conjecture A2** ((A2) for an efficient adversary class) is an open, named conjecture of the bridge, never an
  axiom. For the specific family of this repository it says exactly that `k ↦ k • Pₙ` on
  `E(𝔽_{pₙ})` is one-way against deterministic uniform polynomial-time adversaries (see the
  section on (A2) below). The implication (A2) ⇒ P ≠ NP is formalized on `main` only as the
  **conditional** theorem `A2_implies_P_ne_NP` (`A2Follow/Implications.lean`):
  `Hyp_DL_verifier_in_NP → Hyp_NP_witness_finder → HardCurveGenerator → PneNP`, under three
  explicit, unproved hypotheses: `HardCurveGenerator` (= `LiuPass.A2_faithful`, Conjecture A2),
  `Hyp_DL_verifier_in_NP` and `Hyp_NP_witness_finder`. The paper's Section 5 sketch
  (`paper/a2-formalization.tex`) is the informal source. Neither Conjecture A2 nor P ≠ NP is
  proved unconditionally. The bridge is not the Liu–Pass theorem.
* The injectivity of reduction on torsion (a hypothesis of Thm 5), the minimality of the model, the
  passage from the congruences of Thm 7 to local insolubility, the descent identity and the Selmer
  orders (hypotheses of Thm 8), and the rank of E(ℚ). No unconditional rank statement is claimed.

## Conjecture A2: stated, audited, and reduced (not proved)

`LiuPass/A2.lean` states Conjecture A2 (formerly labeled assumption (A2)) of this repository's framework as a plain `Prop`, not an axiom, over deterministic,
uniform polynomial-time Turing machines in Mathlib's model (`FinTM2`, `TM2ComputableInPolyTime`).
Conjecture (A2) is an open hypothesis in this framework. Precisely, (A2) for a family of base points says that
the point generator `k ↦ k • Pₙ` on `E(𝔽_{pₙ})` is one-way against those adversaries. It is a
statement about this specific family and adversary class, not the existence of one-way functions
in general.

What is kernel-checked (the ten core theorems below, plus 25 more in the follow-up modules described in the next section; all 35 have their own Truth Gate lock, and the 5 `ShoupGGM` and 6 `ShoupPMF` entries are LOCKED, recorded under the author's standing rule of 2026-12-15 (4:44 PM CT); paper `paper/a2-formalization.tex`, built by CI as the artifact `a2-paper-pdf`):

- `A2_for_iff_oneWay_poly`, `A2_for_iff_oneWay`: for each family, (A2) is exactly one-wayness
  against polynomial-time adversaries.
- `A2_faithful_iff_core`, `oneWay_of_A2_faithful`: (A2) for some polynomial-time samplable
  family is equivalent to one explicit lower bound against every polynomial-time Turing machine.
- The faithfulness audit (`zero_mem_polyClass`, `polyClass_nonempty`, `descSucc_zero`,
  `A2_for_negligible_inv_ord`, `not_A2_for_of_bounded`, `not_A2_for_seven`): the adversary class
  is non-empty, the success measure is a genuine probability, and (A2) is **false** for every
  family of bounded order, so it cannot hold through a loophole.

The implication "(A2) ⇒ P ≠ NP" (paper, section "One-way functions and P versus NP", an informal
sketch there) is formalized here only **conditionally**, as `A2_implies_P_ne_NP`
(`A2Follow/Implications.lean`): `Hyp_DL_verifier_in_NP → Hyp_NP_witness_finder →
HardCurveGenerator → PneNP`. Its three hypotheses, `HardCurveGenerator` (= `A2_faithful`,
Conjecture A2), `Hyp_DL_verifier_in_NP` and `Hyp_NP_witness_finder`, are explicit named `Prop`s
and are **not** proved. Nothing in this repository proves (A2), P ≠ NP, or the existence of
one-way functions.

## A2 follow-up modules (`EllipticCurve_y2_x3_x2_12/A2Follow/`)

What these files prove, and what they do **not**:

* `SanityChecks`: counting facts only (witness existence, pigeonhole bound on K^t-style compressible strings, uniform-input inversion bound `2^n/2^m`, counting form of inverter ⇒ distinguisher). Information-theoretic, not computational hardness.
* `BitAdequacy`: `BitCodec` / `ImplementsOnBits`, linking `Fin (2^n)` maps to `List Bool` tape functions.
* `TM2Bounds`: TM2 stack-growth bound, polynomial arithmetic of a composition, and two smoke tests (`id ∘ id`; a real machine for `w ↦ decide (id w = w)`). The composed machine itself is **not** constructed.
* `TM2Hyp`: `PolyTimeComp` and `PolyTimeSelfEq` are **named `Prop` hypotheses, not proved** (Mathlib has `TM2ComputableInPolyTime.comp` only as `proof_wanted`). `distinguisher_is_polytime` and `full_prg_distinguisher_reduction` are therefore conditional on them.
* `Blinding`: random self-reducibility on the cyclic subgroup `⟨P⟩` (bijectivity / unique blinding scalar), including the curve instantiation. Efficiency of the blinding wrapper is not formalized.
* `GGMCounting`: linear-trace collision counting and arithmetic corollaries only; **not** the adaptive generic-group model.
* `ShoupGGM`: Shoup's generic-group bound for discrete logarithms in Maurer's handle model. A deterministic generic algorithm that makes `q` adaptive queries (each appends `a·Tᵢ + b·Tⱼ` to a hidden table over `ZMod p` and reveals the equality pattern) outputs a uniform secret `x` with probability at most `((q+2).choose 2 + 1)/p ≤ (q+2)²/(2p)` (`prob_dlog_success_le`, `prob_dlog_success_le_sq`), together with the collision lemmas (a)–(c) (`linear_forms_agree_le_one`, `card_collisionSecrets_le`, `prob_collision_le_sq`). This bounds **generic** algorithms only: it says nothing about algorithms that read point coordinates on the curve, does not prove (A2) or any concrete discrete-log hardness, and says nothing about P vs NP. Randomized generic algorithms are covered by `ShoupPMF` below. Truth Gate lock entries `shoupa`–`shoupdsq` are **LOCKED** (recorded under the author's standing rule of 2026-12-15 (4:44 PM CT)).
* `ShoupPMF`: the same bound for **randomized, adaptive** generic algorithms, with all randomness in Mathlib's `PMF` monad. For any distribution of transcripts (finite sets of at most `q+2` linear forms) independent of a uniform secret, the collision probability is at most `(q+2).choose 2/p ≤ (q+2)²/(2p)` (`prob_collision_pmf_le`, `prob_collision_pmf_le_sq`). The real game (oracle on `1, x`) and the ideal game (oracle on formal linear forms, independent of `x`) are run step by step in the `PMF` monad; `play_eq_of_good` proves by induction over the steps that they give the same probability to every history without a collision, so for every event `E` the two games differ by at most `Pr[collision]` (`real_ideal_dist_le_bad`) and by at most `(q+2)²/(2p)` (`real_ideal_advantage_le`), and the success probability is at most `(q+2)²/(2p)` (`prob_rand_dlog_success_le_sq`). The oracle reveals the equality pattern; Shoup's random labels are not modelled. Generic algorithms only: nothing about (A2), concrete curves, or P vs NP. Lock entries `shouppmf`, `shouppmfsq`, `shoupdist`, `shoupadv`, `shouprsq` and the square-root-barrier corollary `shoupsqrt` (`sqrt_le_of_rand_dlog_success_ge`: success `ε ≥ 0` forces `√(2pε) ≤ q + 2`) are **LOCKED** (recorded under the author's standing rule of 2026-12-15 (4:44 PM CT)).

* `Implications`: the **conditional** implication `A2_implies_P_ne_NP`, of type `Hyp_DL_verifier_in_NP → Hyp_NP_witness_finder → HardCurveGenerator → PneNP`, with all three hypotheses explicit and unproved. It is locked by the Truth Gate entry `a2pnp` (`EllipticCurve_y2_x3_x2_12/A2ImplicationsSemantics.lean`, `a2-implications-truth-gate.lock.json`, `scripts/a2-implications-verify-lock.sh`).

(A2) is Conjecture A2, an open `Prop` in Lean (not an axiom); nothing here proves A2 or P ≠ NP, and A2 ⇒ P ≠ NP is proved only conditionally, under the three explicit hypotheses above. Axiom output for every declaration is produced by CI (`AxiomAudit.lean`).

## Truth Gate for (A2)

`a2-truth-gate.lock.json`, `EllipticCurve_y2_x3_x2_12/A2Semantics.lean` and
`scripts/a2-verify-lock.sh` lock one entry per theorem above against the paper text, with the
paper's sha256 pinned. See `A2_TRUTH_GATE.md`. `A2_faithful` appears there only as a stated open
hypothesis.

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
bash scripts/a2-verify-lock.sh  # Truth Gate for the (A2) paper
```

Do not run `lake update`: it would move the pinned manifest. CI (`.github/workflows/`): Lean CI
(build, source scan, axiom audit), Kernel certificate (full-log sorry scan, `collectAxioms` on every
theorem, `leanchecker` replay of every module, artifact `kernel-certificate`), truth-gate,
Paper PDF (artifact `paper-pdf` with SHA256SUMS), Layout and headers, Lake manifest.

## Citation

Benjamin Stanley Frohman, *Point Counts, Rational 2-Power Torsion and a Liu–Pass-Style Bridge for
the Curve y² = x³ + x² − 12*, Lean 4 formalization, version 1.1.2, 18 December 2026, DOI [10.5281/zenodo.25373397](https://doi.org/10.5281/zenodo.25373397) (concept DOI [10.5281/zenodo.25012252](https://doi.org/10.5281/zenodo.25012252), which resolves to the newest version); repository https://github.com/BenFrohman/EllipticCurve_y2_x3_x2_12. See [CITATION.cff](CITATION.cff).

```bibtex
@software{frohman_ec_y2_x3_x2_12_2026,
  author  = {Frohman, Benjamin Stanley},
  title   = {Point Counts, Rational 2-Power Torsion and a Liu--Pass-Style Bridge for the Curve $y^2 = x^3 + x^2 - 12$ (Lean 4 formalization)},
  year    = {2026},
  url     = {https://doi.org/10.5281/zenodo.25373397},
  doi     = {10.5281/zenodo.25373397},
  note    = {Version 1.1.2; concept DOI 10.5281/zenodo.25012252; ORCID 0009-0006-7068-3718}
}
```

## License

* Code (all Lean, scripts and workflows): [Apache License 2.0](LICENSE).
* Paper (`paper/`) and documentation: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

© 2026 Benjamin Stanley Frohman. See [NOTICE](NOTICE) (please retain it and cite the author) and
[SECURITY.md](SECURITY.md).
