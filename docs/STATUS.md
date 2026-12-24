# Status

Kernel-checked (Lean 4.22.0, Mathlib v4.22.0, standard axioms only; see TRUTH_GATE.md):
- Discriminant Δ = -61440 = -2^12·3·5; the model is singular mod p iff p ∈ {2, 3, 5}
- #E(F7) = 8, #E(F13) = 16 (exhaustive enumeration)
- Rational 2-torsion is {O, (2,0)}; x = 2 is the only rational root of x³ + x² − 12
- No rational P with 2P = (2,0); no rational point of order 4
- E(Q)_tors = {O, (2,0)} given an injective homomorphism into a group of order 8
- Translation to y² = X(X² + 7X + 16); congruence obstructions for the φ-spaces b₁ ∈ {−1, −2, 2}
  and the dual space d = 3
- Rank 0 given the descent identity and Selmer orders as hypotheses
- Liu–Pass-style bridge (A1 ⇒ (one-way ⇔ A2)), its mild and general forms; (A1) for blind and
  bounded adversaries; (A2) false for all adversaries and true for blind adversaries on
  super-polynomial families

Hypotheses (not formalized):
- Injectivity of reduction on torsion (red₇)
- Minimality of the model; local insolubility from the congruences
- Kummer kernel identification, Mordell–Weil structure, descent identity, Selmer orders, rank
- (A2) for any efficient adversary class (open; one-wayness of this specific family against that class)

Conditional (formalized, with explicit unproved hypotheses):
- (A2) ⇒ P ≠ NP is formalized on main as the conditional theorem `A2_implies_P_ne_NP`:
  `Hyp_DL_verifier_in_NP → Hyp_NP_witness_finder → HardCurveGenerator → PneNP`, under the three
  explicit unproved hypotheses `HardCurveGenerator` (= `A2_faithful`, Conjecture A2),
  `Hyp_DL_verifier_in_NP` and `Hyp_NP_witness_finder`. Neither Conjecture A2 nor P ≠ NP is proved
  unconditionally. Truth Gate lock entry `a2pnp`.

No unconditional rank term is claimed.

Copyright (c) 2026 Benjamin Stanley Frohman. CC BY 4.0.
