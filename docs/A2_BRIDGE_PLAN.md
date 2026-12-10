# Plan and size estimate: faithful `A2 ⇒ P ≠ NP`

Copyright (c) 2026 Benjamin Stanley Frohman. Apache-2.0.

## Status (honest)

| Piece | Status | Lean |
| --- | --- | --- |
| Asymptotic `A2_faithful` | defined (unproved conjecture) | `LiuPass/A2.lean` |
| Non-vacuity of A2 | proved | `not_A2_for_seven`, `not_oneWay_allAdv_curve`, `A2_for_seven_fails` |
| Faithful `InP` / `InNP` / `PeqNP` / `PneNP` | defined | `A2Follow/Complexity.lean` |
| `PerfectPolyInverter → ¬A2_faithful` | **proved** | `not_A2_of_perfect_poly_inverter` |
| √p query barrier from Shoup | **proved** | `queries_ge_of_rand_dlog_success` |
| DL bit-decision ∈ NP as `FinTM2` | **open** | `Hyp_DL_bit_decision_in_NP` |
| `TM2ComputableInPolyTime.comp` | **open** (Mathlib `proof_wanted`) | `Hyp_PolyTimeComp` |
| NP-search self-reduction under P=NP | **open** | `Hyp_NP_search_self_reduces` |
| `A2_faithful → PneNP` | **not** a theorem without the above | — |

**Neither Conjecture A2 nor P≠NP is kernel-proved.**

## Mathlib layer

`Turing.TM2ComputableInPolyTime` / `FinTM2` at Mathlib `v4.22.0` (Lean `v4.22.0`).
Composition is `proof_wanted TM2ComputableInPolyTime.comp` in
`Mathlib/Computability/TMComputable.lean`.

## Size estimate to close the open machine facts

| Module / work item | Est. lines | Notes |
| --- | ---: | --- |
| Bit-string modular arithmetic (`ZMod p` add/mul/inv as `FinTM2`) | 800–2000 | variable bit-width |
| Weierstrass point ops as `FinTM2` | 600–1500 | depends on field ops |
| Double-and-add verifier + encodings | 400–800 | closes `Hyp_DL_bit_decision_in_NP` |
| `TM2ComputableInPolyTime.comp` | 500–2000 | Mathlib-scale; unblocks everything |
| Poly-many composed calls / looping | 400–1000 | needed for bit extraction |
| NP-search self-reduction under `PeqNP` | 800–2000 | closes `Hyp_NP_search_self_reduces` |
| Wiring to `PerfectPolyInverter` + locks/paper | 300–600 | |
| **Total** | **~4000–10000** | **~8–15 modules** |

**Recommendation:** do not publish `A2 ⇒ P≠NP` as a kernel theorem until
`Hyp_DL_bit_decision_in_NP` is an actual theorem (Grok Bot / Ben requirement:
NP membership must be proved, not hypothesized). The √p barrier and the logical
core `PerfectPolyInverter → ¬A2` are publishable now.
