# Formal sources

This standalone project was written for the threshold-weight problem. It targets Lean 4.35.0 and Mathlib at the revision pinned in the Lake manifest. No CSLib code, earlier SolvedMath theorem, local assumption or numerical certificate is imported. The verification scripts adapt those used in paper 14. The proof uses Mathlib's finite-dimensional linear algebra, spectral theorem for positive semidefinite matrices, Cramer identities and binomial-coefficient asymptotics. The Walsh probes and their use in the interpolation construction are proved in this project.

The two root results are Weight.sharp in Weight/Core.lean and Weight.sharp_gate in Weight.lean. Audit.lean prints the definitions, statements and dependencies. See the [literature review](../LITERATURE.md) for prior mathematical work.
