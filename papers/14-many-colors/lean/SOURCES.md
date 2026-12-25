# Provenance of the formalization

This project uses Lean and Mathlib 4.35.0. The earlier graph library in [SolvedMath at f21b989](https://github.com/desenyon/SolvedMath/tree/f21b989ad325fc8604176e182d0d28fb68b9b8c8/verified) uses 4.19.0. The following modules adapt its definitions and proofs. The paths in the second column are relative to that library. The earlier code was edited for compatibility, unnecessary material was removed and imports were narrowed.

| Module | Earlier Lean sources |
| --- | --- |
| Host | Stars/Graph, Stars/Union and the degree sum from Frontiers/Incidence |
| Growth | Frontiers/Extremum and Frontiers/Growth |
| Star | Stars/Isomorphism and Frontiers/Star, with a direct proof that the center cannot be a leaf |
| Cube | Frontiers/Double, Frontiers/Reflection, Frontiers/Hypercube and Frontiers/Words |
| Stirling | Frontiers/Factorial and the retained-factor inequality from Frontiers/FixedLower |
| Lower | Frontiers/Distinct and Frontiers/ManyLower |

In particular, the hypercube witness and the lower bound with the square-root term already appeared in the repository. The earlier Frontiers/Palette and checks/palettes.py contain related tangent estimates, deficit identities and tests for random color orders. They do not give the matching upper bound.

Scalar, Network and Factor prove the smooth degree-sequence estimate used here. Interaction and Partition handle correlations on the graph. Profile and Step sum the losses from the two ends of every edge. Colors, Schedule, Cost and Main complete the upper bound and combine the two estimates. The order of exposure is fixed. No result about random ranks is an input.

Audit.lean is based on the repository's audit convention. It traverses the constants of every local declaration in the kernel environment and follows dependencies through types and proof terms. It fails on a dependency outside the three permitted logical axioms. The audit is separate from the mathematical library.
