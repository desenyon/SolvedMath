# Formal sources

Lean 4.35.0 with the Mathlib revision pinned by lake-manifest.json. The nine Weight modules reuse the underlying library from [paper 15, first recorded version](https://github.com/desenyon/SolvedMath/tree/1c2ef5c428daf03584b4ce0590c6a41cbcdd78e6/papers/15-threshold-weights/lean). These sources are included so that every imported project declaration can be checked locally.

| Module | Source and changes |
| --- | --- |
| Step | Free samples and adjoining an interpolation point from Weight/Step |
| Polynomial | Initial part of Weight/Polynomial with bit from Weight/Tensor and Amplifies from Weight/Chain |
| Threshold | Weight/Threshold with narrowed imports |
| Margin, Hadamard, Upper, Pad | The corresponding four Weight modules |
| Core | Finite bounds from Weight/Core and count from Weight/Asymptotic |
| Gate | Weak sign convention from Weight.lean with linear_shift returning the evaluation identity directly |

The nine Extreme modules, including the root, supply the new proof. They do not use the lower bound construction or fixed-degree asymptotics in paper 15. Mathlib supplies the central binomial coefficient estimate, logarithm estimates, finite linear algebra and eigenvalue inequalities. No external mathematical certificates are needed.
