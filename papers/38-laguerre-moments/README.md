# Stieltjes moments of repeated permanents for a shifted identity and a regular simplex

[Paper](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Lean statements](lean/Laguerre.lean) · [Proof map](proof-map.tsv)

For $m\ge 4$, let $M=aI_m+bJ_m$ with $a>0$ and $a+mb\ge 0$, where $J$ denotes an all-ones matrix. A single probability measure on the nonnegative half-line has moment of order $k$ equal to $\operatorname{per}(J_k\otimes M)/(k!)^m$ for every $k\ge 0$. This gives both families from [Eriksson's Open Problem 7.3, p. 26](https://airr.science/papers/ARR-2026-4N7VC6EKE2977V5H/versions/v1/), as well as the whole negative interval up to the singular endpoint. The general positive semidefinite problem is outside the scope of the paper.

## Proof guide

The main step is to represent the square of a Laguerre function using one law on a rectangle, independent of the degree and sign. This turns the removal of two Laguerre factors under a Laplace integral into averaging with positive weights. A moving complex arc gives densities for the upper level sets of the second coordinate of the law. Pairing two points on the arc makes the derivative bounds cancel in the desired direction.

| Claim | Where to check |
| --- | --- |
| Signed interval, both original families, common law | [Laguerre.lean](lean/Laguerre.lean) |
| Independent restatement in entries, permutations and powers | [Fidelity.lean](lean/Fidelity.lean) |
| Permanent and Laguerre integral | [Gram](lean/L/Gram.lean), [Integral](lean/L/Integral.lean) |
| Initial orders and induction | [Ellipse](lean/L/Ellipse.lean), [Drift](lean/L/Drift.lean), [Reduction](lean/L/Reduction.lean) |
| Joint moments and upper levels | [Moments](lean/L/Moments.lean), [Layer](lean/L/Layer.lean), [Density](lean/L/Density.lean) |
| Moving arc | [Swing](lean/L/Swing.lean), [Tube](lean/L/Tube.lean), [CapTrace](lean/L/CapTrace.lean) |
| Real inequalities | [Tangent](lean/L/Tangent.lean), [Ceiling](lean/L/Ceiling.lean), [Corner](lean/L/Corner.lean) |
| Arithmetic, compact range and large parameters | [Grid](lean/L/Grid.lean), [Engine](lean/L/Engine.lean), [PeakEngine](lean/L/PeakEngine.lean) |
| Coverage | [FiniteProof](lean/L/FiniteProof.lean), [RampProof](lean/L/RampProof.lean), [Banks](lean/L/Banks.lean), [CliffProof](lean/L/CliffProof.lean) |

## Verification

Run in a fresh copy on Linux with Elan, Git, Python 3, Bash, GNU core utilities and bubblewrap with user namespaces available. Use the included Lean 4.35.0 toolchain pin and Mathlib manifest. The proof contains large exact integer computations. Allow substantial time and disk space for Mathlib, two builds and both exports.

    cd lean
    lake exe cache get
    bash verify.sh
    bash auditmain.sh
    bash external.sh
    bash fresh.sh

The [axiom report](lean/audit.txt) covers all 2,096 named theorems. Only propositional extensionality, classical choice and quotient soundness occur. The [module replay](lean/local-replay.txt) covers 246 project modules. The [single-root check](lean/main-closure.txt) traces the proof of the original two families through all 1,155 subdivision leaves, both corner checks and the tail estimate. The broader audit also includes the stronger statements.

The [full export](lean/export-sha256.txt) includes 43,690 theorem declarations counting dependencies. [Nanoda](lean/nanoda.txt), the independent Rust checker supplied with this Lean release, accepted it with a hard error configured for any unlisted axiom. The [second build](lean/fresh.txt) reused the dependency packages, rebuilt the project from source and produced a byte-identical export. The saved [audit summary](lean/audit-summary.txt) records the checks. The large exports are regenerated locally by the scripts.

From the paper directory, the following supplemental tests reproduce the [finite comparisons](crosscheck.txt) and [box counts](boxes.txt). Neither script supplies evidence to the Lean kernel.

    python3 crosscheck.py
    (cd lean && python3 ../boxes.py)

To typeset the paper, run pdflatex twice on main.tex. The manuscript is unsigned and awaits human review.
