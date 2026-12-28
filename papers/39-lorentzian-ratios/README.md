# Unbounded optimal constants for normalized ratios of Lorentzian matrices

[Paper](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Lean statements](lean/Ratio.lean) · [Proof map](proof-map.tsv)

For every real threshold there is a monomial in the strictly upper triangular entries with real exponents summing to −1. It has a finite upper bound on all strictly positive Lorentzian matrices of its order with diagonal one, yet its optimal bound exceeds the threshold. This answers the universal constant question in [Huang, Huh, Soskin and Wang, footnote 3, pp. 8–9](https://arxiv.org/pdf/2510.25030v3). Order and rank are unrestricted. The separate hypermetric and fixed-rank problems remain outside the claim.

## Proof guide

The proof compares correlated and independent samples from a discrete cube. A second copy of the cube makes it possible to penalize discrepancies of set densities without a large change to the normalization. The matrix used to attain a large value collapses that second copy to the anchor.

| Step | Source |
| --- | --- |
| Original quantifiers, eigenvalue count and infimum | [Fidelity](lean/Fidelity.lean), [Ratio](lean/Ratio.lean) |
| Real powers, sum of exponents and unordered pairs | [Exponent](lean/R/Exponent.lean) |
| Spectral reduction and anchored logarithms | [Signature](lean/R/Signature.lean), [Geometry](lean/R/Geometry.lean) |
| Boundedness via binary levels | [Layer](lean/R/Layer.lean), [Bound](lean/R/Bound.lean) |
| Cube estimate and functional | [Scalar](lean/R/Scalar.lean), [Noise](lean/R/Noise.lean), [Stability](lean/R/Stability.lean), [Functional](lean/R/Functional.lean) |
| Large value and admissibility | [Overlap](lean/R/Overlap.lean), [Estimate](lean/R/Estimate.lean), [Witness](lean/R/Witness.lean) |

## Verification

Use a fresh copy on Linux with Elan, Git, Python 3, Bash, GNU core utilities and bubblewrap with user namespaces. The pin selects Lean 4.35.0. Allow room for Mathlib and two exports.

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    bash fresh.sh

The [axiom report](lean/audit.txt) covers all 78 named results. The only axioms in the closure are propositional extensionality, classical choice and quotient soundness. Leanchecker [replayed the 14 project modules](lean/local-replay.txt). The independent Rust checker Nanoda [accepted the export](lean/external.txt) with a hard error for other axioms. That export includes 25,136 theorems counting dependencies. The [fresh build](lean/fresh.txt) reused dependency packages, rebuilt all project modules and reproduced the checked export byte for byte. See the [summary](lean/audit-summary.txt).

To typeset, run pdflatex twice on main.tex. The manuscript is unsigned and awaits human review.
