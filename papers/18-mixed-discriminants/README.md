# A Brégman–Minc inequality for mixed discriminants

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Literature review](LITERATURE.md) · [Main statements](lean/Mixed.lean)

Unsigned manuscript for independent review. [Barvinok’s question](https://doi.org/10.1016/j.laa.2015.11.040) at the end of §1.7 asks whether the mixed discriminant upper bound survives when an eigenvalue cap replaces conditioning. The bound here is exp(2α) n^α exp(−n). It permits singular matrices, traces at most one and arbitrary sums. The underlying inequality has the classical Brégman–Minc factors for real positive semidefinite contractions subject to integer trace bounds.

## Proof guide

| Argument | Lean source |
| --- | --- |
| Coefficient definition, double permutation sum, rank-one reduction | [Coefficient](lean/Mixed/Coefficient.lean), [Disc](lean/Mixed/Disc.lean), [Basis](lean/Mixed/Basis.lean) |
| Factorial differences, Bernoulli sums and dilation | [Factor](lean/Mixed/Factor.lean), [Law](lean/Mixed/Law.lean), [Scale](lean/Mixed/Scale.lean) |
| Cubic bound, logarithmic error and scalar inequality | [Entropy](lean/Mixed/Entropy.lean), [Moments](lean/Mixed/Moments.lean), [Row](lean/Mixed/Row.lean) |
| Spectral decomposition and change under restriction | [Spectral](lean/Mixed/Spectral.lean), [Compress](lean/Mixed/Compress.lean) |
| Optimization with ties, Eulerian identity and balance | [Turn](lean/Mixed/Turn.lean), [Optimum](lean/Mixed/Optimum.lean), [Basis](lean/Mixed/Basis.lean), [Balance](lean/Mixed/Balance.lean) |
| Induction, zero and rescaled spectra | [Step](lean/Mixed/Step.lean), [Induction](lean/Mixed/Induction.lean) |
| Trace and cap bounds, original problem, equality and permanent | [Concavity](lean/Mixed/Concavity.lean), [Bounds](lean/Mixed/Bounds.lean), [Mixed](lean/Mixed.lean) |

Mixed.original restates the result with all the hypotheses from §1.7. Mixed.barvinok gives the stronger cap estimate. Mixed.bregman gives the factorial product bound. Mixed.spectral_bound applies before the trace estimate. Mixed.mixed_eq identifies the coefficient of the multivariate determinant with the expression used in the induction.

## Verification

With elan and Lean 4.35.0 installed, start in the manuscript directory.

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh

The first script scans for proof shortcuts, builds the project, audits the statements and replays 19 modules. The second exports all 144 named theorems with their dependencies for paranoid checking. If bubblewrap cannot mount /run/user on Linux, use the included wrapper to supply a temporary filesystem there.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [audit](lean/audit.txt) lists only propositional extensionality, classical choice and quotient soundness. See the [local replay](lean/local-replay.txt), [external checks](lean/external.txt) and [export checksum](lean/export-sha256.txt). All six checkers accepted the proof. Their counts of primitive declarations differ. A separate build produced an identical export.

Run **python3 check.py** from this directory for [exact rational tests](checks.txt) comparing determinant polarization with a sum of squared determinants. These diagnostics are separate from the proof. Run pdfLaTeX twice on main.tex for the review copy. The second disclosure sentence is disabled pending independent human review.
