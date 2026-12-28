# Rank bounds for normalized ratios of Lorentzian matrices

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Lean statements](lean/FixedRank.lean) · [Proof map](proof-map.tsv)

One constant works in all matrix orders when the rank is bounded. For rank at most $r\ge3$, every normalized reduced bounded ratio is at most $e^2(r-1)$. The more precise bound at rank at most $2l+2$ is $2\exp(2\sum_{j=0}^{l-1}1/(2j+1))$. This answers [Jung's question (b)](https://www.transoperability.com/research/1403/). The rank-two case is known. The bounds for higher ranks are upper estimates without a claim of sharpness.

## Proof guide

The proof starts with the inequalities on all binary cuts. Gaussian averaging allows each point to move independently. A second average chooses a common scale so that the resulting kernel has a simple exponential form. Each additional pair of coordinates contributes one term of an odd harmonic sum.

| Step | Where to check |
| --- | --- |
| Explicit bounds and independent restatement of the question | [FixedRank](lean/FixedRank.lean), [Fidelity](lean/Fidelity.lean) |
| Signature, light-cone coordinates and two-block test matrices | [Signature](lean/R/Signature.lean), [Frame](lean/F/Frame.lean), [Cone](lean/F/Cone.lean) |
| Binary inequalities, closure and averaging projections | [Test](lean/F/Test.lean), [Euclid](lean/F/Euclid.lean) |
| Gaussian integral and gamma shift | [Gamma](lean/F/Gamma.lean), [Root](lean/F/Root.lean), [Shift](lean/F/Shift.lean) |
| Independent smoothing | [Blur](lean/F/Blur.lean), [Average](lean/F/Average.lean), [Smooth](lean/F/Smooth.lean) |
| Common-scale inequality | [Envelope](lean/F/Envelope.lean), [Kernel](lean/F/Kernel.lean) |
| Recurrence and logarithmic integral | [Raise](lean/F/Raise.lean), [Step](lean/F/Step.lean), [Log](lean/F/Log.lean), [Bound](lean/F/Bound.lean) |

## Verification

Use a fresh copy on Linux with Elan, Git, Bash, GNU core utilities, Python 3 and bubblewrap with user namespaces. The toolchain pin selects Lean 4.35.0. Allow room for Mathlib, the checked project modules and two exports.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers 94 named results. Leanchecker [replayed all 19 modules](lean/local-replay.txt). The [single-root export](lean/single.txt) shows that all 94 results occur in the proof of the independent restatement. The [full export](lean/external.txt) includes 39,307 theorems counting dependencies. Nanoda validated the export with hard rejection of axioms outside propositional extensionality, classical choice and quotient soundness. A [second build](lean/fresh.txt) reused the pinned dependencies and rebuilt the project from source. The exports matched byte for byte. See the [audit summary](lean/audit-summary.txt).

Run pdflatex twice on main.tex to build the manuscript. It is unsigned and awaits human review.
