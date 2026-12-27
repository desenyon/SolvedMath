# A bounded remainder for the real Bapat–Sunder eigenvalue ratio

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

Question 1 in [Section 10 of the November 2026 paper](https://doi.org/10.5281/zenodo.24509057) asks whether the difference between bℝ(n) and ½ log n stays bounded. Here bℝ(n) is the supremum over **all real correlation matrices of order n** of the largest eigenvalue of (aᵢⱼ per A(i,j)) divided by per A.

The answer is yes. The new part is the lower bound with a fixed additive loss. The proof keeps an entire group of coordinates in the numerator and controls the resulting error ring by ring. The constant exp(10⁹) is very large and serves only to prove boundedness. The question of a limiting constant, minimum counterexample orders and higher compounds are outside the result. Independent human review and priority assessment are pending.

## Proof guide

[Remainder.real_remainder](lean/Remainder.lean) gives the asymptotic statement. The same file states the explicit two-sided estimate as Remainder.finite_bounds. The opening of the [audit](lean/audit.txt) prints the definitions and main statements.

1. [Correlation](lean/M/Correlation.lean) defines the unrestricted supremum. [Cofactor](lean/M/Cofactor.lean) proves the minor formula. [Top](lean/M/Top.lean) uses the eigenvalues of a real symmetric matrix. [Formula](lean/M/Formula.lean) handles complex tests on real matrices.
2. [Mark](lean/M/Mark.lean) identifies the two norms. [Weighted](lean/M/Weighted.lean), [Hit](lean/M/Hit.lean) and [LayerCake](lean/M/LayerCake.lean) give the known upper estimate using positivity under block symmetrization and the sorted-coordinate comparison.
3. [Scale](lean/M/Scale.lean), [Load](lean/M/Load.lean) and [Array](lean/M/Array.lean) specify the heights, prove the logarithmic estimate and construct the vectors. [Spin](lean/M/Spin.lean), [Survive](lean/M/Survive.lean) and [Branch](lean/M/Branch.lean) give cancellation and equality of the two squared norms.
4. [Step](lean/M/Step.lean) and [Chain](lean/M/Chain.lean) compare factorials at each prefix. [Decay](lean/M/Decay.lean), [Toll](lean/M/Toll.lean) and [Error](lean/M/Error.lean) bound the total loss. [Probe](lean/M/Probe.lean) and [Witness](lean/M/Witness.lean) give the quadratic inequality. [Normalize](lean/M/Normalize.lean) and [RealArray](lean/M/RealArray.lean) transfer it to the required supremum.

## Verification

From this directory with elan, Lean 4.35.0 and the Mathlib cache available, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt
    python3 traceExport.py .lake/full-closure.ndjson

On Linux systems where bubblewrap needs /run/user created in its sandbox, run the external step with the included wrapper.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [axiom audit](lean/audit.txt) checks 216 named theorems. The [local replay](lean/local-replay.txt) covers 38 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** (Python 3.10 or later) from the manuscript directory uses the standard library for [independent sample checks](checks.txt) of the cofactor formula, diagonal normalization and rotation identities. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
