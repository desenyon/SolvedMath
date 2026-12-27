# A Stieltjes moment representation for the regular tetrahedron

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

Let M have four rows, unit diagonal and every off-diagonal entry equal to −1/3. Replace each entry by a constant square block of side k and divide the permanent by (k!)⁴. Is the resulting sequence the sequence of moments of a single probability law on the nonnegative real axis?

**Yes.** The measure can be taken on **[0, 256/81]**. This answers the first clause of [Open Problem 1, page 24](https://airr.science/papers/ARR-2026-7JPD9BK0CY91298T/versions/v1/). The statement covers all k from zero on. The source's stronger alternative for arbitrary order-four PSD matrices and the separate question for all simplex sizes are outside the result. Human review and independent priority assessment are pending.

## Proof guide

The [root theorem](lean/SimplexFour.lean) gives a single probability measure with the requested support, integrability and moment identities for the permanent and the Laguerre integral. The [audit](lean/audit.txt) displays the definitions and the theorem signatures.

1. [Gram](lean/S/Gram.lean) counts the permutations matching two words. [Frame](lean/S/Frame.lean), [Expand](lean/S/Expand.lean) and [Sequence](lean/S/Sequence.lean) turn the tetrahedral permanent into a two-index sum. A second pairing in [Flags](lean/S/Flags.lean) and [Laguerre](lean/S/Laguerre.lean) identifies the fourth-power integral in the question.
2. [Link](lean/S/Link.lean), [Arc](lean/S/Arc.lean) and [Compose](lean/S/Compose.lean) express the sum in terms of angular integrals. [Product](lean/S/Product.lean) calculates the three coefficients that enter the [kernel](lean/S/Kernel.lean). [Generating](lean/S/Generating.lean) justifies summing in all the integrals.
3. [Warp](lean/S/Warp.lean) proves a regular change of variable on a full circle. [Reduction](lean/S/Reduction.lean) and [Harmonic](lean/S/Harmonic.lean) apply it twice.
4. [Spectral](lean/S/Spectral.lean) and [Arrow](lean/S/Arrow.lean) supply the symmetric matrix for [inversion](lean/S/Invert.lean). [Mix](lean/S/Mix.lean) verifies the three nonnegative weights. [Bridge](lean/S/Bridge.lean) averages the resulting functions.
5. [Measure](lean/S/Measure.lean) passes from finite mixtures to probability measures. [Representation](lean/S/Representation.lean), [Unique](lean/S/Unique.lean) and [Simplex](lean/S/Simplex.lean) compare coefficients and rescale the measure.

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

The [axiom audit](lean/audit.txt) checks 176 named theorems. The [local replay](lean/local-replay.txt) covers 31 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory runs [exact sample checks](checks.txt) using the Python standard library. It compares the double sum to direct permutation enumeration, polynomial integration and a separate series computation after the two substitutions. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
