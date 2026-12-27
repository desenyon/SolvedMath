# The second term in Drury’s transposition ratio

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

Fix one index of a positive semidefinite matrix with positive diagonal. Divide the sum of permanent terms where this index lies in a transposition by the entire permanent. For each field take the supremum over all such matrices of order n.

The [first question at the end of Section 7, edition 3](https://research.luminaryoddities.org/LO-2026-0623/v/3) asks how far the supremum is from log n. Over **both the reals and the complex numbers** the supremum equals **log n − log log log n + O(1)**. Thus the loss tends to infinity. The explicit constants in Theorem 1 require log log n ≥ 10¹⁵ and n ≥ 1,000,001. They serve to prove the asymptotic statement.

Drury’s original inequality already has counterexamples. The sharp uniform constant under a real rank-two constraint is a separate question. Independent human review and priority assessment are pending.

## Proof guide

[Transposition.lean](lean/Transposition.lean) gives the explicit bounds, the real and complex remainder estimates and divergence of the loss. The [audit](lean/audit.txt) begins with the definitions and main statements.

1. [Ratio](lean/M/Ratio.lean) defines both unrestricted suprema and transfers the real scores into the complex set. [Wick](lean/M/Wick.lean), [Gram](lean/M/Gram.lean) and [Invariant](lean/M/Invariant.lean) underlie the reduction to one-variable polynomials.
2. [Mirror](lean/M/Mirror.lean) proves the circular comparison. [Radii](lean/M/Radii.lean) sums the contribution of large squared radii. [Near](lean/M/Near.lean) bounds the cost of a nearby root using the nonconstant coefficients. [Line](lean/M/Line.lean), [Affine](lean/M/Affine.lean) and [Upper](lean/M/Upper.lean) give the upper estimate.
3. [Scale](lean/M/Scale.lean) and [Array](lean/M/Array.lean) define the real Gram construction. [Marked](lean/M/Marked.lean) accounts for the additional factorial. [Sieve](lean/M/Sieve.lean), [Survive](lean/M/Survive.lean) and [Branch](lean/M/Branch.lean) justify the cancellations and split the projected norm into two equal parts.
4. [Charge](lean/M/Charge.lean) and [Discount](lean/M/Discount.lean) control the nonconstant terms. [Selected](lean/M/Selected.lean) bounds the numerator. [LoadStep](lean/M/LoadStep.lean), [Total](lean/M/Total.lean), [Example](lean/M/Example.lean) and [Tuning](lean/M/Tuning.lean) finish the lower estimate.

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

The [axiom audit](lean/audit.txt) checks 300 named theorems. The [local replay](lean/local-replay.txt) covers 50 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** (Python 3.10 or later) from the manuscript directory uses the standard library for [independent sample checks](checks.txt) of the deleted-product identity, factorial bounds and the discrete logarithmic estimate. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
