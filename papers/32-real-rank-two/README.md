# The sharp constant in Drury’s transposition inequality for real rank two

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

For a real positive semidefinite matrix with positive diagonal, divide the sum of the permanent terms in which a fixed index belongs to a transposition by the whole permanent. What is the best upper bound in rank two, uniformly over all orders?

The answer to [the second question at the end of Section 7, edition 3](https://research.luminaryoddities.org/LO-2026-0623/v/3) is **(1 + √7)/6**, approximately **0.60762522**. It applies to every order from two onward. The lower examples have rank exactly two. This is one sharp constant problem. Manuscript 31 studies a different supremum in which the rank is unrestricted. Independent human review and priority assessment are pending.

## Proof guide

[TwoPlane.lean](lean/TwoPlane.lean) proves the two least upper bound statements and the limit for the examples. The [audit](lean/audit.txt) includes the definitions of the set of ratios and the selected sum.

1. [Rank](lean/R/Rank.lean) gives the two coordinates. [Words](lean/R/Words.lean) and [Fibers](lean/R/Fibers.lean) compute the permanent. [Matrix](lean/R/Matrix.lean) treats the principal deletions and proves positivity of the denominator. [Example](lean/R/Example.lean) constructs the sequence of rank-two examples.
2. [Delete](lean/R/Delete.lean) expresses the sum over deleted factors in terms of coefficients of the original product. [Binary](lean/R/Binary.lean), [Newton](lean/R/Newton.lean) and [Corrections](lean/R/Corrections.lean) show how to choose a nonnegative correction.
3. [Null](lean/R/Null.lean) removes a null direction. [Weights](lean/R/Weights.lean), [Spill](lean/R/Spill.lean) and [Join](lean/R/Join.lean) bound the contribution of all indices beyond the first forty in each parity.
4. [Exact](lean/R/Exact.lean) defines the integer tests. [Certificates](lean/R/Certificates.lean) imports the four sets of columns and their proofs. [Sound](lean/R/Sound.lean) and [Cells](lean/R/Cells.lean) prove that the tests imply positive semidefiniteness over the reals.
5. [Regroup](lean/R/Regroup.lean), [Block](lean/R/Block.lean) and [Line](lean/R/Line.lean) assemble the one-variable inequality. [Scale](lean/R/Scale.lean) and [Gamma](lean/R/Gamma.lean) restore the factorials needed in the permanent.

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

The [axiom audit](lean/audit.txt) checks 156 named theorems. The [local replay](lean/local-replay.txt) covers 29 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** (Python 3.10 or later) from the manuscript directory uses the standard library for [independent sample checks](checks.txt) of the coefficients against direct permutation sums, as well as exact checks of all integer row bounds. The script also recovers the certificate columns. Lean checks the stored columns independently. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
