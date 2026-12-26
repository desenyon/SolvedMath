# When is the random-order bound for permanents sharp at a row?

Unsigned research draft for independent review · 26 December 2026

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md) · [Formal statements](lean/Best/Question.lean)

Theorem 1 answers The Nguyen's §11, Question 5, pointwise. For each fixed nonnegative row, every admissible permanent bound has a factor at least as large as the random-order factor exactly when the row has at most two positive entries or all positive entries are equal. For each other row there is a homogeneous competitor that does strictly better there. It may do worse elsewhere. The question appeared on 24 December 2026. Priority remains subject to independent assessment.

## Proof guide

* [Question](lean/Best/Question.lean) defines admissibility and proves `best_row_factor`. [Classification](lean/Best/Classification.lean) gives `improve`, `attainable` and `question5`. [Padding](lean/Best/Padding.lean) links the supported simplex formula with zero coordinates to the expression on the positive support. [Sharp](lean/Best/Sharp.lean) evaluates the sharp cases and proves the matching lower bounds.
* [Swap](lean/Best/Swap.lean), [Balance](lean/Best/Balance.lean) and [Factor](lean/Best/Factor.lean) give the strict pair inequality, the balancing equation and the maximizing distribution. [Product](lean/Best/Product.lean) includes `nguyen_valid` for the original factor in every dimension, including rows of zeros.
* [History](lean/Best/History.lean) treats conditional probabilities as ratios of finite sums. [Order](lean/Best/Order.lean) handles restrictions of random orders. [Reference](lean/Best/Reference.lean) bounds the accumulated discrepancy.
* [Window](lean/Best/Window.lean) and [Exchange](lean/Best/Exchange.lean) reduce the conditional probabilities to two rows. [Strict](lean/Best/Strict.lean) proves `not_both` and the finite positive lower bound. [Charge](lean/Best/Charge.lean) proves `marked_bound` by bounding the number of times a row is used. [Reduction](lean/Best/Reduction.lean) and [Homogeneous](lean/Best/Homogeneous.lean) construct the competing factor.

## Verification

From this directory with elan, Lean 4.35.0 and the Mathlib cache available, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt

On Linux systems where bubblewrap needs /run/user created in its sandbox, run the external step with the included wrapper.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [axiom audit](lean/audit.txt) checks 152 named theorems. The [local replay](lean/local-replay.txt) covers 22 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory uses NumPy for [numerical checks](checks.txt) in dimensions 1–6. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
