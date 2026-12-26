# A strict upper bound for the Alexandrov–Fenchel constant of mixed discriminants

[Paper](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature review](LITERATURE.md) · [Final theorem](lean/AF/Conjecture.lean)

Unsigned research draft pending independent review. [Gurvits’s Conjecture 5.3](https://arxiv.org/pdf/math/0406420v1#page=15) predicts AF(n)/n → 1. The bound AF(n) ≤ 15n/16 for every n ≥ 2 rules this out. The question concerns repeated arguments in a mixed discriminant of positive semidefinite Hermitian matrices. The sharp asymptotic constant remains open in this draft.

## Proof guide

The mixed discriminant is the coefficient of the square-free monomial of full degree in the determinant pencil. The proof starts from this definition. In the Lean files all theorem names below belong to namespace **AF**.

| What to check | Main results |
| --- | --- |
| Determinant coefficient and real nonnegative value | [mixed_eq](lean/AF/Coefficient.lean), [mixed_value](lean/AF/Conjecture.lean) |
| Multiplicities and arbitrary finite convex combinations | [countAt and Blend](lean/AF/Words.lean), [word_exists and count_total](lean/AF/Conjecture.lean) |
| Trace-one upper estimate, with no condition on the sum | [inverse_total](lean/AF/Frame.lean), [compression_cost](lean/AF/Reduce.lean), [select_slot](lean/AF/Drop.lean), [upper](lean/AF/Upper.lean) |
| Stability under elimination and accumulated loss | [elim_stable](lean/AF/Pair.lean), [pair_cost](lean/AF/PairCost.lean), [capacity_bound](lean/AF/Contract.lean) |
| Determinant application of the lower estimate | [extract](lean/AF/Extract.lean), [target_good](lean/AF/Pencil.lean), [initial_capacity](lean/AF/Capacity.lean), [spectral_lower and lower](lean/AF/Lower.lean) |
| Normalization and effect on logarithms | [maximize](lean/AF/Maximum.lean), [scaling](lean/AF/Variation.lean), [defect_invariant](lean/AF/Words.lean) |
| Positive definite case and passage to singular inputs | [pd_gap and geometric_bound](lean/AF/Gap.lean) |
| Logarithmic statement and contradiction to the limit | [weighted_log_bound, af_bound and conjecture_5_3](lean/AF/Conjecture.lean) |

A word lists the matrix in every slot. Its counts give the integer multiplicities. The formal statement allows any order. The geometric form treats zero weights by the convention 0⁰ = 1 and avoids taking a logarithm at zero. The logarithmic statement proves positivity of the central value when the endpoint values are positive.

## Verification

From this directory with elan, Lean 4.35.0 and the Mathlib cache available, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt

On Linux systems where bubblewrap needs /run/user created in its sandbox, run the external step with the included wrapper.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [axiom audit](lean/audit.txt) checks 182 named theorems. The [local replay](lean/local-replay.txt) covers 28 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory uses NumPy for [numerical checks](checks.txt) in dimensions 2–6. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
