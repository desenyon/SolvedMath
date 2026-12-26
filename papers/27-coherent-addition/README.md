# Completely positive additions can destroy hereditary determinant positivity

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

Can one add a completely positive map to a positive map that passes every square compression test and retain a nonnegative quantum permanent? No. For every n ≥ 16 we give a counterexample in which the addition has one Kraus matrix. The resulting map is bistochastic and its normalized invariant is at most −1/(512 n⁴). Along the example, n⁴ times the invariant tends to −16/81.

The four-dimensional input to the construction has positive central invariant, passes all compression tests, and has a negative noncentral value. This does not settle the central sign question in dimension four or determine the order of the universal minimum. The draft awaits human review and independent assessment of priority.

## Proof guide

The [main theorem](lean/K/Kraus.lean) is `Shift.instability`. It quantifies over every natural number n ≥ 16 and returns a linear map H and a matrix B. H is positive and hereditary. The perturbation sends X to BXB*, is completely positive in every amplification and is itself hereditary. The sum is bistochastic, fails the full-size sign test and has the stated quantitative bound. The individual summands are not required to be bistochastic.

The formal compression predicate [Hered](lean/K/Hered.lean) allows arbitrary rectangular changes of input and output. Thus it covers every pair of independent isometries in Sra’s definition. Nonmembership follows from the negative invariant without restricting the sum to any smaller subspace. The [invariant](lean/QP/Gamma.lean) is the signed three-permutation sum with the first tensor axis fixed. The normalized double mixed discriminant divides this by n!.

1. [Kernel](lean/K/Kernel.lean) verifies the four-dimensional map and its signed cofactor identity. [Interpolation](lean/K/Interpolation.lean) and [Table](lean/K/Table.lean) certify the core polynomial by evaluation over the integers and degree bounds in each variable. The paper uses the specialization with the extra diagonal term set to zero.
2. [Differential](lean/K/Differential.lean), [Corner](lean/K/Corner.lean) and [Recurrence](lean/K/Recurrence.lean) prove the derivative rule that adds one dimension. [Lift](lean/K/Lift.lean) solves it for arbitrary m.
3. [Weights](lean/K/Weights.lean) and [Marginals](lean/K/Marginals.lean) check positivity, the identity and the trace after two-sided diagonal scaling. [Exact](lean/K/Exact.lean) and [Rate](lean/K/Rate.lean) compute the value and certify the bound. [Limit](lean/K/Limit.lean) proves the asymptotic constant.
4. [Shifted](lean/K/Shifted.lean) verifies the four-dimensional noncentral value with the factorial convention in Sra’s supplement. The statement uses the determinant polynomial itself and checks its coefficients.

The shared library draws on drafts 25 and 26, including their proofs of skew-unitary positivity, low-dimensional compression tests and determinant covariance. The six-dimensional example in the earlier work is not needed here.

## Verification

From this directory with elan, Lean 4.35.0 and the Mathlib cache available, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt

On Linux systems where bubblewrap needs /run/user created in its sandbox, run the external step with the included wrapper.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [axiom audit](lean/audit.txt) checks 179 named theorems. The [local replay](lean/local-replay.txt) covers 37 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory uses the standard library for [independent exact checks](checks.txt) of the minors and signed contractions. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
