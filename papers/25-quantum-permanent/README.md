# A negative double mixed discriminant in dimension six

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

The map sends complex 6 × 6 matrices to complex 6 × 6 matrices. It preserves positive semidefiniteness, the identity and the trace. Its normalized double mixed discriminant is −1/92160. The same construction with a leading identity block gives −(n−6)!/(128 n!) in every dimension n ≥ 6. Another theorem gives negative values when the output must be positive definite for every nonzero positive semidefinite input.

Sra lists the signs in dimensions six and seven among the open cases in §6 of *Lower bounds for the quantum permanent*. One example handles both. This paper leaves dimensions four and five, the exact minima and the proposed asymptotic order open. The literature search did not locate an earlier negative example in dimension six or seven. Independent priority and human review are pending.

## Proof guide

The project uses zero-based indices. The manuscript numbers coordinates starting from one. All matrices act on complex vectors, including those whose entries happen to be integers.

| Step | Formal proof |
|---|---|
| Normalize the determinant coefficient and expand the signed sum | [Coefficient](lean/QP/Coefficient.lean), adapted from the coefficient argument in paper 23, and [Gamma](lean/QP/Gamma.lean) |
| Check positivity on rank-one matrices and extend to every positive semidefinite matrix | [Positive](lean/QP/Positive.lean) and [Block](lean/QP/Block.lean) |
| Specify both skew unitaries, coordinate maps and sparse matrices and check each integer entry and both marginals | [Data](lean/QP/Data.lean) |
| Derive the permutation recurrence, prove the recursive integer calculation correct and evaluate it by kernel reduction | [Gamma](lean/QP/Gamma.lean), [Arithmetic](lean/QP/Arithmetic.lean) and [Value](lean/QP/Value.lean) |
| Relate the integer calculation to the complex map and scale its rows and columns | [Witness](lean/QP/Witness.lean) and [Sign](lean/QP/Sign.lean), ending in `QP.six` |
| Pad the map, verify both block formulas and evaluate the new contraction in all dimensions | [Pad](lean/QP/Pad.lean), [Tail](lean/QP/Tail.lean) and [Family](lean/QP/Family.lean), ending in `QP.all_dimensions` |
| Establish reality, perturb the map and obtain strict positivity with a negative invariant | [Reality](lean/QP/Reality.lean) and [Strict](lean/QP/Strict.lean), ending in `QP.strict_negative` |

The packed integers in `Value.lean` are checked against the entries defined from the matrices by `QP.numbers_eq`. The value −1024 is computed inside Lean. No external numerical result enters the proof.

## Verification

From this directory with elan, Lean 4.35.0 and the Mathlib cache available, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt

On Linux systems where bubblewrap needs /run/user created in its sandbox, run the external step with the included wrapper.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [axiom audit](lean/audit.txt) checks 80 named theorems. The [local replay](lean/local-replay.txt) covers 15 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory uses NumPy for an [independent inclusion-exclusion calculation](checks.txt) of the six-dimensional contraction. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
