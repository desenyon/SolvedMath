# Sharp spectral Bethe bounds for mixed discriminants

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md) · [Formal proof map](proof-map.tsv)

How large can a mixed discriminant be if only the spectra of the inputs are known? For $n$ complex positive semidefinite matrices $A_i$ of order $n$ and trace one, let $a_i$ list the eigenvalues of $A_i$. Put $t_i=\sum_j a_{ij}^2$ and $z_i=\sum_j a_{ij}^3$. The coefficient of $x_1\cdots x_n$ in $\det(\sum_i x_i A_i)$ satisfies

$$
D(A)\le \prod_i \sqrt{t_i+\frac{11}{60}(1-3t_i+2z_i)}
\le 2^{n/2}\prod_{i,j}(1-a_{ij})^{1-a_{ij}}.
$$

There is no constraint on the sum of the matrices. Both bounds are sharp in every even dimension. The comparison in one slot is an equality exactly for two eigenvalues of $1/2$ with all others zero.

This gives a noncommutative analogue of [Nguyen’s Theorem 1.2, requested in §11, item 6](https://arxiv.org/pdf/2612.40351v1#page=20). It uses a new spectral factor. For diagonal inputs the mixed discriminant is the permanent. The variational theorem in §6 allows arbitrary positive semidefinite inputs and an infimum over simultaneous determinant-one congruences. Both estimates have optimal base $\sqrt{2}$. Human review and an independent priority assessment remain pending.

## Proof guide

At a maximum of the normalized squared discriminant, perturbing one slot in a rank-one direction gives a derivative for that slot. Summing these derivatives gives a fixed total. The proof selects one largest-eigenvalue direction by comparing the compression rates of the slots. In that direction the loss from compressing all other inputs pays for the dimension reduction.

| Part | Source |
|---|---|
| Statements and quantifiers | [Bethe.lean](lean/Bethe.lean) |
| Coefficient, extrema and stationarity | [Coefficient](lean/M/Coefficient.lean), [Max](lean/M/Max.lean), [Balance](lean/M/Balance.lean) |
| Matrix compression and induction | [Cut](lean/M/Cut.lean), [Step](lean/M/Step.lean), [Induction](lean/M/Induction.lean) |
| Loss in one slot | [Moments](lean/M/Moments.lean), [Loss](lean/M/Loss.lean), [Lift](lean/M/Lift.lean) |
| Exact polynomial certificates | [Bounds](lean/M/Bounds.lean), [Curve](lean/M/Curve.lean), [Price](lean/M/Price.lean) and the six Box files |
| Entropy comparison and equality | [Entropy](lean/M/Entropy.lean), [Factor](lean/M/Factor.lean), [Theorem](lean/M/Theorem.lean) |
| Variational estimate and examples | [Variational](lean/M/Variational.lean), [Blocks](lean/M/Blocks.lean), [Sharp](lean/M/Sharp.lean) |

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

The [axiom audit](lean/audit.txt) checks 248 named theorems. The [local replay](lean/local-replay.txt) covers 36 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. An [independent replay](lean/external-clean.txt) checked the rebuild in a second directory with the same pinned dependencies. Both builds gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory recomputes [the polynomial coefficients and logarithm enclosures](checks.txt) with exact rational arithmetic in the Python standard library. Lean checks all identities and inequalities independently of the script. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
