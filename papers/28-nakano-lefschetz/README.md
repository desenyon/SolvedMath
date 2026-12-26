# The determinant Lefschetz map under Nakano and dual Nakano positivity

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

[Chen’s Question 6.2](https://arxiv.org/abs/2609.07964v2) asks whether the determinant of a Hermitian two by two matrix of constant (1,1)-forms on complex four-space can give a singular (1,1) Lefschetz map when both Nakano positivity conditions hold. The answer is no. The proof imposes no simultaneous diagonalization condition on the entries. Independent human review and priority assessment are pending.

## Proof guide

The final theorem [Nakano.nonsingular](lean/N/Coordinates.lean) proves bijectivity of the full complex linear operator for all three blocks A, B and C. The two hypotheses express positive definiteness of the block matrix and of its partial transpose. The [definition](lean/N/Positive.lean) uses B* as the lower off-diagonal block. The diagonal blocks are Hermitian as a consequence of positive definiteness.

A (1,1)-form is represented by its complex coefficient matrix. Each coordinate of a (3,3)-form is the coefficient of the volume form when wedged with one elementary (1,1)-form. These coordinates use complementary triples with their exterior signs. The theorem `coordinate` gives all sixteen output entries as signed contractions and `reconstruct` recovers the value on an arbitrary test form. The coordinate formula implements the exterior product directly. There is no hypothesis identifying an abstract operator with a test matrix.

1. [Disc](lean/N/Disc.lean) and [Pairing](lean/N/Pairing.lean) give the two-permutation expansion of a product of four forms, its covariance, and the conjugation argument. The mixed discriminant library adapts the signed-sum identities from draft 23.
2. [Positive](lean/N/Positive.lean) proves the normalization, spectral and Schur complement steps. [Drop](lean/N/Drop.lean) and [Diagonal](lean/N/Diagonal.lean) evaluate the pairing with two diagonal factors.
3. [Distance](lean/N/Distance.lean) and [Energy](lean/N/Energy.lean) prove the row estimates and strict negativity of the quadratic form on the zero-sum subspace.
4. [Invert](lean/N/Invert.lean) proves nonsingularity and checks invariance of the determinant under exchange of complementary edges. [Test](lean/N/Test.lean) uses diagonal tests to exclude any nonzero real diagonal kernel element. [Answer](lean/N/Answer.lean) proves the assertion for arbitrary complex forms in dual coordinates.

## Verification

From this directory with elan, Lean 4.35.0 and the Mathlib cache available, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt

On Linux systems where bubblewrap needs /run/user created in its sandbox, run the external step with the included wrapper.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [axiom audit](lean/audit.txt) checks 50 named theorems. The [local replay](lean/local-replay.txt) covers 12 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory uses the standard library for [independent sample checks](checks.txt) of the determinant and exterior products. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
