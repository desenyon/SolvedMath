# A strong modulus inequality for pairs of orthogonal vectors

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

[Petkov’s Remark 1.4, question (1)](https://hexagonmath.org/pdf/2612.01991v1#page=3) asks whether one can remove the phase hypothesis for blocks of size two. The proof allows every finite number of blocks and arbitrary rank. Each diagonal block must itself be diagonal. The ordinary Marcus conjecture with unrestricted diagonal blocks is a separate question. Independent human review and priority assessment are pending.

## Proof guide

[Modulus.strong_modulus](lean/Modulus.lean) takes a complex positive semidefinite matrix on pairs indexed by an arbitrary finite type. The only other matrix hypothesis requires its two by two diagonal blocks to be diagonal. For G the matrix of block permanents and C its entrywise modulus, the theorem proves

    per(A) ≥ per(C) ≥ |per(G)| = per(G) ≥ 0.

If all diagonal blocks are positive definite, equality between per(A) and either per(C) or per(G) is equivalent to block diagonality. The definitions and theorem signatures are printed at the beginning of the [audit](lean/audit.txt).

1. [Blocks](lean/M/Blocks.lean) realizes G as a Gram matrix. [Factors](lean/M/Factors.lean), [Congruence](lean/M/Congruence.lean) and [Strict](lean/M/Strict.lean) cover factorization, diagonal rescaling, singular blocks and equality.
2. [Lieb](lean/M/Lieb.lean) proves the principal permanent product bound. [Four](lean/M/Four.lean) handles the permanent on two pairs. [Induction](lean/M/Induction.lean) reduces the problem to a comparison of logarithms. Its input GaussianFloor is discharged by [Floor](lean/M/Floor.lean).
3. [Balance](lean/M/Balance.lean) gives positive coordinate weights. [Spill](lean/M/Spill.lean) and [Comparison](lean/M/Comparison.lean) pass to the geometric mean on each pair. [Transport](lean/M/Transport.lean), [Wick](lean/M/Wick.lean), [Tilted](lean/M/Tilted.lean) and [TraceCost](lean/M/TraceCost.lean) prove the needed Gaussian estimates.
4. [Exchange](lean/M/Exchange.lean) gives the constraints on the permutation law. [Bonus](lean/M/Bonus.lean) computes the gain from using an earlier assignment. [Slacks](lean/M/Slacks.lean) and [Account](lean/M/Account.lean) prove that the two prediction rules work together. [Compress](lean/M/Compress.lean) and [Upper](lean/M/Upper.lean) reduce the entropy bound to a scalar inequality.
5. [Scalar](lean/M/Scalar.lean) covers the entire scalar domain. [Slab](lean/M/Slab.lean) extends endpoint bounds to intervals and all positive rates. [Cell](lean/M/Cell.lean) proves the validity of the rational certificate format. The files CertA through CertH supply 32 certificates checked by kernel reduction. No external numerical oracle is used.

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

The [axiom audit](lean/audit.txt) checks 477 named theorems. The [local replay](lean/local-replay.txt) covers 86 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** (Python 3.10 or later) from the manuscript directory uses the standard library for [independent sample checks](checks.txt) of the Gram permanents and the modulus comparison. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
