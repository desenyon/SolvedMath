# Counterexamples to chiral dominance for Kronecker permanents

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

Can conjugating just one copy of a Hermitian matrix increase the permanent of its tensor square? **Yes, by an arbitrarily large factor**, even when the matrix is positive definite. A separate example of order five gives a positive permanent for the tensor square of a real skew-symmetric matrix. These answer both parts of [Conjecture 5.1](https://airr.science/papers/ARR-2026-1M41050RR49HMAHZ/versions/v1/).

The same six-row Gram construction gives a negative real part for a magic-square coefficient on a positive semidefinite matrix. This refutes the coefficient bound in [Open Problem 2](https://airr.science/papers/ARR-2026-7JPD9BK0CY91298T/versions/v1/). The argument proves existence without locating the smallest failing square. The conclusions are compatible with Pate’s inequality and leave the two-factor Liang–So–Zhang question open. The cited conjectures are recent. Human review and an independent assessment of priority are pending.

## Proof guide

* [Chiral.lean](lean/Chiral.lean) gives the positive definite statement with entrywise conjugation and the real-part counterexample. [Skew.lean](lean/C/Skew.lean) gives the real matrix, its skew symmetry and the exact positive integer.
* [Fibers](lean/K/Fibers.lean) and [Gram](lean/K/Gram.lean) count the matchings of two words with given multiplicities. [Positive](lean/K/Positive.lean) proves strict positivity for the two large Gram permanents without evaluating them. [Seed](lean/K/Seed.lean), [Test](lean/K/Test.lean), [Nine](lean/K/Nine.lean), [Eighteen](lean/K/Eighteen.lean), [Values](lean/K/Values.lean) and [Base](lean/K/Base.lean) give the small exact data.
* [Block](lean/K/Block.lean) and [Join](lean/K/Join.lean) handle direct sums. [Amplify](lean/K/Amplify.lean) gives a common positive factor in the two products. [Chiral](lean/K/Chiral.lean) proves that a small diagonal perturbation preserves the strict comparisons.
* [Pattern](lean/K/Pattern.lean) defines the two coefficients and [Expansion](lean/K/Expansion.lean) proves both weighted sums. [Phase](lean/K/Phase.lean) controls powers of a nonreal number. [Magic](lean/K/Magic.lean) proves the stronger inequality with any prescribed positive multiplier.
* [Board](lean/C/Board.lean) defines the integer matrix. [Glynn](lean/C/Glynn.lean) derives the sign sum. [Pack](lean/C/Pack.lean), [Tile](lean/C/Tile.lean), [Row](lean/C/Row.lean) and [Eval](lean/C/Eval.lean) justify arithmetic on many sign choices at once. [Symmetry](lean/C/Symmetry.lean) and [Index](lean/C/Index.lean) justify the representative lookup. [Census](lean/C/Census.lean) gathers the checked values, [Tally](lean/C/Tally.lean) covers every sign pattern and [Bound](lean/C/Bound.lean) rules out modular ambiguity.

## Verification

Use Lean 4.35.0 with elan, the pinned Mathlib dependencies and a working Lake comparator installation. Run both scripts to check both libraries. The default Lake target alone builds only the complex matrix proof.

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh

The second script regenerates both proof exports, compares their [SHA-256 digests](lean/export-sha256.txt), checks the proof closures with [traceExport.py](lean/traceExport.py) and invokes the external comparators. On Linux systems where bubblewrap needs /run/user created in its sandbox, use the included wrapper for this step.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The order-five computation is large. The build script compiles the 34 batches sequentially to limit peak memory. Allow ample time for proof replay.

| Library | Named theorems | Modules | Axiom audit | Local replay | Six external checks | Clean rebuild |
| --- | ---: | ---: | --- | --- | --- | --- |
| Complex matrices | 106 | 21 | [Audit](lean/k-audit.txt) | [Replay](lean/k-replay.txt) | [First](lean/k-external.txt) | [Second](lean/k-external-clean.txt) |
| Skew matrix | 709 | 48 | [Audit](lean/sk-audit.txt) | [Replay](lean/sk-replay.txt) | [First](lean/sk-external.txt) | [Second](lean/sk-external-clean.txt) |

The [summary](lean/audit-summary.txt) records the two builds of each library. The paired exports were byte-for-byte identical using the same pinned dependencies. The only axioms reported were propositional extensionality, classical choice and quotient soundness.

An optional [Ryser calculation](ryser.cpp) checks the small matrix data independently using GMP. Run it from the manuscript directory.

    g++ -O3 -Wall -Wextra -std=c++17 -ftrapv ryser.cpp -lgmpxx -lgmp -o ryser
    ./ryser | diff -u ryser.txt -

The proof does not use the C++ program or its [output](ryser.txt). Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
