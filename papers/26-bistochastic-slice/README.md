# Nonconvexity of the bistochastic slice of hereditary determinant positivity

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

Sra asked whether the maps that pass every square compression test form a convex set when each map is required to be bistochastic. The answer is negative. The examples work in every dimension at least nine. Each summand individually preserves positive semidefiniteness, the identity and the trace. Each passes every compression test. Their convex combination fails on the same six coordinates in every dimension.

The result concerns membership in the set defined by Sra’s equation (1.3). One failed compression suffices. Neither a least dimension nor a negative value for the full matrix of the combination is claimed. This draft awaits independent human review and priority assessment.

## Proof guide

[The question and its resolution](lean/K/Question.lean) are in the namespace `Slice`. The main theorem `nonconvex` states that for each natural number n ≥ 9, `admissible n` fails to be convex over the reals. Variables U and V in `compression` range independently over complex isometries. The auxiliary predicate `Hered` in [Hered](lean/K/Hered.lean) tests arbitrary rectangular matrices, with their rows representing the adjoints of the isometries. This stronger test is used to prove membership. Nonmembership uses the original isometry test.

Lean uses zero-based indices. The manuscript uses one-based indices. The invariant Γ has the normalization of Gurvits’s equation (10). A comparison with zero in Lean’s complex order also checks that the imaginary part vanishes.

| Step | Lean files |
|---|---|
| Signed sum, recursion, integer evaluation and the Breuer–Hall formula | [Gamma](lean/QP/Gamma.lean), [Arithmetic](lean/QP/Arithmetic.lean), [Positive](lean/QP/Positive.lean), [Block](lean/QP/Block.lean) |
| Specify and evaluate the six-dimensional map with the adjusted coefficients | [Data](lean/QP/Data.lean), [Value](lean/QP/Value.lean), [Witness](lean/QP/Witness.lean) and [Sign](lean/QP/Sign.lean) |
| Change coordinates and prove vanishing when the output space is too small | [Axis](lean/K/Axis.lean), [Change](lean/K/Change.lean), [Support](lean/K/Support.lean) |
| Reduce a three-dimensional compression to minors and check the cofactor identity | [Minor](lean/K/Minor.lean), [Expand](lean/K/Expand.lean), [Coordinates](lean/K/Coordinates.lean), [Core](lean/K/Core.lean), [Three](lean/K/Three.lean) |
| Handle all positive maps in dimension two, and finish the compression tests for the building blocks | [Positive](lean/K/Positive.lean), [Two](lean/K/Two.lean), [Pure](lean/K/Pure.lean), [Hered](lean/K/Hered.lean) |
| Preserve all tests under a rank-one addition, then under nonnegative classical additions | [Align](lean/K/Align.lean), [Spike](lean/K/Spike.lean), [Stable](lean/K/Stable.lean), [Classical](lean/K/Classical.lean) |
| Fill the two deficits while preserving a common compression | [Deficit](lean/K/Deficit.lean), [Embed](lean/K/Embed.lean), [Balance](lean/K/Balance.lean) |
| Check the six summands, bounds and convex weights, then refute convexity | [Pieces](lean/K/Pieces.lean), [Parts](lean/K/Parts.lean), [Question](lean/K/Question.lean) |

The proof reuses the signed-sum evaluator and positivity argument of draft 25. It checks the revised table against the actual matrices. In particular `QP.numbers_eq`, `Slice.data_ok` and the six `Slice.tab` cases check all packed data used by the kernel. The new argument establishes nonconvexity subject to both constraints on each summand. The sign calculation for the six-dimensional map is a tool in that argument.

## Verification

From this directory with elan, Lean 4.35.0 and the Mathlib cache available, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt

On Linux systems where bubblewrap needs /run/user created in its sandbox, run the external step with the included wrapper.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [axiom audit](lean/audit.txt) checks 140 named theorems. The [local replay](lean/local-replay.txt) covers 31 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory uses NumPy for an [independent inclusion-exclusion calculation](checks.txt) of the six-dimensional contraction. No computation in that script supplies a proof input. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
