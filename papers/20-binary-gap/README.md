# The first missing permanent of a zero-one matrix

[Manuscript](main.pdf) · [LaTeX](main.tex) · [Sources](source.zip) · [Literature](LITERATURE.md) · [Main theorem](lean/Range.lean)

Unsigned research draft for independent review. Let g(n) be the first positive integer that no n by n zero-one matrix realizes as its permanent. The proof gives log g(n) = n log n − n + O((log n)²) and constructs the entire initial interval in the finite theorem. Shitov proved the leading term in 2025. The new claim is the second term and the explicit error bound.

## Proof guide

| Step | Lean sources |
| --- | --- |
| Square-zero variables, coefficient extraction and binary columns | [Algebra](lean/Range/Algebra.lean), [Columns](lean/Range/Columns.lean) |
| Recurrence, cofactor differences and endpoint identity | [Weights](lean/Range/Weights.lean), [Chain](lean/Range/Chain.lean), [Passive](lean/Range/Passive.lean), [Path](lean/Range/Path.lean) |
| Alternating truncations and uniform lower bound | [Truncate](lean/Range/Truncate.lean), [Fifth](lean/Range/Fifth.lean), [Bounds](lean/Range/Bounds.lean) |
| Simultaneous Brualdi–Newman selectors and one matrix for each weighted sum | [Selector](lean/Range/Selector.lean), [Output](lean/Range/Output.lean) |
| Integer division, nonnegative coefficients and overlapping intervals | [Coins](lean/Range/Coins.lean), [Interval](lean/Range/Interval.lean) |
| First gap, finite bounds and logarithmic error | [Gap](lean/Range/Gap.lean), [LogFac](lean/Range/LogFac.lean), [Range](lean/Range.lean) |

BinaryRange.Realized uses the Mathlib permanent over the integers with every entry zero or one. BinaryRange.gap_spec verifies positivity, omission and minimality. BinaryRange.reach includes zero. Natural subtraction in BinaryRange.finite_bounds truncates at zero. BinaryRange.estimate and BinaryRange.second_order use natural logarithms.

## Verification

With elan and the pinned Lean 4.35.0 toolchain, run from the paper directory

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh

On Linux systems where bubblewrap cannot mount /run/user the included wrapper supplies a temporary mount.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [audit](lean/audit.txt) covers 72 named results. The only axioms reported were propositional extensionality, classical choice and quotient soundness. See the [local replay](lean/local-replay.txt) of 16 modules, the [six external checks](lean/external.txt) and the [export checksum](lean/export-sha256.txt). Two builds produced identical exports. Different checkers count primitive declarations differently.

From the paper directory run **python3 check.py** to repeat the [independent integer checks](checks.txt). These compare direct permanent expansion with cofactor sums and test division at interval boundaries. The tests supply no premise to the Lean proof. Compile the paper with pdfLaTeX twice. The second disclosure sentence is disabled pending independent human review.
