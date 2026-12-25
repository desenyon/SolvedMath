# Large integer weights for higher-degree exact representations

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Literature review](LITERATURE.md) · [Lean statements](lean/audit.txt)

Unsigned draft for independent review. Section 4 of [Babai, Hansen, Podolskii and Sun](https://doi.org/10.1070/IM9113) asks whether giving an exact threshold function a higher degree still leaves examples that require exponential weights. This draft gives a single family of linear equations for the square root range and a quantitative bound for arbitrary positive source degree. They are two applications of the same result.

## Proof guide

| Argument | Lean source |
| --- | --- |
| Integer coefficients, degree, and symmetrization of arbitrary Boolean monomials | [Word](lean/Higher/Word.lean), [Represent](lean/Higher/Represent.lean) |
| Integral finite differences and extrapolation | [Degree](lean/Higher/Degree.lean) |
| Symmetrization formula with factorial multiplicity | [Symmetry](lean/Higher/Symmetry.lean) |
| Zero-sum triples, extrapolation and the power of two | [Triples](lean/Higher/Triples.lean), [Obstruction](lean/Higher/Obstruction.lean) |
| Encoding, designated coefficient and padding to n variables | [Code](lean/Higher/Code.lean), [Pins](lean/Higher/Pins.lean), [Construction](lean/Higher/Construction.lean) |
| Explicit tradeoff, linear and uniform results | [Bounds](lean/Higher/Bounds.lean) |
| One family for all positive epsilon | [Higher](lean/Higher.lean) |

In Higher.Hard the designated set of d variables is chosen before quantifying over the competing coefficients. Higher.Bounded sets all coefficients above the allowed degree to zero. Agreement of zero sets is required at every Boolean input. The formalization uses the squarefree Boolean monomial basis. No symmetry, sparsity or sign constraints are imposed on competing representations.

## Verification

From this directory, use elan with Lean 4.35.0 and the pinned Mathlib revision.

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh

The first script scans the library, builds it, audits all 50 named theorems and replays all 11 project modules. The second exports 13 declarations with their dependencies and runs the six checkers. On Linux installations where bubblewrap cannot mount /run/user, the wrapper provides a private temporary filesystem at /run.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

See the [source notes](lean/SOURCES.md), [audit](lean/audit.txt), [local replay](lean/local-replay.txt), [external replay](lean/external.txt) and [export checksum](lean/export-sha256.txt). All six checkers accepted the export. The only reported axioms were propositional extensionality, classical choice and quotient soundness.

From the paper directory run **python3 check.py** for independent integer tests of the coding and simplex interpolation identities. The [examples](checks.txt) are outside the proof. Run pdfLaTeX twice on main.tex to reproduce the PDF. The human-review sentence remains disabled until the author confirms review.
