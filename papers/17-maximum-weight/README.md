# The maximum integer weight of a polynomial threshold gate

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Literature review](LITERATURE.md) · [Main theorem](lean/Extreme.lean)

Unsigned manuscript for independent review. Let W(n) be the maximum, over Boolean functions on n variables and all eligible degree budgets, of the minimum total integer weight of a threshold gate. The result determines the limit of log log W(n) divided by n as log 2. It resolves the gap at this scale in [Podolskii's high-degree problem](https://lmcs.episciences.org/722). Finer terms remain outside the claim.

## Proof guide

| Argument | Lean source |
| --- | --- |
| Weight convention, arbitrary monomial lists, minimum and maximum | [Gate](lean/Weight/Gate.lean), [Core](lean/Weight/Core.lean), [Finite](lean/Extreme/Finite.lean), [Ordinary](lean/Extreme/Ordinary.lean) |
| Determinant upper bound | [Margin](lean/Weight/Margin.lean), [Hadamard](lean/Weight/Hadamard.lean), [Upper](lean/Weight/Upper.lean) |
| Interpolation, assignment of signs and restriction | [Step](lean/Weight/Step.lean), [Polynomial](lean/Weight/Polynomial.lean), [Threshold](lean/Weight/Threshold.lean), [Pad](lean/Weight/Pad.lean) |
| Triangular set of Boolean evaluations | [Triangle](lean/Extreme/Triangle.lean) |
| Digit differences and central layer of a block | [Gray](lean/Extreme/Gray.lean), [Address](lean/Extreme/Address.lean) |
| Four monomials per address, visibility and growth | [Ports](lean/Extreme/Ports.lean), [Response](lean/Extreme/Response.lean) |
| Arbitrary n, finite bounds and the limit | [Finite](lean/Extreme/Finite.lean), [Rate](lean/Extreme/Rate.lean), [Extreme](lean/Extreme.lean) |

Extreme.exact_max identifies the extremal quantity even for input expressions with arbitrary degree, repeated powers of a variable and repeated terms. Extreme.sharp is the limiting assertion. The [source notes](lean/SOURCES.md) record the dependencies on paper 15.

## Verification

With elan and Lean 4.35.0 installed, start in this directory.

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh

The first script scans for proof shortcuts, builds the project, prints the definitions and axiom dependencies and replays both libraries. The second exports 14 targets with all their dependencies for paranoid checking. On Linux systems where bubblewrap cannot mount /run/user, run the following command to provide a private temporary filesystem there.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

See the [audit](lean/audit.txt), [local replay](lean/local-replay.txt), [external checks](lean/external.txt) and [export checksum](lean/export-sha256.txt). All six checkers accepted the export. The audit covers 93 named theorems and reports only propositional extensionality, classical choice and quotient soundness. The tools count primitive declarations differently.

Run **python3 check.py** in the manuscript directory for [independent finite tests](checks.txt) using bit masks and integer elimination. These examples are separate from the proof. Two runs of pdfLaTeX on main.tex produce the review draft. The second sentence of the disclosure is disabled until independent human review has occurred.
