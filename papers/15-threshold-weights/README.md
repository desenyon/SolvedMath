# Sharp integer weights for polynomial threshold functions of fixed degree

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Strict and exact tests](lean/Weight/Core.lean) · [Weak sign tests](lean/Weight.lean) · [Literature review](LITERATURE.md)

Unsigned research draft for independent review. For every fixed positive degree $d$, the worst minimum integer weight on $n$ Boolean inputs satisfies

$$
\lim_{n\to\infty}\frac{\log W_d(n)}{n^d\log n}=\frac{d}{2d!}.
$$

The result covers the largest coefficient with strict signs or exact zero tests, and the sum of coefficient magnitudes with the nonnegative sign convention. The constant term is included. The contribution is the leading constant for degrees two and above. The degree-one asymptotic was known. The three statements use one construction and form a single result.

## Proof guide

| Argument | Formal source |
| --- | --- |
| Monomials, evaluation, interpolation and the meaning of weight | [Polynomial](lean/Weight/Polynomial.lean), [Threshold](lean/Weight/Threshold.lean), [Core](lean/Weight/Core.lean), [Gate convention](lean/Weight.lean) |
| Minimum margin, determinant estimate and integer solution | [Margin](lean/Weight/Margin.lean), [Hadamard](lean/Weight/Hadamard.lean), [Upper](lean/Weight/Upper.lean) |
| Boolean probes and the signed sum that eliminates mixed terms | [Walsh](lean/Weight/Walsh.lean), [Tensor](lean/Weight/Tensor.lean), [Transfer](lean/Weight/Transfer.lean) |
| Successive constraints, interpolation and the lower bound | [Step](lean/Weight/Step.lean), [Path](lean/Weight/Path.lean), [Chain](lean/Weight/Chain.lean), [Polynomial](lean/Weight/Polynomial.lean), [Threshold](lean/Weight/Threshold.lean) |
| Ordering the paired products and summing the gains | [Block](lean/Weight/Block.lean), [Order](lean/Weight/Order.lean), [Design](lean/Weight/Design.lean), [Rate](lean/Weight/Rate.lean) |
| Binary columns, disjointness and coverage | [Colors](lean/Weight/Colors.lean), [Labels](lean/Weight/Labels.lean), [Construction](lean/Weight/Construction.lean) |
| Arbitrary numbers of variables and the limiting constant | [Pad](lean/Weight/Pad.lean), [Density](lean/Weight/Density.lean), [Compare](lean/Weight/Compare.lean), [Asymptotic](lean/Weight/Asymptotic.lean), [Core](lean/Weight/Core.lean), [Gate convention](lean/Weight.lean) |

## Verification

From this directory, use elan with Lean 4.35.0 and the pinned Mathlib revision.

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh

The first script scans for proof shortcuts, builds the project, prints the definitions and dependencies and replays the project modules. The second exports nine named declarations and their dependencies for paranoid checking. On Linux hosts where bubblewrap fails to mount /run/user, use the included wrapper as follows.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The wrapper gives the checker a private temporary filesystem at /run. Compare the [audit](lean/audit.txt), [local replay](lean/local-replay.txt), [external replay](lean/external.txt) and [export checksum](lean/export-sha256.txt). The external tools count primitive declarations differently. All six accepted the export. The only reported axioms were propositional extensionality, classical choice and quotient soundness. The [source notes](lean/SOURCES.md) identify dependencies.

Run **python3 check.py** for separate finite tests with rational arithmetic. The [test log](checks.txt) records the dimensions checked. These diagnostics are outside the proof.

Run pdfLaTeX twice on [main.tex](main.tex) to reproduce the review draft. The second sentence of the disclosure is disabled until independent human review has happened. The repository records a formal check of the stated mathematics. Historical priority and the manuscript's correspondence with that mathematics still need human review.
