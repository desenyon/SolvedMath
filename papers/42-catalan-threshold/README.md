# The Catalan threshold for Lorentzian clique-web ratios

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Jung asked about the finite values of the regular polygon construction of Tang and Wang. The normalized polygon product is strictly below the Catalan limit for every admissible finite pair. Positive Lorentzian matrices of rank at most three can exceed it for arbitrarily large values of both parameters.

## Proof guide

The polygon comparison uses the two outside sample points as the integration endpoints. This accounts for the factor $r+1$ in the exponent. For the strict reverse inequality, put the extra vertices at the center and on a small octagon. The second and fourth moments of the octagon give a uniform gain against every direction of the large polygon.

| Step | Lean files |
| --- | --- |
| Both assertions, including literal cyclic distances, rank and positive eigenvalue count | [Fidelity](lean/Fidelity.lean), [WebSeparation](lean/WebSeparation.lean) |
| The integral for the constant and its quadratic upper bound | [Base](lean/J/Base.lean), [Envelope](lean/J/Envelope.lean) |
| Strict quadrature and lower estimates on the enlarged interval | [Bounds](lean/J/Bounds.lean), [Cell](lean/J/Cell.lean), [Grid](lean/J/Grid.lean), [Polygon](lean/J/Polygon.lean) |
| Matrices from points of the open disk | [Sig](lean/J/Sig.lean), [Plane](lean/J/Plane.lean) |
| Octagonal moments, logs and cyclic indexing | [Logs](lean/J/Logs.lean), [Octagon](lean/J/Octagon.lean), [Rim](lean/J/Rim.lean) |
| Exact arithmetic and construction for every lower bound on the parameters | [Margin](lean/J/Margin.lean), [Witness](lean/J/Witness.lean), [Product](lean/J/Product.lean) |

## Verification

The proof uses Lean 4.35.0 and the pinned Mathlib revision. From a fresh copy on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run the following commands.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 84 named results. The [local replay](lean/local-replay.txt) covers all 16 modules. The [single-root export](lean/single.txt) contains all 84 results in the proof of Independent.separation. Nanoda checked the [full export](lean/external.txt) and the [fresh build](lean/fresh.txt), including dependencies. Both exports contain 34,026 theorems and agree byte for byte. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex. The manuscript is unsigned and awaits human review.
