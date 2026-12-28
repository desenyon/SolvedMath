# Sharp Lorentzian ratios for long odd cycles

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

For an odd cycle on $p\ge 7$ vertices with two additional vertices, the optimal constant is $(1+\cos(\pi/p))^p$. This proves sharpness of the regular polygon in the long cycle family of Tang and Wang. Their parameter $q$ is two and $p=2r+3$. The five-cycle case was known.

## Proof guide

Center the two extra vertices in a ball. The cycle product alone has the sharp bound from the total angle of a path to an antipode. When the denominators are small, alternating two estimates around the odd cycle leaves an extra factor at a vertex of maximal axial projection. This controls the effect of separating the two extra vertices.

| Step | Lean files |
| --- | --- |
| Literal product over cyclic distances, diagonal powers and cross terms | [Fidelity](lean/Fidelity.lean) |
| Reordering the web into a cycle | [LongCycles](lean/LongCycles.lean) |
| Signature, Gram representation, symmetric coordinates | [Signature](lean/C/Signature.lean), [Gram](lean/C/Gram.lean), [Frame](lean/C/Frame.lean) |
| Angular estimate and numerical comparisons | [Round](lean/C/Round.lean), [Constants](lean/C/Constants.lean) |
| Alternating factors and choice of parameter | [Alternating](lean/C/Alternating.lean), [Scale](lean/C/Scale.lean), [Estimate](lean/C/Estimate.lean) |
| Projection inequalities and cancellation | [Axis](lean/C/Axis.lean), [Ratio](lean/C/Ratio.lean) |
| Positive approximating matrices and least upper bound | [Star](lean/C/Star.lean) |

## Verification

The proof uses Lean 4.35.0 and the pinned Mathlib revision. From a fresh copy on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run the following commands.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 52 named results. The [local replay](lean/local-replay.txt) covers all 13 modules. The [single-root export](lean/single.txt) contains all 52 results in the proof of Independent.sharp_cycles. Nanoda checked the [full export](lean/external.txt) and the [fresh build](lean/fresh.txt), including dependencies. Both exports contain 29,055 theorems and agree byte for byte. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex. The manuscript is unsigned and awaits human review.
