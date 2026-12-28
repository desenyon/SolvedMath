# A counterexample to the fractional coloring bound for the intersection of two matroids

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Two binary matroids on thirteen elements have common covering number $3$ and fractional common covering number $13/7$. This disproves [Conjecture 1.16 on page 3](https://arxiv.org/pdf/2612.35205v1#page=3). The integral Aharoni–Berger conjecture, numbered 1.10 there, remains a separate question.

## Proof guide

The two blocks share one coordinate. If red contains the shared point, each block forces an odd blue transversal. The two triples give the same sum in the first matroid, so blue is dependent. For the fractional cover, a pair of stars can take a seventh point in any one of seven ways.

| Step | Lean source |
| --- | --- |
| Binary representations, matroid axioms, dimension bound and coefficient test | [Base](lean/N/Base.lean) |
| Local coordinates and shared coordinate | [Rows](lean/N/Rows.lean) |
| Two restrictions on red, forced blue transversals and failure of any two-set cover | [Red](lean/N/Red.lean), [Blue](lean/N/Blue.lean) |
| Independence of each selection and construction of a three-set cover | [Star](lean/N/Star.lean), [Sets](lean/N/Sets.lean) |
| Aggregating weights and counting incidences for the lower bound | [Weights](lean/N/Weights.lean) |
| Exact weight at every point and total cost | [Attain](lean/N/Attain.lean) |
| Both attained minima | [Fractional](lean/Fractional.lean) |

## Statement audit

[Independent.counterexample](lean/Fidelity.lean) quantifies over a finite type and two Mathlib matroids on the whole type. It requires thirteen elements and a representation of each matroid by binary columns with independence equivalent on every subset. The family of edges consists of **all** common independent sets. Integral covers allow overlaps and repetitions. Fractional weights are arbitrary nonnegative real numbers on the edge family, with the sum at each point at least one. Both optima are expressed with `IsLeast`, which requires feasibility and a lower bound for every feasible cost. The final strict inequality checks the proposed bound in the reals.

The construction uses a weight function on the power set that vanishes outside the edge family. The theorem `Independent.costs` proves equality of the two sets of attainable prices. No fractional coloring theorem or linear programming solver is assumed.

## Verification

Run these commands in a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

Lean 4.35.0 and Mathlib are pinned. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 52 named results. Leanchecker [replayed all ten modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 10,961 theorems each, including dependencies. The two exports agree byte for byte. Only propositional extensionality, classical choice and quotient soundness occur as axioms.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
