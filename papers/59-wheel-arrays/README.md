# An exact selection criterion for wheel arrays

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

For a wheel with $2m$ rim vertices, give each row one of two alternating rim matchings and each column one of two alternating spoke sets. A cell offers the union of its two sets. Let $r$ rows and $c$ columns carry flag 1.

**A choice of one edge per cell makes every row and column a spanning tree exactly when $m$ divides $rc$.** The construction works for every $m\ge 2$, including composite $m$, and gives the edge at each position after a reordering of rows and columns.

[Harvey](https://arxiv.org/abs/2612.37886v1) disproved Kahn’s conjecture using the case of one marked row and column. [Jung’s abstract](https://www.transoperability.com/research/1298/) reports necessity of the divisibility condition and several cases of sufficiency. The new direction here is the full converse for these arrays. Both directions have self-contained proofs.

## Proof guide

| Step | Lean sources |
| --- | --- |
| Define the wheel, hub, edge endpoints and connectivity | [Wheel](lean/N/Wheel.lean) |
| Force all matching edges along rows and all prescribed spokes down columns | [Board](lean/N/Board.lean) |
| Add the row and column scores modulo $m$ | [Count](lean/N/Count.lean) |
| Regroup the flags using the two factors of $m$ | [Sort](lean/N/Sort.lean) |
| Prove the two permutation properties of the construction | [Digits](lean/N/Digits.lean) |
| Give a selection and check every line | [Build](lean/N/Build.lean), [Wheels](lean/Wheels.lean) |

## Statement audit

[Independent.criterion](lean/Fidelity.lean) quantifies over all sets of marked rows and columns. It defines endpoints explicitly. The first Boolean in an edge label distinguishes a rim edge from a spoke. The second selects one of the two sets of that kind. The last coordinate is a residue modulo $m$.

Each offered set is itself proved to be a spanning tree. A spanning tree has one fewer edge than the number of vertices and crosses every nontrivial cut. Cardinalities use sets of distinct labels, so repeated entries cannot produce a tree. The same array function supplies both the row and column images. The equivalence covers empty, full and intermediate sets of marked indices.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 33 named results. Leanchecker [replayed all eight modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 5,192 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
