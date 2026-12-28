# Common and coherent colorings of paving matroids

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

If two paving matroids on the same set are separately $k$-colorable, they admit a common $k$-coloring, including when $k=2$. For a single paving matroid, two separately colorable restrictions admit colorings agreeing on their overlap. This resolves the paving case of [Section 7, question 3](https://arxiv.org/pdf/2612.26857v1#page=23) and allows arbitrary exception sets and every positive color count.

[Lin, Theorem 1.1](https://hexagonmath.org/2612.01763v1) proves a stronger common coloring theorem for three or more colors, requiring just one paving matroid. The proof here builds on Lin’s exchange argument. It addresses two colors by using the intersection bounds on forbidden sets in both families. The paper makes no claim about the regular or graphic cases of the singleton question.

## Proof guide

| Step | Lean source |
| --- | --- |
| When two exchanges would force forbidden sets to coincide | [Flat](lean/N/Flat.lean) |
| A symmetric exchange and the case of exactly two elements outside | [Partner](lean/N/Partner.lean) |
| Disjoint choices and the final contradiction on two triples | [Three](lean/N/Three.lean) |
| An exchange that preserves the first family and reduces failures for the second | [Repair](lean/N/Repair.lean) |
| Equal parts and minimization over partitions | [Grid](lean/N/Grid.lean), [Board](lean/N/Board.lean) |
| Building the forbidden sets by augmentation and bounding their sizes | [Small](lean/N/Small.lean) |
| Assigning slots consistently on the overlap and transferring colors | [Slots](lean/N/Slots.lean) |
| General theorem and both paving results | [Joint](lean/Joint.lean) |

## Statement audit

[Independent.coloring](lean/Fidelity.lean) states all three results. A coloring maps each element to one of the $k$ labels. The inverse images intersected with the relevant domain give a partition with empty classes allowed. Paving means that every subset of the ground set smaller than a basis is independent. The common coloring result requires no relation between the ranks of the two matroids. The coherent result requires neither disjointness nor equal sizes of the exception sets.

In the general result let $n$ be the larger domain size. The size condition requires independence of every subset of its own domain with $k|I|<n$. It imposes no condition at equality. The conclusion gives one labeling for both restrictions. The two input labelings may change.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 35 named results. Leanchecker [replayed all ten modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 5,500 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
