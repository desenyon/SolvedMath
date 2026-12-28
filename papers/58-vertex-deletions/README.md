# Two vertex deletions with incompatible forest colorings

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

A simple graph has two specified vertices. Deleting either vertex allows a partition into two spanning trees. No two-coloring of the original edges gives forests after both deletions.

This answers [Section 7, Problem 4](https://arxiv.org/pdf/2612.26857v1#page=23) of Bérczi, Chandrasekaran, Király and Szabo in the negative. The graph has a pentagon with two sets of spokes. The two deletions force the same sequence of spoke colors, rotated by two places relative to the pentagon.

## Proof guide

| Step | Lean sources |
| --- | --- |
| Define the graph and check simplicity | [Graph](lean/N/Graph.lean), [Edges](lean/N/Edges.lean), [Simple](lean/N/Simple.lean) |
| Verify both decompositions into spanning trees | [Verify](lean/N/Verify.lean), [Deletion of s](lean/N/SideL.lean), [Deletion of t](lean/N/SideR.lean) |
| Force agreement between the two outer edges of each three-edge path | [Cuts](lean/N/Cuts.lean) |
| Exclude short rim paths with matching end spokes | [Bound](lean/N/Bound.lean), [Wheels](lean/N/Wheels.lean) |
| Rule out the two rotations together | [Bits](lean/N/Bits.lean), [StarPair](lean/StarPair.lean) |

## Statement audit

[Independent.stars](lean/Fidelity.lean) quantifies over an endpoint map on 100 edges and 47 vertices. It requires distinct deleted vertices, no loops and no repeated unordered pair. The rim vertices have labels 0 through 4. The two families of complete graphs occupy 5 through 24 and 25 through 44. The final two labels are the deleted vertices.

Each deletion removes exactly the edges incident to its vertex. Every nonempty vertex set must induce fewer edges of each color than its size. This is the forest criterion. Each separate decomposition also requires each color to meet every nontrivial cut of the remaining vertices. The two decompositions have independent color functions. The last clause rules out a single color function satisfying even the forest conditions for both deletions.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 28 named results. Leanchecker [replayed all 12 modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 2,969 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
