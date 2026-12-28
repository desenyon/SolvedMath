# Coherent forest colorings for two single-edge deletions

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Suppose deleting either of two specified edges leaves a graph whose edges can be colored with $k$ colors so that each class is a forest. A single coloring works after either deletion. The two input colorings may differ everywhere.

This answers the first part of [Section 7, Problem 3](https://arxiv.org/pdf/2612.26857v1#page=23) of Bérczi, Chandrasekaran, Király and Szabo for all $k\ge3$. Their Theorem 1.5 proves the case of two colors. The proof here includes that case and uses it to shorten walks of exchanges for arbitrary $k$. The separate question about deletions of vertex stars is outside the statement.

## Proof guide

| Step | Lean sources |
| --- | --- |
| Count induced edges and find a vertex of low degree | [Count](lean/N/Count.lean), [Star](lean/N/Star.lean) |
| Choose a pair safe for both graphs and split it off | [Safe](lean/N/Safe.lean), [Split](lean/N/Split.lean) |
| Lift the coloring and prove the two-color lemma by induction | [Lift](lean/N/Lift.lean), [Three](lean/N/Three.lean), [Pair](lean/N/Pair.lean) |
| Locate individual exchanges in minimal tight sets and count edges in their union | [Block](lean/N/Block.lean), [Span](lean/N/Span.lean) |
| Find a walk from the uncolored edge to an available color | [Walk](lean/N/Walk.lean) |
| Either finish on two classes or identify a common tight vertex set | [Duo](lean/N/Duo.lean), [Core](lean/N/Core.lean) |
| Force the first exchange and preserve the part of the walk outside the set | [Glue](lean/N/Glue.lean), [Inside](lean/N/Inside.lean), [Repaint](lean/N/Repaint.lean), [Route](lean/N/Route.lean) |
| Shorten a walk starting with the distinguished color | [Coherent](lean/Coherent.lean) |

## Statement audit

[Independent.singleton](lean/Fidelity.lean) uses an arbitrary map from finite edge labels to pairs of vertices. Parallel edges retain their labels. The two specified edges may coincide. A forest is defined by the presence of a leaf with a nonloop edge in every nonempty edge subset. [Independent.density](lean/Fidelity.lean) proves the equivalence with the induced edge count used throughout the argument.

The hypotheses quantify over two separate colorings. The conclusion uses the same function for both deletions, with the same palette size. The proof imposes no simplicity, rank, connectivity or spanning assumptions. The colors on the two deleted edges need not coincide.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 61 named results. Leanchecker [replayed all 18 modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 4,983 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
