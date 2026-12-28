# An additive list bound for intersections of matroids

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Give each element its own list of allowable colors. If matroid $i$ admits a coloring with $q_i$ colors, **lists of size $1+\sum_i(q_i-1)$ always suffice for a common coloring**. The matroids can be arbitrary and the separate partitions need not agree.

This proves the list bound suggested in [Aharoni, Berger, Guo and Kotlar, §2](https://doi.org/10.1007/s00493-025-00178-8). [Aharoni, Berger, Joó, Kotlar and Ziv](https://arxiv.org/abs/2612.35205v1) give the additive bound for ordinary coloring. The list version uses a convex function specific to each element. Its successive differences encode the colors available to that element.

## Proof guide

| Step | Lean sources |
| --- | --- |
| Turn a set with no sinks into a permutation with unique outgoing arcs | [Graph](lean/N/Graph.lean) |
| Force a move from a dependent color class and justify every simultaneous replacement | [Exchange](lean/N/Exchange.lean) |
| Bound the potential and prove the strict inequality for each changed position | [Convex](lean/N/Convex.lean) |
| Cancel the linear terms using the common old color and the permutation | [Gain](lean/N/Gain.lean) |
| Prove termination for every legal rule using a batch of independence answers per round | [Protocol](lean/N/Protocol.lean) |
| Compress the lists, decode a common coloring and verify the bounds | [Palette](lean/N/Palette.lean), [CommonLists](lean/CommonLists.lean), [Fidelity](lean/Fidelity.lean) |

## Statement audit

[Independent.resolution](lean/Fidelity.lean) uses $d_i=q_i-1$. The input has a separate function into $\mathrm{Fin}(d_i+1)$ for each matroid. Every fiber must be independent in that matroid. The output is one function into the ordered palette. Each element receives a member of its finite list and every fiber is independent in every matroid. With $k\ge 1$ and $q_i\le K$, the theorem also bounds the required list size by $kK$.

[Independent.protocol](lean/Fidelity.lean) fixes the transition and output rules before quantifying over all matroid families and starting partitions. Write $n=|E|$ and $D=\sum_i d_i$. Each of $nD(2n(D+1)+1)$ rounds uses one table indexed by a matroid and an ordered pair of elements, a total of $kn^2$ answers per round. Each answer tests a single replacement. This is a bound on oracle queries given the separate colorings. It makes no claim about machine time or the cost of obtaining those colorings.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 20 named results. Leanchecker [replayed all eight modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 4,369 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
