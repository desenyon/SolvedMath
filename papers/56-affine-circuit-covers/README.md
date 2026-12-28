# Nearly quadratic circuit covers in binary matroids of covering number two

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

[Bérczi and Schwarcz, Question 3](https://arxiv.org/pdf/2302.01445v1#page=19) asks whether a graph with at most a function of the covering number times the rank in edges can cover every circuit. The answer is negative even for binary matroids of covering number two. For every integer $d\ge 2$ the examples require at least $n^{2-2/(d+1)}$ edges, for unbounded ground set sizes $n$.

Every unit-capacity partition reduction of the same examples has a class of size at least $n^{1-2/(d+1)}$. This disproves [Conjectures 2 and 3 on partition reductions](https://berkri.web.elte.hu/memmorg/index.php/open-problems/reductions-to-partition-matroids/).

## Proof guide

| Step | Lean source |
| --- | --- |
| Derive the two-set partition criterion by minimizing the overlap | [Cover](lean/N/Cover.lean) |
| Construct the represented matroid and describe independence in the quotient | [Space](lean/N/Space.lean) |
| Translate a large independent set and average its intersections | [Shift](lean/N/Shift.lean) |
| Bound the degrees of products of polynomial functions | [Low](lean/N/Low.lean) |
| Split monomials into a residue and a carry and exclude the largest digit vector | [Digit](lean/N/Digit.lean) |
| Count spanning functions by induction using Frobenius powers | [Carry](lean/N/Carry.lean) |
| Apply the count to the translation-invariant span of line indicators | [Family](lean/N/Family.lean) |
| Restrict scalars to the binary field and extract distinct edges from line circuits | [Lines](lean/N/Lines.lean) |
| Count pairs with a common color and establish the finite parameter bounds | [Reduction](lean/N/Reduction.lean) |
| Combine the bounds on a single matroid | [LineCovers](lean/LineCovers.lean) |

## Statement audit

[Independent.lower_bounds](lean/Fidelity.lean) uses $q=(2^{d+2})^s$ and $n=q^{d+1}$, with the explicit lower threshold on $s$ from Theorem 1. The points are tuples over the field of order $q$. Independence on every subset agrees with linear independence over the field of two elements. Two independent sets cover the ground set and the whole set is dependent.

The graph condition asks that each circuit contain a distinct pair in the relation. Orient each edge once to get exactly one ordered pair per edge. The partition condition ranges over arbitrary class maps and requires independence of every partial transversal. The final clause supplies two bases covering the ground set. Any graph with at most $sn$ edges misses a circuit even if edges are allowed anywhere in their union. This rules out property (R) in Section 3 of Bérczi and Schwarcz. The two bases need not be disjoint.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 54 named results. Leanchecker [replayed all 11 modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 15,905 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
