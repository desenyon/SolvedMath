# The sharp exponent for permanent equidistribution over finite fields

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Fix an odd finite field of order $q$. Let $X_n$ be a uniform $n$ by $n$ matrix over that field. For any sequence of target values $a_n$,

$$\lim_{n\to\infty}\left|\Pr(\operatorname{per} X_n=a_n)-1/q\right|^{1/n}=1/q.$$

This answers the exponent question on [page 2 of Khodabandeh and Shinkar](https://arxiv.org/pdf/2612.20484v1#page=2). The lower bound is $q^{-n-1}$ for $n\ge2$. For each $L>1/q$ the upper bound is $C L^n$ for all sufficiently large $n$, simultaneously for every target. The constant and starting order can depend on the field and $L$.

## Proof guide

The main step estimates the probability that all maximal permanental minors of a rectangular matrix vanish. Among the vectors of minors obtained by deleting one column, a collision forces equations for a repeated column. Counting solutions gives one recurrence. Separating collisions at nonzero vectors gives a second recurrence that closes the argument.

| Step | Lean files |
| --- | --- |
| The exact limit and an independent statement using the row permutation sum | [SharpExponent](lean/SharpExponent.lean), [Fidelity](lean/Fidelity.lean) |
| Maximal minors and finite averages | [Base](lean/E/Base.lean), [Mean](lean/E/Mean.lean) |
| Counting extensions and repeated columns | [Volume](lean/E/Volume.lean), [Fibers](lean/E/Fibers.lean) |
| Collision estimates, row extension and vanishing minors one order lower | [Collision](lean/E/Collision.lean), [Profile](lean/E/Profile.lean), [Empty](lean/E/Empty.lean) |
| Repeated-column reduction and the two rectangular recurrences | [Match](lean/E/Match.lean), [Recursive](lean/E/Recursive.lean) |
| Centered indicator and the three-coordinate argument | [Score](lean/E/Score.lean), [Triple](lean/E/Triple.lean), [Erase](lean/E/Erase.lean), [Sparse](lean/E/Sparse.lean), [Start](lean/E/Start.lean) |
| Parameters, simultaneous induction, point probabilities and lower bound | [Params](lean/E/Params.lean), [Induct](lean/E/Induct.lean), [Law](lean/E/Law.lean) |

## Verification

The proof uses Lean 4.35.0 and the pinned Mathlib revision. From a fresh copy on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run the following commands.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 132 named results. The [local replay](lean/local-replay.txt) covers all 19 modules. The [single-root export](lean/single.txt) contains all 132 results in the proof of Independent.exact_exponent. Nanoda checked the [full export](lean/external.txt) and the [fresh project build using the same pinned dependencies](lean/fresh.txt), including dependencies. Both exports contain 13,055 theorems and agree byte for byte. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex. The manuscript is unsigned and awaits human review.
