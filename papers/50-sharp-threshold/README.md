# A sharp threshold for permanent universality over prime fields

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Fix an odd prime $q$. Let $X$ have independent entries in $\mathbb F_q$. For every fixed $\varepsilon>0$, if each entry takes each value with probability at most $1-(1+\varepsilon)\log n/n$, the law of the permanent tends to uniformity. The estimate holds uniformly over all the entry laws.

For a bipartite graph with $n$ vertices on each side and independent edges of probability $p$, this gives uniform residues for the number of perfect matchings when $n\min(p,1-p)\ge (1+\varepsilon)\log n$. If $\log n-np$ tends to infinity, the residue tends to zero in probability. Thus the leading constant one is sharp. The theorem leaves the critical window and the upper limit for arbitrarily slowly diverging additive slack open.

## Proof guide

The proof exposes a column and studies the coefficients of all maximal permanents. Equality of two coefficient vectors permits a row merger. Each row carries a weight that tracks how much randomness a merger preserves. An additive relation among four coefficient vectors forces a whole family of smaller permanents to vanish. This lets us pay for the diagonal in a collision estimate only while the rectangle is nearly square. The final comparison uses two different estimates for the probability of increasing the excess of rows over columns.

| Step | Lean files |
| --- | --- |
| Full statements and independent expansion | [SharpThreshold](lean/SharpThreshold.lean), [Fidelity](lean/Fidelity.lean) |
| Finite distributions, products, permutations and row differences | [Base](lean/E/Base.lean), [Mean](lean/E/Mean.lean), [Dist](lean/E/Dist.lean), [Mix](lean/E/Mix.lean), [Fiber](lean/E/Fiber.lean), [Product](lean/E/Product.lean) |
| Coefficient vectors, row mergers and the cost of translations | [Features](lean/E/Features.lean), [Merge](lean/E/Merge.lean), [Transform](lean/E/Transform.lean), [Gain](lean/E/Gain.lean) |
| Counting additive relations and deleting three rows | [PairSum](lean/E/PairSum.lean), [Energy](lean/E/Energy.lean), [Three](lean/E/Three.lean), [Deletion](lean/E/Deletion.lean) |
| Character averages and concentration outside a minor | [Character](lean/E/Character.lean), [Probe](lean/E/Probe.lean), [Spread](lean/E/Spread.lean), [Flat](lean/E/Flat.lean) |
| Fourier estimates for both ranges of excess and for squares | [Large](lean/E/Large.lean), [Short](lean/E/Short.lean), [Layer](lean/E/Layer.lean), [Laws](lean/E/Laws.lean), [Scalar](lean/E/Scalar.lean), [Column](lean/E/Column.lean) |
| Weights, loss under merging and the recurrence | [Size](lean/E/Size.lean), [Cap](lean/E/Cap.lean), [Contraction](lean/E/Contraction.lean), [Step](lean/E/Step.lean), [Recur](lean/E/Recur.lean) |
| Comparison function and bounds for the induction | [Slope](lean/E/Slope.lean), [Drift](lean/E/Drift.lean), [Wall](lean/E/Wall.lean), [Buffer](lean/E/Buffer.lean), [Budget](lean/E/Budget.lean) |
| Two-point reduction, atom bounds, rescaling and induction | [Extremal](lean/E/Extremal.lean), [Atom](lean/E/Atom.lean), [Scale](lean/E/Scale.lean), [Reduction](lean/E/Reduction.lean), [Induct](lean/E/Induct.lean) |
| Choice of parameters and vanishing error | [Parameters](lean/E/Parameters.lean), [Vanish](lean/E/Vanish.lean) |
| Boolean arrays, isolation, prime fields and limits | [Coin](lean/E/Coin.lean), [Graph](lean/E/Graph.lean), [Empty](lean/E/Empty.lean), [Prime](lean/E/Prime.lean), [Below](lean/E/Below.lean) |

## Statement audit

The printed statement of `Independent.sharp_threshold` fixes a prime $q>2$ before all error tolerances and limits. For each positive relative slack and each positive tolerance, the size threshold precedes every choice of the normalized entry laws and the target. The sum runs over all matrices, with product weights and the unsigned sum over all permutations. `Expo.matrix_near` uses invariance of the permanent under transposition to check the index convention. No identical distribution, symmetry, support or Fourier assumption appears in the conclusion.

The graph law sums over all Boolean arrays. Each permutation is counted once if all its edges are present. The count is a natural number before the cast to the prime field. The formal upper limit permits a target that varies with the size. Its inequality forces both edge and nonedge probabilities to be positive eventually. The lower limits require nonnegative parameters and force them below one eventually. The last conjunct gives the fixed relative gap below the threshold explicitly. Finite initial terms do not affect the limits.

## Verification

The proof uses Lean 4.35.0 with the pinned Mathlib revision. In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom report](lean/audit.txt) covers all 274 named results. Leanchecker [replayed all 48 project modules](lean/local-replay.txt). The [export with one root](lean/single.txt) contains all 274 results in the dependency closure of `Independent.sharp_threshold`. Nanoda checked the [full export](lean/external.txt) and the [export from a fresh project build](lean/fresh.txt) with the same pinned dependencies. Both contain 25,759 theorems including dependencies and agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex to typeset the manuscript. This unsigned draft awaits human review.
