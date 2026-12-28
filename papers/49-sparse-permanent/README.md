# A threshold for perfect matching counts modulo odd primes

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Let $M$ count perfect matchings in the random balanced bipartite graph with $n$ vertices in each part and edge probability $p$. For each fixed odd prime $q$, the law of $M$ modulo $q$ approaches uniformity when $n\min(p,1-p)/\log n$ tends to infinity. When $np\le (\log n)/4$ eventually, the residue tends to zero in probability. This identifies the threshold scale on the sparse side. The critical constant and window remain open.

## Proof guide

After exposing all but one column, each row gives a vector of coefficients in the expansion of the maximal permanents. Two equal vectors let us merge rows. The key estimate uses a nonzero minor to choose several vectors. Their translations cannot form a full parallelogram in the support of the row vectors. This forces a loss in a Fourier average, large enough to offset the cost of repeatedly merging rows.

| Step | Lean files |
| --- | --- |
| Matrix and bipartite graph statements | [SparsePermanent](lean/SparsePermanent.lean), [Fidelity](lean/Fidelity.lean) |
| Finite probability, matrix operations and laws of differences | [Base](lean/E/Base.lean), [Mean](lean/E/Mean.lean), [Dist](lean/E/Dist.lean), [Fiber](lean/E/Fiber.lean), [Mix](lean/E/Mix.lean), [Product](lean/E/Product.lean) |
| Permanent expansions, four translates and row merging | [Features](lean/E/Features.lean), [Merge](lean/E/Merge.lean) |
| Orthogonality, squared differences and the gain from a minor | [Transform](lean/E/Transform.lean), [Gain](lean/E/Gain.lean) |
| Pointwise Fourier estimate and products of coefficients | [Envelope](lean/E/Envelope.lean), [Character](lean/E/Character.lean) |
| Rectangular failure and the centered square law | [Rect](lean/E/Rect.lean), [Scalar](lean/E/Scalar.lean), [Square](lean/E/Square.lean) |
| Collision bound, recurrence and induction | [Bound](lean/E/Bound.lean), [Step](lean/E/Step.lean), [Potential](lean/E/Potential.lean), [Uniform](lean/E/Uniform.lean) |
| Bernoulli laws, matching counts, isolated vertices and both limits | [Coin](lean/E/Coin.lean), [Graph](lean/E/Graph.lean), [Empty](lean/E/Empty.lean), [Threshold](lean/E/Threshold.lean) |

## Statement audit

The theorem `Independent.sparse_permanent` expands the product law over all matrices and tests the permutation sum directly. The field may vary. Every entry has its own nonnegative normalized mass function. The atom bound and the modulus bound on the Fourier coefficient of every nontrivial additive character use the same positive parameter $t$. The bound $8192(1+\log n)/(nt)$ holds for every target and every $n>1$. The proof uses column indexing internally. `Expo.estimate` uses transposition to check the final indexing.

The graph law sums over all Boolean incidence arrays with the product of edge and nonedge probabilities. The filter tests every permutation once and counts it exactly when all selected entries are true. The cast to the prime field reduces this integer count modulo $q$. The constant in the upper estimate precedes the size, probability and target quantifiers. Both asymptotic statements use limits of real probabilities. The upper hypothesis forces the parameters to be strictly between zero and one eventually and allows a different target at each size. The lower hypothesis gives the necessary upper bound on the probability parameter eventually.

## Verification

The proof uses Lean 4.35.0 with the pinned Mathlib revision. In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom report](lean/audit.txt) covers all 149 named results. Leanchecker [replayed all 25 project modules](lean/local-replay.txt). The [export with one root](lean/single.txt) contains all 149 results in the dependency closure of `Independent.sparse_permanent`. Nanoda checked the [full export](lean/external.txt) and the [export from a fresh project build](lean/fresh.txt) with the same pinned dependencies. Both contain 25,217 theorems including dependencies and agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex to typeset the manuscript. This unsigned draft awaits human review.
