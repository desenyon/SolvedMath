# The additive threshold for permanent universality

[Paper](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Fix an odd prime $q$. For independent entries in the prime field with every atom at most $1-\alpha_n$, the permanent approaches the uniform distribution uniformly over all admissible arrays if and only if $n\alpha_n-\log n\to+\infty$. Even an arbitrarily large fixed additive constant fails. One uniform row and $n-1$ sparse rows give a counterexample.

The result gives uniform residues of the number of perfect matchings for independent bipartite edges when $n\min(p,1-p)-\log n\to+\infty$. The converse for general arrays leaves the fixed-window Bernoulli law open.

## Proof guide

The two terms that determine the threshold are the loss of Fourier decay in extracting a pair of rows and the change in the number of light rows under a merger. The proof matches their coefficients. It bounds the error by a function of the row count, column count and three statistics of the row weights.

| Step | Lean entry points |
| --- | --- |
| Criterion and full expansion | [Endpoint](lean/Endpoint.lean), [Fidelity](lean/Fidelity.lean) |
| Row differences, additive relations and restrictions to minors | [Merge](lean/E/Merge.lean), [Features](lean/E/Features.lean), [Three](lean/E/Three.lean) |
| Projection, translation and fourth moments | [Pivot](lean/E/Pivot.lean), [Correlate](lean/E/Correlate.lean), [Gain](lean/E/Gain.lean), [Energy](lean/E/Energy.lean), [Sharpen](lean/E/Sharpen.lean) |
| Character estimates and choice of rates | [Extraction](lean/E/Extraction.lean), [Layer](lean/E/Layer.lean), [Column](lean/E/Column.lean), [Conditional](lean/E/Conditional.lean), [Adjusted](lean/E/Adjusted.lean) |
| Weight costs and the deletion step | [Thin](lean/E/Thin.lean), [PairFee](lean/E/PairFee.lean), [TripleFee](lean/E/TripleFee.lean), [Distinct](lean/E/Distinct.lean) |
| Comparison function | [Height](lean/E/Height.lean), [Saving](lean/E/Saving.lean), [Drift](lean/E/Drift.lean), [Transfer](lean/E/Transfer.lean), [Forecast](lean/E/Forecast.lean) |
| Reduction to two atoms, induction and limit | [Reduction](lean/E/Reduction.lean), [Induct](lean/E/Induct.lean), [Finite](lean/E/Finite.lean), [Upper](lean/E/Upper.lean) |
| Converse and graph laws | [UniformRow](lean/E/UniformRow.lean), [Obstruction](lean/E/Obstruction.lean), [Lower](lean/E/Lower.lean), [Graph](lean/E/Graph.lean), [Below](lean/E/Below.lean) |

## Statement audit

The printed type of `Independent.endpoint` fixes a prime greater than two. The size threshold may depend on the real sequence and the tolerance. It precedes the choices of probability weights and target. Each weight is nonnegative, each entry law sums to one and the cap holds for every value. At an infeasible cap the assertion at that size is vacuous. The probability uses all square arrays with product weights and an unsigned permutation sum. Transposition in `Expo.matrix_law` reconciles the two index conventions. The criterion includes both implications, with no monotonicity assumption.

The graph statement uses a separate product law on Boolean arrays. Each supported permutation contributes one to a natural number before reduction modulo the prime. The upper limit allows any sequence of target residues. The lower limit concerns zero and requires $\log n-np\to+\infty$. Both clauses require probabilities in the closed unit interval.

## Verification

With Lean 4.35.0 via Elan, Git, Bash, GNU core utilities, Python 3 and bubblewrap with user namespaces on Linux, run from a fresh checkout

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 389 named results. Leanchecker [replayed 86 modules](lean/local-replay.txt). The [single-root export](lean/single.txt) includes all 389 in the dependency closure of `Independent.endpoint`. Nanoda checked the [full export](lean/external.txt) and the [fresh build export](lean/fresh.txt) independently of the Lean kernel. These two exports use the same pinned dependencies, contain 25,968 theorems including dependencies and agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex. This unsigned draft awaits human review.
