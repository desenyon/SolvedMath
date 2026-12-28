# Weighted painting for intersections of matroids

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Lister chooses whom to mark after seeing every earlier move. Painter must immediately select a common independent subset. Each marked element spends a token and each selected element receives one of the colors it needs.

For matroid $i$, take $q_i$ independent sets in which element $x$ appears $m_i(x)$ times. If the demand $w(x)$ is at most each $m_i(x)$, **Painter can win with $w(x)+\sum_i(q_i-m_i(x))$ tokens at $x$**. Under unit demand and separate colorings this gives $1+\sum_i(q_i-1)$ tokens per element.

The [companion draft](../60-common-lists/) treats lists given in advance and proves an oracle query bound. The present paper handles adaptive offers and multiple colors per element. It reuses the directed graph lemma and extends the exchange argument to covers with frozen occurrences. The proof is self-contained. It gives no bound on the computational cost of a response.

## Proof guide

| Step | Lean sources |
| --- | --- |
| Extract a permutation with unique outgoing arcs | [Graph](lean/N/Graph.lean) |
| Prove that simultaneously attainable earliest free occurrences form an independent set | [Slots](lean/N/Slots.lean) |
| Bound the number of skips and select a maximal response | [Reserve](lean/N/Reserve.lean) |
| Freeze the chosen occurrences and account for every missed offer | [Response](lean/N/Response.lean) |
| Construct a winning strategy with decreasing total tokens | [Game](lean/N/Game.lean), [Painting](lean/Painting.lean) |

## Statement audit

[Independent.weighted](lean/Fidelity.lean) takes a family of indexed independent sets for each matroid. Its multiplicities count occurrences by index, allowing repetitions. The horizon equals the sum of all initial tokens. [Independent.online](lean/Fidelity.lean) derives the unit-demand result from separate colorings, with no compatibility assumption on those colorings.

The independent game definition requires an answer to every nonempty marked set of unfinished elements before the next offer is quantified. The answer must be one subset independent in all matroids. All marked elements spend a token. Only selected elements reduce their demand. Exhausted tokens require zero demand, and the horizon requires every demand to be zero.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 18 named results. Leanchecker [replayed all seven modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 5,259 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
