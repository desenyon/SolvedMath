# Perfect matching counts modulo integers in random hypergraphs

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Take independent edges of size $d$ on $n=kd$ vertices, where $k,d$ are at least two. Each edge may have its own inclusion probability in a fixed interval $[t,1-t]$ with $t>0$. The number of perfect matchings tends to the uniform distribution modulo any fixed $q$ at least two for $d$ at least three. For graphs the theorem covers odd moduli. A single order threshold works for every permitted factorization, probability array and residue.

## Proof guide

The main estimate bounds the probability that every induced matching count of a given order lies in the same proper additive subgroup. The two parameters are the size of a matching and the number of extra vertices. An estimate for many extra vertices starts a recurrence that reaches one extra vertex. A second exposure then controls simultaneous vertex deletions.

| Step | Lean files |
| --- | --- |
| Independent statement and order threshold | [Fidelity](lean/Fidelity.lean), [Matchings](lean/Matchings.lean) |
| Literal product law and count | [Coins](lean/E/Coins.lean), [CountPM](lean/E/CountPM.lean) |
| Partitions and vertex exposure | [Matching](lean/E/Matching.lean), [Expose](lean/E/Expose.lean), [Slice](lean/E/Slice.lean) |
| Finite probability and smoothing | [Base](lean/E/Base.lean), [Mean](lean/E/Mean.lean), [Dist](lean/E/Dist.lean), [Bessel](lean/E/Bessel.lean), [Mix](lean/E/Mix.lean), [Push](lean/E/Push.lean) |
| Vertex differences and large excess | [Merge](lean/E/Merge.lean), [Fiber](lean/E/Fiber.lean), [Tail](lean/E/Tail.lean) |
| Isolated coordinates, four translates and collisions | [Quad](lean/E/Quad.lean), [Packing](lean/E/Packing.lean), [Count](lean/E/Count.lean), [Local](lean/E/Local.lean) |
| Uniform decay | [Recurrence](lean/E/Recurrence.lean), [Decay](lean/E/Decay.lean) |
| Vertex deletions and final distribution | [Patterns](lean/E/Patterns.lean), [Union](lean/E/Union.lean), [Exceptions](lean/E/Exceptions.lean), [Periods](lean/E/Periods.lean), [Square](lean/E/Square.lean) |

## Statement audit

The proposition in [Independent.matchings](lean/Fidelity.lean) uses only Lean and Mathlib vocabulary. The set S contains exactly the $d$-element subsets of the labeled vertices. A Boolean function on S specifies each simple hypergraph once. The product weights assign each present edge probability $p_E$ and each absent edge probability $1-p_E$. A matching is an unordered set of present edges covering every vertex exactly once. The filter tests its count in the residue ring ZMod q. The strict absolute error bound holds for every positive tolerance.

The proof uses auxiliary weights on all subsets. The lemmas Expo.restrict_mass, Expo.count_eq and Expo.distribution remove the unused entries and recover the literal weighted sum. The theorem assumes neither a prime modulus nor identical edge probabilities. The implication at $d=2$ is the only oddness condition. There is no rate claim, growing modulus, sparse limit or regularity constraint.

## Verification

The proof uses Lean 4.35.0 and the pinned Mathlib revision. From a fresh copy on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run the following commands.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 146 named results. The [local replay](lean/local-replay.txt) covers all 27 modules. The [single-root export](lean/single.txt) contains all 146 results in the proof of Independent.matchings. Nanoda checked the [full export](lean/external.txt) and the [fresh project build using the same pinned dependencies](lean/fresh.txt), including dependencies. Both exports contain 9,466 theorems and agree byte for byte. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex. The manuscript is unsigned and awaits human review.
