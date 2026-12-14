# Counting two-edge-colorings without a monochromatic three-edge star

[Paper](main.pdf) · [LaTeX](main.tex) · [Lean sources](../../verified/Stars/) · [Proof audit](../../verified/audit.txt) · [Enumeration](verification.txt)

The first conjecture in [Section 7 of Colucci, Győri and Methuku](https://arxiv.org/pdf/1903.04541#page=13) asks for the exponential growth rate of the largest possible number of legal edge-colorings. The colors are labeled. A star is forbidden even if its leaves are adjacent. Let $N(G)$ count the valid colorings of a graph $G$ on $n$ vertices, let $M(n)$ be the maximum count at that order, and let $b(G)$ count vertices outside components isomorphic to $K_{3,3}$.

| Result | Statement | Principal Lean declarations |
| --- | --- | --- |
| Theorem 1 | $N(G)^6 \le 102^n$ with equality precisely for disjoint unions of $K_{3,3}$. Hence $M(6k)=102^k$ and $M(n)^{1/n}$ tends to $102^{1/6}$. | `Host.sharp_upper`, `Host.equality`, `exact_multiple`, `growth` |
| Theorem 2 | $N(G)^6 \le 102^n(997/1000)^{b(G)}$. Taking sixth roots gives the earlier factor $2499/2500$ per exceptional vertex. | `Host.stability`, `Host.stability_original` |
| Theorem 3 | For $n\ge494$, every maximizer on $n+6$ vertices consists of a maximizer on $n$ vertices and a separate $K_{3,3}$. The converse holds and $M(n+6)=102M(n)$. | `Host.has_block`, `Host.extremizers`, `recurrence` |

The paper proves all three results without a graph search. The threshold 494 suffices. Its optimality is not asserted.

## Proof review

The [audit](../../verified/Audit.lean) prints the graph and coloring definitions, checks the theorem signatures and reports the axiom dependencies of 31 declarations. It then visits all 298 theorem declarations in the 29 proof modules, including private lemmas and automatically generated helpers. It fails if any proof uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`. All names below belong to the `Stars` namespace.

| Step | Argument | Lean files |
| --- | --- | --- |
| §1. Graph model | An unordered pair determines its edge. Three incident edges of one color give three distinct leaves, and conversely. | [Graph](../../verified/Stars/Graph.lean), [Count](../../verified/Stars/Count.lean), [Forbidden](../../verified/Stars/Forbidden.lean) |
| §2. Reduction | A degree-four vertex forces the deleted color. A minimal spanning subgraph preserves the count inequality throughout the interval of supersets. Every missing edge meets a vertex of degree at most two there. | [Deletion](../../verified/Stars/Deletion.lean), [Reduction](../../verified/Stars/Reduction.lean) |
| §2. Sign identity | Averaging the same incidence product first over vertices and then over edges gives the spin formula. | [Average](../../verified/Stars/Average.lean), [Transform](../../verified/Stars/Transform.lean), [Identity](../../verified/Stars/Identity.lean) |
| §3. Double cover | Condition on relative signs. Mixed edges have constant weight, and only even edge sets survive averaging. | [Weights](../../verified/Stars/Weights.lean), [Cover](../../verified/Stars/Cover.lean) |
| §3. Product bound | Each sign occurs at most three times. Conditional cubic means and the four degree cases yield the bound 272/243 for the third moment. | [Holder](../../verified/Stars/Holder.lean), [Moments](../../verified/Stars/Moments.lean), [Spin](../../verified/Stars/Spin.lean), [Bound](../../verified/Stars/Bound.lean) |
| §§1, 3. Sharpness and growth | A block has 102 colorings. Copies and isolates give a lower bound for every order. Taking roots proves convergence. | [Block](../../verified/Stars/Block.lean), [Copies](../../verified/Stars/Copies.lean), [Rate](../../verified/Stars/Rate.lean) |
| §4. Strict loss | On a sign flip, the two configurations have weight ratio at most four. Pairing them yields the factor 993/1000, even with dependencies between different steps. | [Factors](../../verified/Stars/Factors.lean), [Smoothing](../../verified/Stars/Smoothing.lean), [Loss](../../verified/Stars/Loss.lean) |
| §§4–5. Counting exceptions | A maximal set of disjoint open neighborhoods covers every eligible vertex within two steps. The proof tracks deleted edges back to the original graph. | [Packing](../../verified/Stars/Packing.lean), [Charge](../../verified/Stars/Charge.lean) |
| §5. Stability and equality | The losses combine to give a factor of 997/1000 per exception in the sixth power. Block removal and multiplication give the reverse implication for equality. | [Stability](../../verified/Stars/Stability.lean), [Union](../../verified/Stars/Union.lean), [Isomorphism](../../verified/Stars/Isomorphism.lean), [Component](../../verified/Stars/Component.lean), [Equality](../../verified/Stars/Equality.lean) |
| §6. Recurrence | Counts 194 and 450 give witnesses in all six residue classes. Every maximizing graph of order at least 500 has a block, and deleting it leaves a maximizer. | [Witness](../../verified/Stars/Witness.lean), [Recurrence](../../verified/Stars/Recurrence.lean) |

The direct sharp bound uses induction to repeat the forced-edge deletion. The stronger stability proof uses the minimal spanning subgraph from Lemma 4. In the double cover calculation the written proof divides the factors on the negative class by $10/9$, while Lean retains their common scale. For the three small graphs the paper counts by hand, while Lean evaluates all assignments by kernel reduction. The Python and C++ checks below are separate from both proofs.

## Prior work and scope

The authors of the question already identified the candidate graph and gave the degree reduction. The double-cover and bipartite partition-function inequalities have established precedents, cited in the paper. The contribution to assess is the exact conversion of the degree-three coloring constraints into a spin sum on the induced graph, together with the sharp bound and the quantitative argument for stability and eventual recurrence. Searches by title, authors, forbidden graph, constant, and citing papers found no earlier direct solution as of 14 December 2026. The citation search was incomplete. Priority remains open to correction.

This is an AI-generated draft. No independent human review or journal acceptance is claimed. For the kernel checks, see the [reproduction instructions](../../verified/).

## Build the PDF

From this directory run `pdflatex -halt-on-error main.tex` three times with TeX Live, amsart, Latin Modern, microtype, xcolor, booktabs and hyperref installed.

## Reproduce the enumeration

The reference run used geng from [nauty 2.9.1](https://pallini.di.uniroma1.it/), Bash and GCC with C++17 and 128-bit integer support. Use a headerless graph6 stream, which is the default for geng. Run from `papers/10-stars/` in the repository or unpacked archive.

~~~sh
bash checks/run.sh
~~~

If the generator is outside PATH or installed as nauty-geng, supply the path or command name. For example,

~~~sh
GENG=nauty-geng CXX=g++ bash checks/run.sh
~~~

The script stops on an error. It compares the first six columns against checks/expected.txt. The last column depends on the labeling or generation order. The recorded output is in verification.txt. Columns in the enumeration are

1. number of vertices,
2. number of nonisomorphic input graphs,
3. number of those graphs with maximum degree at most three,
4. maximum number of valid colorings,
5. number of input graphs attaining that maximum,
6. number of input graphs attaining the real upper bound 102^(n/6),
7. one maximizing graph in graph6 format.

For orders 1 through 11 the generator uses maximum degree four. For orders 12 through 14 it uses maximum degree three. The latter suffices for the value of the maximum by Section 2, though its tie count refers only to that class. In total the run checks 1,605,378 graphs, counting isomorphic graphs once. It compares direct assignment against the even-subgraph formula on 626,281 subcubic graphs. The direct algorithm branches on the colors of constrained edges and factors out edges whose endpoints both have degree at most two. The second algorithm chooses the non-tree edges of an even subgraph and forces its tree edges by parity.

The C++ program tests the sharp bound and equality characterization using sixth powers. It also checks the slightly stronger finite inequality `1000 N(G)^6 <= (1000 - 3 b(G)) 102^n`. Bernoulli’s inequality implies that this check suffices for Theorem 2 on the tested graphs. The linear expression can become negative for large orders. The general proof uses the exponential factor in Theorem 2.
