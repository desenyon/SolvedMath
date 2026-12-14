# Counting two-edge-colorings without a monochromatic three-edge star

[Paper](main.pdf) · [LaTeX](main.tex) · [Lean sources](../../verified/Stars/) · [Proof audit](../../verified/audit.txt) · [Enumeration](verification.txt)

The first conjecture in [Section 7 of Colucci, Győri and Methuku](https://arxiv.org/pdf/1903.04541#page=13) asks for the exponential growth rate of the largest possible number of legal edge-colorings. The colors are labeled. A star is forbidden even if its leaves are adjacent. Theorem 1 proves the sharp bound on every finite simple graph, attains it for every order divisible by six and obtains the proposed limit.

## Proof review

| Step | Check against the mathematical statement | Lean proof |
| --- | --- | --- |
| Definitions | The endpoint maps forbid loops and parallel edges. The count filters all Boolean assignments by the two incidence bounds at every vertex. | [Graph](../../verified/Stars/Graph.lean), [Count](../../verified/Stars/Count.lean) |
| Reduction | Removing a forced edge gives an injection. The two assignments differing on that edge cannot both work. A vertex of degree five has no legal assignment. | [Deletion](../../verified/Stars/Deletion.lean) |
| Local cancellation | The eight triples give precisely the indicator. Averaging the same product in two orders converts the edge count into vertex signs. The formal argument uses the factored calculation in Section 4, so it does not need to enumerate cycles. | [Transform](../../verified/Stars/Transform.lean), [Identity](../../verified/Stars/Identity.lean) |
| Double cover | Condition on the relative signs. Mixed edges have a constant weight. Sign reversal kills the terms of odd incidence and the surviving terms give the comparison in the required direction. | [Weights](../../verified/Stars/Weights.lean), [Cover](../../verified/Stars/Cover.lean) |
| Product inequality | Each sign occurs at most three times. Normalizing by the conditional cubic means gives the Hölder step. The four possible degrees give the upper bound 272/243 for the third moment. | [Holder](../../verified/Stars/Holder.lean), [Moments](../../verified/Stars/Moments.lean), [Spin](../../verified/Stars/Spin.lean) |
| Upper bound | The sixth power absorbs the square and cube roots. At degree three the constant is exactly 102. Lower degrees contribute at most 64. Strong induction handles all edge sets. | [Bound](../../verified/Stars/Bound.lean) |
| Sharpness | The kernel counts 102 legal matrices out of 512. The paper also computes the count by inclusion-exclusion. The proof factors assignments over disjoint copies with any number of isolates. | [Block](../../verified/Stars/Block.lean), [Copies](../../verified/Stars/Copies.lean) |
| Maximum and limit | A bounded nonempty set of natural counts has an attained maximum. Taking roots of the two bounds squeezes the entire sequence, including the five residue classes other than zero. | [Rate](../../verified/Stars/Rate.lean) |

The earlier working draft went further. Its proposed stability estimate, converse equality characterization and eventual recurrence have no general Lean certificate here. They are outside Theorem 1. Some finite diagnostics in the code also test these stronger predictions. The proof of Theorem 1 uses none of the enumeration.

## Prior work and scope

The authors of the question already identified the candidate graph and gave the degree reduction. The double-cover and bipartite partition-function inequalities have established precedents, cited in the paper. The contribution to assess is the exact conversion of the degree-three coloring constraints into a spin sum on the induced graph, together with the resulting sharp bound. Searches by title, authors, forbidden graph, constant, and citing papers found no earlier direct solution as of 14 December 2026. The citation search was incomplete. Priority remains open to correction.

This is an AI-generated draft. No independent human review or journal acceptance is claimed. For the kernel checks, see the [reproduction instructions](../../verified/).

## Build the PDF

From this directory run `pdflatex -halt-on-error main.tex` three times with TeX Live, amsart, Latin Modern, microtype, booktabs and hyperref installed.

## Reproduce the enumeration

The reference run used geng from [nauty 2.9.1](https://pallini.di.uniroma1.it/), Bash and GCC with C++17 and 128-bit integer support. Use a headerless graph6 stream, which is the default for geng. Run from the unpacked directory.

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

The C++ program tests the sharp bound and equality characterization using sixth powers. It also checks the slightly stronger finite inequality 2500 N(G)^6 <= (2500 - 6 b(G)) 102^n. Here b(G) counts vertices outside complete bipartite K3,3 components. No extension of this stronger finite check to all n is claimed.
