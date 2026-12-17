# The weighted directed-triangle bound through nine vertices

Private Lean research checkpoint, 17 December 2026. **The unrestricted Caccetta–Häggkvist triangle problem remains open in this work.** This guide explains a finite result and how to check it. No paper or priority claim accompanies it.

## The statement

[Triangle.Strict.nine_bound](nine/Ten.lean) holds for every nonempty triangle-free oriented graph on at most nine vertices and every choice of positive integer vertex weights $w$. There is a vertex $v$ with
$$
3w(O_v)+w_v\le w(V),
$$
where $O_v$ is the set of successors and $w(S)$ denotes the total weight in $S$. Setting all weights to one gives a vertex of outdegree strictly below one third of the order.

[Triangle.TriangleCase](Triangle.lean) asks whether every nonempty oriented graph with minimum outdegree at least a third of its order contains a directed triangle. This is the length-three case of [Grzesik, Jaworska and Kuc, Conjecture 1.1 on page 1](https://arxiv.org/pdf/2611.22909#page=1). Loops and opposite pairs already give shorter cycles in general digraphs. The hypothesis only concerns outdegrees.

[Triangle.Strict.triangle_iff_ten](nine/Ten.lean) reduces this unrestricted assertion to excluding every triangle-free member of a structured class at orders **ten and above**. It leaves infinitely many orders to handle. The lower bound of ten concerns the weighted obstruction chosen in the reduction.

## How the nine-vertex proof works

1. Write $M=3A+I-J$ with adjacency matrix $A$, identity $I$ and all-ones matrix $J$. A weighted obstruction has positive integer weights $w$ with $Mw>0$ in every coordinate. Among triangle-free obstructions minimize the number of vertices and then maximize the number of arcs. The [weighted reduction](weighted.md) and [local inequalities](local-bounds.md) give stringent conditions on this graph. They draw on [OpenAI's second-neighborhood result](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md). The [eight-vertex proof](eight.md) forces order at least nine. A vertex with one successor or one predecessor already forces order at least ten.
2. At order nine, [Anchor](nine/Anchor.lean) starts with the transitive triple $0\to1\to2$, $0\to2$. The directed squares $0\to1\to3\to4\to0$ and $1\to2\to6\to5\to1$ pin four more vertices. Orientation and triangle-freeness imply that the seven labels are distinct. The last two labels complete the graph. [Geometry](nine/Geometry.lean) provides implications about edges and two-step paths, including reverse three-step paths for edges and paths in both directions for nonadjacent pairs. Both minimum degrees are at least two.
3. [Nine.hits](nine/Pigeon.lean) applies at every order under the signed implication $Mz\ge0\Rightarrow z\ge0$. For each $S$ of size $3k+1$, some vertex sends at least $k+1$ edges into $S$. Indeed, if every vertex sent at most $k$, the negative indicator of $S$ would have nonnegative image. At order nine use sets of size four and seven, in both directions. Each qualifying vertex must send an edge outside every chosen set of $k$ exceptions in $S$.
4. The geometric and subset implications lead to a contradiction. [Rules](nine/Rules.lean), [Emit](nine/Emit.lean), [Driver](nine/Driver.lean) and [Refutation](nine/Refutation.lean) turn an untrusted [trace](nine/nine.trace) into ordinary Lean proofs. Each clause takes the complements of its literals as hypotheses and proves false. Applying earlier clauses with all but one hypothesis supplied forces the remaining literal. The final theorem `Triangle.Strict.Nine.Proof.empty` proves `Board → False` without any literal hypotheses. Each starting rule is an application of a proved lemma about the graph. The solver's verdict and completeness of a search are never assumed.
5. [Ten](nine/Ten.lean) applies this contradiction to the chosen graph. Any failure of the displayed bound through order nine would give such a graph of order at most nine, which completes the finite proof.

## Replay

For the combined project see [the current instructions](README.md).
