# Replacing a group of vertices in the directed triangle problem

Private Lean checkpoint, 17 December 2026. **The Caccetta–Häggkvist triangle conjecture remains unresolved in this work.** These are necessary conditions for a hypothetical obstruction. There is no paper or priority claim.

[Triangle.TriangleCase](Triangle.lean) is the length-three case of [Grzesik, Jaworska and Kuc, Conjecture 1.1](https://arxiv.org/pdf/2611.22909#page=1). A nonempty finite oriented graph with minimum outdegree at least a third of its order should contain a directed triangle. In the digraph formulation loops or opposite pairs already give shorter cycles. The hypothesis is on outdegree alone.

Write $O_i,I_i,N_i$ for successors, predecessors and non-neighbors, excluding $i$. Put $M=3A+I-J$ for the adjacency matrix $A$ indexed by tails, the identity and the all-ones matrix. As in the [weighted reduction](weighted.md), minimize the order of a triangle-free orientation with a positive integer vector $w$ satisfying $Mw>0$, then maximize the number of arcs. The notation Least requires the first choice, Packed both. Such an orientation would admit positive integer vectors $p,q$, of equal total $W$, with $Mp=M^Tq=a\mathbf1$ for a positive integer $a$. Write $p(S)=\sum_{i\in S}p_i$.

[Triangle.Strict.triangle_iff_merge](merge/Merged.lean) is the resulting equivalence. It uses [MergeLimits](merge/MergeLimits.lean) for both the orientation and its reversal. It retains the [bound through order ten](ten.md) and the [single-successor restriction](cross.md). The case of order eleven with both minimum degrees at least two remains open here.

## A test using one new vertex

Let $S$ have at most two fewer vertices than the graph, and let $A_0,R$ be disjoint subsets of $S$ with no arc from $R$ to $A_0$. Keep the orientation on $S$ and add one vertex with predecessors $A_0$ and successors $R$. A new directed triangle would have to use a forbidden arc. Assign the new vertex weight $c>0$. [Least.one_vertex](merge/OneVertex.lean) and [Replacement](merge/Replacement.lean) show that at least one of the following holds.

* $3p(R)\le p(S)$.
* Some $i\in S$ satisfies $3(p(O_i\cap S)+c\,1_{i\in A_0})+p_i\le p(S)+c$.

Otherwise the new weighted graph would be a smaller obstruction. This argument uses minimality across graphs because it changes edges.

[Least.biclique](merge/Absorption.lean) applies this test to **every** set $B$ of at least two vertices. If every vertex of $B$ sends to all of $R$, then
$$
p(B)+3p(R)\le W.
$$
Indeed take $S=V\setminus B$, use $c=p(B)$ and let all vertices of $S$ that send to $B$ point to the new vertex. All surviving rows keep at least their original surplus. The test applies regardless of the degrees.

For any distinct $i,j$, [PairMass](merge/PairMass.lean) gives
$$
3p(O_i\cup O_j)\ge W+2a,\qquad 3p(O_i\setminus O_j)\ge p_j+a.
$$
The reverse inequalities for predecessor sets use $q$. On an arc $i\to j$, the private successors of $j$ relative to $i$ are all in $N_i$.

For $x\to i,x\to j$ with $i\ne j$, put $P=(O_i\cup O_j)\cap O_x$ and $D=\sum_v\max(0,q_v-p_v)$. Triangle-freeness puts the other successors in $N_x$. [PairScore](merge/PairScore.lean) combines the union estimate with the [weighted score comparison](strict/Contrast.lean) developed in the analysis of [OpenAI family 173](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md). The result is
$$
4a+\max(p_x,q_x)+|p_x-q_x|\le 3D+3p(P).
$$
In particular, if $2D<3a$, the subgraph induced by the successors of any vertex has at most one sink. The predecessor subgraph has at most one source, by reversal. This conclusion depends on the stated bound on $D$.

## When x has a single successor y

Now assume Packed. Put $L=I_x$, $U=O_y$, $T=p(L)$ and $r=W+a-3p_x-T>0$. Define $f_i=p(O_i\cap U)$ for $i\in L$.

[TwoParts](merge/TwoParts.lean) and [Reweight](merge/Reweight.lean) permit any retained subsets of $L,U$ with arbitrary nonnegative replacement weights on the second. [Retained](merge/Retained.lean) includes a general boundary estimate and the pruning test with several targets. These apply to induced subgraphs.

[Single.compress](merge/Compression.lean) replaces all targets at once. Choose $S\subseteq L$ and $H\subseteq U$ so that all arcs from $S$ to $U$ end in $H$. Take any upper bound $c$ on $f_i$ over $S$. Let $R$ consist of the vertices of $S$ that receive from every element of $H$. Then
$$
r\le c+2p(L\setminus S)\qquad\text{or}\qquad 3p(R)\le p(S).
$$
For $c>0$ use the new vertex with incoming arcs from the retained sources to $H$ and outgoing arcs to $R$. The triangle condition holds by construction. The price $c$ can be smaller than $p(H)$ because it only needs to cover each source individually. The proof treats empty $S$ and nonpositive caps separately.

[Heavy](merge/Heavy.lean) gives estimates for all thresholds. Let $B_b=\{i\in L:f_i>b\}$ and let $R_0$ receive from all of $U$ in $L$. For $b\ge0$,
$$
r\le b+2p(B_b)\qquad\text{or}\qquad 3p(R_0)+p(B_b)\le T.
$$
The first inequality always holds if $f_i$ is replaced by $3f_i$ in the definition of $B_b$. [ThresholdSum](merge/ThresholdSum.lean) sums the integer thresholds $0$ through $r-1$. [ProductBound](merge/ProductBound.lean) concludes
$$
r(r+1)\le4\sum_{i\in L} p_i\min(r,3f_i)\le12\sum_{i\in L}p_if_i.
$$
When $3p(R_0)>T$, the factors $3$ and $12$ can be replaced by $1$ and $4$. The $+1$ uses integer weights.

## Replay

For the combined project see [the current instructions](README.md).
