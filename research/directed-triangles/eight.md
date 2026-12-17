# A weighted eight-vertex theorem for directed triangles

Private Lean research checkpoint, 17 December 2026. **The unrestricted Caccetta–Häggkvist triangle problem remains open in this work.** This is a guide to the proofs and diagnostics. No paper or priority claim accompanies the checkpoint.

## What is proved

[Triangle.Strict.eight_infeasible](sides/Nine.lean) proves the following for **every nonempty triangle-free oriented graph on at most eight vertices**. Given arbitrary positive integer weights $w$, some vertex $v$ satisfies
$$
3w(O_v)+w_v\le w(V).
$$
Here $O_v$ is its set of successors and $w(S)$ is the sum of the weights in $S$. We write $I_v$ for the predecessors and $N_v$ for the remaining vertices other than $v$.

[Triangle.Strict.triangle_iff_limited](sides/Frontier.lean) is an equivalence with [Triangle.TriangleCase](Triangle.lean). The latter asks whether minimum outdegree at least one third of the order of a nonempty oriented graph forces a directed triangle. This is the length-three case of [Grzesik, Jaworska and Kuc, Conjecture 1.1 on page 1](https://arxiv.org/pdf/2611.22909#page=1). Shorter cycles already handle loops and opposite pairs in a general digraph. No indegree constraint is part of the original hypothesis.

The open step is to rule out every triangle-free graph in the reduced class, including those at arbitrarily large orders. As in the [weighted reduction](weighted.md), if the conjecture fails, minimize the order of a weighted obstruction and then maximize its arcs. Such a choice must have at least nine vertices. The previously proved [local restrictions](local-bounds.md) still apply. In particular, with $M=3A+I-J$ for adjacency matrix $A$, identity $I$ and all-ones matrix $J$, the implication $Mw\ge0\Rightarrow w\ge0$ holds even on signed integer vectors. There are two positive integer systems $p,q$ of equal total $W$ satisfying $Mp=M^Tq=a\mathbf1$ for a positive integer $a$. The new proof strengthens the bound on $D=\sum_i\max(0,q_i-p_i)$ to
$$
(n-4)a\le(n-5)D.
$$
If a vertex has only one successor, the earlier bound $5D\ge9a$ suffices. Otherwise the extra successor lowers the possible indegree and hence the cost in the simultaneous perturbation from [Gap](bounds/Gap.lean). That argument uses [OpenAI's second-neighborhood theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md) through the weighted score tests. These are conditions on the minimum weighted obstruction with maximized arcs.

## Why a single-successor pair needs ten vertices

Suppose $O_x=\{y\}$. Then $I_y=\{x\}$, and the other vertices split into $L=I_x$ and $U=O_y=N_x$. Put $T=p(L)$, $Z=p(U)$, $r=W+a-3p_x-T$ and $s=3T+Z-W-a$. [Sides](sides/Sides.lean) gives $r=s+4a$, $0\le s<r\le Z<T$. The vertices of $L$ sending at least one edge into $U$ have total weight at least $r/2$. This follows by applying the proper-set bound to their complement in $L$.

For each $v\in U$, let $g_v=p(L\setminus O_v)$. A set $S\subseteq U$ covers the cross-edge targets when every such target lies in $S$ or sends an edge into $S$. No directed triangle is allowed. Hence a cross-edge source must be missed by at least one member of $S$. [CoverCost](sides/CoverCost.lean) and [SinkCost](sides/SinkCost.lean) use
$$
r\le 2\sum_{v\in S}g_v,\qquad 3g_v=s-Z+p_v+3p(O_v\cap U).
$$
The internal sinks of $U$ cannot cover every target. Thus some target $u$ has a successor $v$ in $U$, and every such $v$ itself has a successor in $U$.

[TwoLayers](sides/TwoLayers.lean) and [ManyTargets](sides/ManyTargets.lean) rule out exactly one uncovered target if the sink set $S$ is nonempty. Let $B$ consist of the members of $L$ missed by some sink, of total weight $b$. If only $u$ is uncovered, all cross-edge sources lie in $B\cup F$, where $F=I_u\cap L$. The set $F$ and all of its predecessors in $L$ are contained in $L\setminus O_u$. The proper-set bound on what is left gives $5r\le 10b+4g_u$ when $b+g_u<T$. But $3b\le s-Z+p(S)$ and $O_u\cap U$ avoids $S$ and $u$. These force $b+g_u<T$ and contradict the displayed inequality.

[Escape](sides/Escape.lean) and [FourAside](sides/FourAside.lean) finish the argument. A group of at most three would consist of the two-step path $u\to v\to w$ above. Its last vertex would be a sink, leaving only $u$ outside the sink cover. Hence $|U|\ge4$. Reversing the graph gives $|L|\ge4$.

## The order-eight argument

The formal proof uses no enumeration.

1. [EightFrame](sides/EightFrame.lean) uses the previous lower bound of eight and the pair exclusion. At order eight all indegrees and outdegrees are at least two. Some vertex $x$ has three successors, since otherwise $M$ applied to the constant vector $-1$ is nonnegative. The two non-neighbors and minimum indegree prevent a fourth successor. The successors have a sink $c$ among themselves. This follows by minimum order on the three-vertex set.
2. [Return](sides/Return.lean) rules out any edge from $N_x$ to $O_x$. If $d\to a$ with $d\in N_x$ and $a\in O_x$, write $e$ for the other non-neighbor. Each successor of $x$ sends to a non-neighbor of $x$, so $a\to e$. Its second edge must go to another successor $b$, which also sends to $e$ because $b\to d$ would close a triangle. The sink $c$ sends to both $d,e$ and is distinct from $a,b$. Hence all three successors send to $e$. If $e$ misses $d$, it must send to both predecessors of $x$. The two-step path from $d$ back to $x$ then forces one of those predecessors to have no second outgoing edge. Thus $e\to d$, another triangle.
3. [Order](sides/Order.lean) now forces $a\to b$, $a\to c$ and $b\to c$ after relabeling. Nonadjacent successors have two-step paths inside the successor set, and $c$ is a sink. One of $d,e$, say $e$, misses the other, hence sends to both predecessors of $x$.
4. [Nine](sides/Nine.lean) applies the signed order test through the earlier private-predecessor lemma. There is a predecessor of $a$ missing $b$, and a predecessor of $b$ missing $c$. These must be the two distinct predecessors of $x$. Consequently neither $a$ nor $b$ sends to $e$, so both send to $d$. A two-step path from $d$ back to $x$ closes a triangle through $a$ or $b$.

## Independent test at order nine

[checksides.py](sides/checksides.py) examines the structural conditions at orders eight and nine with integer bit sets. A directed four-cycle exists by the earlier reduction and has no chords. Fix one such cycle, sort the remaining vertices by their incidences with it and examine triangle-free orientations of the remaining pairs. Check minimum indegree and outdegree two, two non-neighbors, two-step paths for nonadjacent vertices, and a four-cycle through each edge. The resulting counts include repeated labelings.

For any subset $S$ of size $3k+1$, some vertex must send to at least $k+1$ of its members. Otherwise $M$ applied to the negative indicator of $S$ is nonnegative. This applies in reverse as well. At order nine the script finds 1,182 configurations after the structural checks. Of these, 546 pass the four-set test and 60 pass the seven-set test. None pass both. The 546 lie in 12 isomorphism classes. The [recorded output](sides/checksides.txt) includes a seven-set witness for each representative. The program also verifies a witness separately for every one of the 546 configurations. Neither the enumeration nor its coverage is a premise of any Lean result. The formal lower bound on the order is **nine**, with the nine-vertex case still to prove in Lean.

The same script checks an obstacle to extending this argument. On the residues modulo 11, put edges from each vertex to its translates by 1, 2 and 4. This graph passes both subset tests, the independent-triple test and the structural checks above. Yet applying $M$ to the constant $-1$ gives the constant $+1$, so the graph fails the full signed test. It has outdegree three and does not refute the conjecture.

## Replay

For the combined project see [the current instructions](README.md).
