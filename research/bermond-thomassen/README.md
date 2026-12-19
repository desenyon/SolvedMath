# Bermond–Thomassen and missing pairs

Research checkpoint, 19 December 2026. The missing-pair bound and the maximal triangle packing bound are proved in Lean. The exact conjecture remains open here. The reductions and exchange ideas in the last section are informal.

## Exact target

For every integer $k\ge 1$, does each finite nonempty simple loopless digraph of minimum outdegree at least $2k-1$ have $k$ vertex-disjoint directed cycles? Opposite arcs are allowed and form a cycle of length two. The complete symmetric digraph on $2k-1$ vertices shows why the proposed degree cannot be lowered.

[Bang-Jensen, G. Wang and Y. Wang, arXiv:2610.11517v1](https://arxiv.org/pdf/2610.11517v1#page=2), Conjecture 1.1, date the question to 1981 and record the general case for $k\ge 4$ as open. Theorem 1.2 gives a sufficient bound $2k+O(k^{3/4}\sqrt{\log k})$ for sufficiently large $k$. Theorem 5.2 guarantees fractional cycle packing weight at least half the minimum outdegree. At the conjectured threshold this yields only $k-1/2$, with no integrality guarantee. A [December deposit](https://doi.org/10.5281/zenodo.24802809) concerns vertex-transitive graphs. A targeted arXiv and DataCite refresh found no verified general resolution.

## A consequence of the second-neighborhood theorem

For an orientation on $n$ vertices with minimum outdegree at least $d$, take any inclusion-maximal collection of $j$ vertex-disjoint directed triangles. Put $r=\max(0,d-3j)$. Then
$$
r(r+1) \le n(n-1-2d).
$$

Delete the packed vertices. Maximality makes the remaining orientation triangle-free. If $r>0$ the remainder is nonempty, since $d>3j$ and $n>d$. It has minimum outdegree at least $r$.

In every nonempty triangle-free orientation some vertex has at least as many nonneighbors as outneighbors. Indeed, [OpenAI, Theorem 1.1 and Corollary 6.1(i)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf) gives a vertex with at least as many exact second outneighbors as first ones. An arc back from an exact second outneighbor would complete a triangle.

Delete such a vertex repeatedly. Before deletion $i+1$, for $0\le i<r$, each remaining vertex has at least $r-i$ outneighbors. Charge the missing unordered pairs incident to the deleted vertex within the current graph. These pairs are counted once because one endpoint disappears. This gives at least $r+(r-1)+\cdots+1$ missing pairs. The original orientation has at least $nd$ arcs, hence at most $\binom n2-nd$ missing pairs. Doubling proves the bound, including $r=0$.

## Formal scope and reproduction

[Missing.lean](Missing.lean) treats every set $H$ meeting every directed triangle. After deleting it, put $r=\max(0,d-|H|)$. The number of missing **ordered** pairs among the surviving vertices is at least $r(r+1)$. The proof of `Packing.witness` applies [Triangle.weighted](../directed-triangles/Triangle/Weighted.lean) with indicator weights to the graph restricted to the surviving set. That theorem uses the [OpenAI Lean result](../directed-triangles/OAI/Combinatorics/SecondNeighborhood/Main.lean).

[Packing.lean](Packing.lean) proves existence of an inclusion-maximal triangle packing, proves that its union meets every triangle, and applies the bound with $|H|=3j$. The theorem uses natural-number subtraction to implement the maximum with zero. For instance, with $n=40$ and $d=19$ one has $r(r+1)\le40$, hence $r\le5$ and $j\ge5$. The conjecture asks for ten disjoint cycles at this degree, allowing longer cycles too.

These two files extend the [directed-triangles project](../directed-triangles/README.md). Prepare its Lean 4.34.1 toolchain and pinned dependencies. Run the following from this folder.

```sh
sha256sum --check --quiet SHA256SUMS
bash replay.sh
```

The script builds the imports, compiles both modules in a temporary directory, checks all 28 theorem declarations including helpers, compares the [recorded audit](audit.txt) and runs local and fresh kernel replays. The only allowed axioms are propext, Classical.choice and Quot.sound.

## Where the argument stops

Choose a counterexample with least $k$, then least order, and trim every outdegree to $d=2k-1$. There is no pair of opposite arcs. Deleting such a pair of vertices costs at most two outgoing arcs per survivor, leaving enough for $k-1$ cycles by minimality of $k$. The deleted pair supplies the last cycle. Thus $n\ge 4k-1$ and the orientation bound applies. If $n=4k-1+o(k)$, every maximal triangle packing has at least $(2/3-o(1))k$ members. This falls short of $k$ and gives little information in sparse graphs.

A useful next test concerns all cycle packings, including those containing longer cycles. If $1\le j<k$ disjoint cycles occupy $H$, every nonempty subset $S$ of its complement has a vertex with at least $2j+1$ outneighbors outside $S$. Otherwise $D[S]$ has minimum outdegree at least $2(k-j)-1$, and induction completes the packing. Consequently one may remove vertices from the complement in order, with vertex $i+1$ sending at least $2j+1-i$ arcs to $H$. This large loss of outdegree is precisely the obstruction to naïve deletion.

For $j=k-1$, minimize the total number of packed vertices among all such packings. Such a packing can omit at least two vertices by induction after deleting any two. The complement is acyclic. A sink there sends all $2k-1$ arcs into $H$, hence at least three into some packed cycle $C$. No vertex $u$ of $C$ can send an arc to that sink. Otherwise one of the three targets lies more than two steps forward from $u$ on $C$, so routing through the sink shortens $C$. The target cannot be $u$ because opposite arcs are excluded. Lemma 4.2 of [the same preprint](https://arxiv.org/pdf/2610.11517v1#page=6) also forces the endpoints of each arc to have a common predecessor. A remaining question is whether these witnesses force further exchanges or an extra cycle.
