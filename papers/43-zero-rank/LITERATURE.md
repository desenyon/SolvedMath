# Rank and vanishing of the permanent

## Question and scope

[Wang](https://doi.org/10.1007/BF02760844) asked which orders admit sign matrices of permanent zero. Teichert's answer allows singular matrices. This paper asks for the exact rank threshold that works uniformly when the largest power of two dividing the order plus one is fixed. It gives the full rank spectrum when the binary expansion of the order has one zero, and a nonsingular criterion for all orders. The uniform threshold does not assert that each individual order has the same least rank.

## Closest comparisons

* [Wanless, Theorem 1, pp. 432–433](https://users.monash.edu.au/~iwanless/papers/wangconjLAMA.pdf) credits Teichert and reproduces his proof. Its first rows have alternating blocks of signs and all remaining rows are identical. Our construction keeps the alternating blocks but pairs opposite upper columns over common lower columns. A rotation chosen from a matching lets the lower part vary. The Mersenne exclusion goes back to Kräuter and Seifter and independently [Simion and Schmidt](https://doi.org/10.1016/0012-365X%2883%2990279-0).
* [Budrevich and Guterman, Conjecture 1.6 and Corollary 8.9](https://arxiv.org/pdf/1810.04439) determine the maximum absolute permanent by rank. Here the extremal question is when the minimum reaches zero.
* [Kiem, Kye and Na, §3, Theorem 3.6 and Question 4](https://arxiv.org/pdf/1401.3181v2) use ordinary rank to distinguish classes of order four. [Taranin](https://www.mathnet.ru/eng/znsl6840) studies negative entry counts and equivalence classes through order five. We study the possible values of one invariant. We do not classify equivalence classes.
* [Olivares Velázquez, Palomar 2026-12-25-000004](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000004) reports a Lean verification of Teichert's order criterion. The proof here includes a rank obstruction for the orders with one missing binary digit, as well as a construction for each required rank. Classical divisibility steps and row and column scaling also draw on earlier project work on sign matrices.
* [Minc Problem 7](https://yair-lavi.com/mincs-list/problem-7/) requires equal **nonzero** absolute permanent and determinant. It remains separate. The result here makes no assertion about the asymptotic probability of a random sign matrix having permanent zero.

## Search limits

The search through 28 December 2026 covered the key names above, nonsingularity, rank, vanishing, prescribed rank, zero permanent, sign matrices and the Mersenne obstruction. It included web and alphaXiv searches, Semantic Scholar citation lists for Wang, Wanless and Budrevich–Guterman, and a screen of 200 titles across Palomar, aiXiv, Hexagon and the AIRR catalogue. A further 69 DataCite records included many unrelated Mersenne matches. One DataCite query failed. OpenAlex returned no usable citation list and rate-limited one request. Some comparisons, including Palomar and the English paper by Taranin, rely on public abstracts. No previous statement of this uniform threshold or all-order nonsingular criterion was located. The exact rank formulation appears to be a new refinement of Wang's question. Priority and independent human review remain open.
