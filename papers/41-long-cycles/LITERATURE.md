# Prior work and scope of the theorem

Checked 28 December 2026.

## The optimization problem

[Tang and Wang, arXiv:2612.38194v1](https://arxiv.org/pdf/2612.38194v1), equation (1.7), Theorems 1.9–1.10 and §5, pp. 48–59. In their notation the web has $p=q+2r+1$ vertices and there are $q$ further vertices. For $q=2$ the web edges join cyclically most distant vertices. Their Theorem 1.9 computes the exact supremum when $r=1$, a five-cycle and two further vertices. Theorem 5.2 gives a lower bound by inserting vertices. Proposition 5.4 gives a second lower bound by taking a regular polygon. For every $r\ge 2$ with $q=2$, the present theorem proves that the second construction gives the exact supremum over the full matrix domain. The lower construction and the five-cycle answer are prior work. The upper bound for the long cycles is the contribution here.

The [independent statement](lean/Fidelity.lean) imposes strict positivity including the diagonal, symmetry and an eigenvalue count with multiplicity. It uses ordinary matrix entries without any normalization of the diagonal. It takes the product over unordered pairs counted once by increasing index and uses the minimum of the two cyclic gaps. Since $p=2r+3$, the upper limit on the gap is automatically $r+1$. The denominator multiplies every entry from the cycle to the two remaining vertices. Each of the two diagonal factors has exponent $r+1$. The conclusion is a least upper bound over all matrices satisfying these conditions, with a limiting construction inside the domain.

## Comparisons

* [Huang, Huh, Soskin and Wang](https://arxiv.org/pdf/2510.25030v3), pp. 1–9, introduce the matrix ratios, cone descriptions and optimal constants. [Baldi and Kummer](https://arxiv.org/pdf/2609.03934v1), §3, give a seven-index counterexample to the proposed normalized bound two. The cycle in that example has length five.
* [Jung, 1224](https://www.transoperability.com/research/1224/), gives a circulant optimization at order seven and discusses two additional vertices attached to a regular graph. [Jung, 1403](https://www.transoperability.com/research/1403/), studies the asymptotic maximum of the normalized polygon lower bound as the parameters vary. The present theorem makes no assertion about the supremum over all parameters or the other values of $q$.
* [Jung, Zenodo 25674056](https://doi.org/10.5281/zenodo.25674056) also treats odd cycles. The objective there is the minimum of a family of scale-invariant ratios formed from two types of chords in a hollow matrix. Here the objective is one product with two additional vertices, their diagonals, and their mutual entry.
* The [order-independent question](../39-lorentzian-ratios/) and [rank-dependent bounds](../40-fixed-rank/) concern all normalized bounded ratios. Neither provides the sharp upper estimate here.

## Search limits

The search included alphaXiv, web indexes, DataCite, aiXiv, Palomar, Hexagon and AIRR. Queries combined the authors, arXiv identifier, Lorentzian matrices, bounded ratios, clique-web, odd cycles, two-apex graph, optimal bounding constants and hypermetric ratios. The [screening table](citation-screen.tsv) lists 92 records including search noise. The [DOI table](datacite.tsv) retains 21 title matches including multiple versions. The arXiv comparisons above use primary texts. For the Zenodo works the comparison uses public author pages and deposited abstracts. The searches turned up no earlier upper bound giving this exact value for the long cycles. Priority remains subject to independent review.
