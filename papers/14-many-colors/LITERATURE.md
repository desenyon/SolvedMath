# Literature and priority check

Search date 25 December 2026. The searches covered journal records, arXiv, alphaXiv, author-hosted papers, the SolvedMath repository and citation links in OpenAlex. Searches included both spellings of coloring, the Erdős–Rothschild problem, growing palettes, the three-edge star, the linear Turán number, proper edge colorings, prescribed degrees and perfect matchings. Index coverage and publication delays limit any priority claim.

## Closest results

- [Hoppen, Kohayakawa and Lefmann (2014)](https://doi.org/10.1016/j.ejc.2013.06.027) study the maximum over host graphs for forbidden graphs of linear Turán number. Their star bounds are restated as Theorems 3, 5, 7 and 9 in the next paper. In particular Theorem 9 considers many colors with a fixed three-edge star.
- [Colucci, Győri and Methuku (2020)](https://doi.org/10.1016/j.disc.2020.112140), [preprint v6](https://arxiv.org/pdf/1903.04541v6), pp. 2–4 and Section 6. Theorem 10 improves the many-color upper bound for the three-edge star by a constant factor. The leading upper estimate there is on the scale of the square root of (2q)! divided by the square root of 2^q. The new bound determines the logarithm through the square-root correction for every fixed cap. The two-color conjecture in Section 7 is a different question. See also [Colucci's thesis, Section 3.4](https://www.etd.ceu.edu/2020/colucci_lucas.pdf).
- [SolvedMath, graph library at f21b989](https://github.com/desenyon/SolvedMath/tree/f21b989ad325fc8604176e182d0d28fb68b9b8c8/verified/Frontiers). The lower bound in ManyLower already has the coefficient 1. FixedPalette lets the star size grow at a fixed number of colors. Papers 10 and 13 treat two colors. See [source history](lean/SOURCES.md) for the attribution of the lower half of the present proof.
- [Alon and Friedland (2008), Theorem 1.1](https://arxiv.org/abs/0803.2578) bound perfect matchings using the degree sequence. Replacing a vertex by a group of copies gives the natural comparison for one prescribed degree vector. The proof here uses its own smooth inequality. The contribution concerns summing over those vectors while retaining the effect of adjacent vertices omitting the same color throughout the exposure.
- [Schrijver (1982)](https://ir.cwi.nl/pub/10049/10049D.pdf) considers factorizations of regular bipartite graphs. The number of colors equals the degree there. A host in the present problem may have missing colors and need not be regular or bipartite.

## Scope

Rainbow-star avoidance restricts the number of distinct colors at a vertex. Monochromatic-star avoidance limits the multiplicity of **each** color there. Proper vertex colorings, prescribed patterns in cliques and the number of factorizations at full degree were distinguished when screening for the same theorem. The result here concerns the limit in the number of vertices followed by growth in the number of colors, with each star size fixed. It gives neither an exact value at a fixed palette nor a classification of maximizing hosts.

The search found no matching upper bound. Historical priority remains uncertain.

## Citation screening

The OpenAlex citing-work lists for the 2014 and 2020 papers were checked using their DOIs. The direct citations to the 2020 paper returned in this search included work on the dichromatic triangle, rainbow complete graphs, prescribed orientations and random graph partitions. The [general framework for forbidden clique patterns](https://arxiv.org/abs/2502.12291) concerns a different family of forbidden subgraphs. The [rainbow-star problem](https://doi.org/10.1002/jgt.22165) also has a different local constraint. These results do not supply the upper estimate used here.
