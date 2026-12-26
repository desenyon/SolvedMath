# Literature and scope

Reviewed 26 December 2026.

## What is open

[Suvrit Sra, Weak positivity of Schur forms under decomposable curvature](https://hexagonmath.org/pdf/2610.00728v1), equations (1.3) and (2.1), defines hereditary determinant positivity using **independent** input and output isometries at every size. Sections 1.2 and 6.3, pp. 4 and 24, identify convexity under the two bistochastic constraints as unresolved. The [author’s archive](https://github.com/suvrit/preprints/tree/main/preprints/qperm) listed only version 1, released 8 October 2026. The copy checked here has SHA-256 `f4e1ea78e1d37bf0adfbbfd3277cd8710ecd51f012b2aee53983c5cf074e7c09`.

Theorem 4.4 in that paper already gives nonconvexity without the two constraints and on a slice of fixed total trace. In its example, the average is bistochastic. Section 6.3 singles out the issue that the individual summands fail to be bistochastic. Corollary 4.5 handles strict positivity for the unrestricted set. Proposition 4.7 treats a different class defined by positivity as a Hilbert–Schmidt operator.

The present construction answers the convexity question in the negative. It works for each n ≥ 9. Every summand preserves the identity and the trace, preserves positive semidefiniteness and has nonnegative invariant on every square compression. A single six-dimensional compression of their convex combination has negative invariant. That suffices to violate (1.3). There is no claim of negativity at full size n, a least failing dimension, or a classification at smaller sizes.

## Dependencies and overlap

* [Gurvits, Quantum matching theory](https://arxiv.org/abs/quant-ph/0201022v2), Definition 1.7, (10)–(11), supplies the three- and four-permutation conventions. Sra identifies this invariant with Γ in (1.2). We use the unnormalized signed sum throughout.
* [Breuer](https://arxiv.org/abs/quant-ph/0605036v2) and [Hall](https://arxiv.org/abs/quant-ph/0607035v1) introduce the skew-unitary positive maps used here. [Wan](https://arxiv.org/abs/2601.10424v2), Theorem 0.3, gives a general size-three sign theorem. Our proof of the needed three-dimensional compression inequality uses a finite identity specific to the four-dimensional Breuer–Hall map. It makes no use of an imported sign theorem.
* Sra’s Lemma 2.2, Proposition 3.3 and Corollary 3.4 give covariance, stability under addition of entanglement-breaking maps and the four-dimensional criterion. Theorem 3.10 gives a rectangular block result with classical additions. Lemma 4.3 decomposes a Breuer–Hall map by pairs of symplectic planes. We reprove the special facts used here and credit those results. The proof checks arbitrary compressed subspaces, including after the classical additions.
* [Du](https://arxiv.org/abs/2610.05931v1), Theorem 2.3, supplied the nine-dimensional negative example underlying Sra’s Theorem 4.4. [Sra, Lower bounds for the quantum permanent](https://hexagonmath.org/pdf/2610.00719v1), §5, constructs examples in dimensions eight and nine. [Draft 25](../25-quantum-permanent/) in this repository gives a negative example on six coordinates. The present construction uses that pattern with the two coefficients of magnitude two reduced to one. We reuse and adapt its Lean code for positivity and evaluation. We do not claim a new sign result.
* The step that solves the slice question is to balance each summand separately on the same enlarged space while preserving the original corner and all compression inequalities. Dividing the six terms by their respective bounds and using matching convex weights allows three auxiliary coordinates to suffice. The added coordinates leave one common compression unchanged.

## Priority screen

The searches covered the preprint identifiers, title, author, hereditary determinant positivity, bistochastic slice, bistochastic maps, Breuer–Hall, quantum permanent, double mixed discriminant, positive maps, Griffiths and Schur forms. Web searches and GitHub issue searches did not locate a solution. The author’s own release history was checked separately. An alphaXiv search returned related work on positive maps, block permanents and quantum channels. The [screen of aiXiv and Palomar results](citation-screen.tsv) lists 171 distinct URLs, including unrelated matches. These are search records, not a bibliography.

I found no earlier resolution of the bistochastic question. Recent and unindexed work can be missed. Independent assessment of priority and human review are pending.
