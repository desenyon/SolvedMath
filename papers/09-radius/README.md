# Spectral Bounds for Order and the Randić Index at Fixed Graph Radius

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Radius.lean)

The Omega Institute’s trureturing project already gave counterexamples for [Laplacian rank](https://www.trureturing.org/research/op-cazenave2611-rank-radius/) and the [Randić index](https://www.trureturing.org/research/op-cazenave2611-randic-radius/). The tree here has 270,881 vertices, radius four and adjacency spectral radius eight. The paper determines the range of radii for each proposed inequality and studies extremal growth at fixed radius.

**Source problem**  [Cazenave · Rows 38 and 39, previously refuted](https://arxiv.org/html/2611.03879v2)

## Computational checks

A 270,881-vertex tree, 168,436 graph layers and 1,863 branching constructions. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 9`. The rebuilt PDF and output go to `build/09-radius/`.

## Formal verification

`SolvedMath/Radius.lean` uses the namespace `SolvedMath.Radius`. Its explicit graph and conditional inequalities provide a partial formalization of paper 09.

### What Lean proves

- Section 1, Proposition 1. Vertices are the integers from 0 to 270,880 in breadth-first order. `parentLower`, `childIff`, `neighbors` and `indexedChild` verify the parent and child indexing. `radiusFour` proves the exact radius via root walks and a signed depth changing by at most one per edge. `positiveEigenvector` sums the parent and every indexed child and proves the sum is eight times the positive weight, at every vertex. `leafDegrees` and `countsAndViolations` check the terminal degrees, level counts, rank comparison after substituting n − 1, and the squared comparison for the leaf contribution.
- Sections 2 and 4. `LayerBound` encodes (5) for positive parameters x/y after clearing denominators. M and N are consecutive layer sizes, T is the previous layer scale and R denotes q(q − tⱼ), distinct from the paper's index R. Under this integer hypothesis, `jointBound` derives (3) with the deficit written as a square. `treeProduct` uses x/y = 3/2 to prove the squared bound (9).
- Sections 5 and 6. `optimizerIdentity` and `optimizer` certify the scalar maximization with ε = a/b and an exact integer square root after scaling. `exponentRanges` identifies the radii for which the powers strictly separate.

### What remains outside Lean

The graph-to-matrix interpretation, Perron–Frobenius, the Laplacian rank theorem and the comparison with the full Randić sum remain paper arguments. So do the real Rayleigh inequality giving (5), the general branching construction, real inequalities and limiting estimates. Lean does not prove the asymptotic theorems or Corollary 7 in full.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
