# A Quantitative Gap Between Second Adjacency and Laplacian Eigenvalues

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Eigenvalues.lean)

Let $\lambda$ and $\mu$ be the second largest eigenvalues of the adjacency matrix and ordinary Laplacian of a connected graph. When $\lambda>2$, the proof gives $\mu-\lambda-1\ge 1/(2\lceil\lambda\rceil)$. The estimate and a refinement near integers settle the exponential inequality in row 24, including the two short intervals just below 9 and 10.

**Source problem**  [Cazenave · Table 1, row 24, version 2](https://arxiv.org/html/2611.03879v2)

## Computational checks

8 integer power comparisons and 25,039 exact vector tests. NumPy also checked 776 graphs numerically. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 3`. The rebuilt PDF and output go to `build/03-eigenvalues/`.

## Formal verification

`SolvedMath/Eigenvalues.lean` uses the namespace `SolvedMath.Eigenvalues`. The graph theorem has a partial formalization. The original file works with integers. A [separate Mathlib development](../../calculus/) proves the real-variable argument in Section 4.

### What Lean proves

- Section 2. `starEnergy` and `pairEnergy` verify the local energies. The second vector is scaled to coordinates k, −k, −1, 1. `neighborObstruction` proves the low-degree contradiction with the gap k − λ represented by d/s.
- Section 3. `pairDeterminantIdentity`, `pairDeterminant` and `starDeterminant` check the coupled determinant for every integer k ≥ 3. `boundaryPlane` proves the two-variable inequality for all integer coefficients by completing the square. Here F and Z are the squared norms before normalization, E is the guaranteed energy surplus of the second vector, and h is its coordinate at the other end of the boundary edge. Multiplication by 2k clears the threshold denominator. `cliqueCoordinate` and `incompatibleLosses` check the final scalar steps for two cliques.
- Section 4. `eightComparisons` checks all eight strict rational comparisons. `ordinaryPowers` and `exceptionalPowers` give integer power witnesses for every positive k. For k ≥ 35 the proof uses n² ≤ k + 1 < (n + 1)² and (n + 1)² ≤ 2ⁿ for n ≥ 6. This avoids calculus. The new [exponential bound](../../calculus/ExponentialBound.lean#L141) follows the manuscript using a strict integral inequality and logarithmic differentiation, with separate checks at 9 and 10.

### What remains outside Lean

The manuscript constructs sign components and test vectors and proves the spectral bounds by the variational principle. The Lean proof treats the eigenvalues as real variables and assumes the ceiling and gap estimates. It does not derive them from a graph. Extending the homogeneous quadratic check to rational coefficients by scaling and then to real coefficients by continuity is external. The paired-clique asymptotic also remains external.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
