# 03 · A Quantitative Gap Between Second Adjacency and Laplacian Eigenvalues

[Project Diderot v1](https://projectdiderot.com/papers/8491b3e5-906f-43fe-b777-b4a0576776eb) · [PDF](../../papers/03-eigenvalues/main.pdf) · [Detailed proof guide](../../papers/03-eigenvalues/#formal-verification) · [Comparator configuration](comparator.json)

**Separate calculus proof.** The [Mathlib supplement](../../calculus/) now proves the real-variable argument of Section 4 under the two spectral estimates. The 14 targets below describe the original integer project.

## Sections 2–4

**Checked scope.** Integer energy and determinant inequalities, the boundary quadratic form and integer power comparisons.

**Outside this check.** The graph construction, real variational argument, ceiling step and asymptotic result remain outside Lean.

**For human review.** The formal variables are integers. For k ≥ 35 the power comparison uses integer square-root estimates in place of the manuscript’s calculus argument. Review this difference separately from the determinant computation.

Compare the statement and definitions in [Challenge.lean](Challenge.lean) with the manuscript, then compare the [proof](../SolvedMath/Eigenvalues.lean) with the reasoning in the text. The targets were extracted from the Lean development. A successful comparison alone cannot establish either correspondence. The only import in the challenge is Lean’s standard library, `Std`.

## 14 named targets

The left column links to the exact challenge statements, including supporting lemmas. The right column reports the transitive axioms of each proof from `#print axioms`. Intentional holes in the separate challenge are excluded from the proof build.

| Target | Implementation | Axioms |
| --- | --- | --- |
| [`starEnergy`](Challenge.lean#L9) | [Proof](../SolvedMath/Eigenvalues.lean#L30) | propext |
| [`pairEnergy`](Challenge.lean#L12) | [Proof](../SolvedMath/Eigenvalues.lean#L35) | propext, Quot.sound |
| [`neighborObstruction`](Challenge.lean#L16) | [Proof](../SolvedMath/Eigenvalues.lean#L41) | propext, Quot.sound |
| [`incompatibleLosses`](Challenge.lean#L20) | [Proof](../SolvedMath/Eigenvalues.lean#L55) | propext, Quot.sound |
| [`cliqueCoordinate`](Challenge.lean#L23) | [Proof](../SolvedMath/Eigenvalues.lean#L62) | propext, Quot.sound |
| [`quadratic`](Challenge.lean#L25) | [Proof](../SolvedMath/Eigenvalues.lean#L65) | propext, Quot.sound |
| [`leadingBound`](Challenge.lean#L35) | [Proof](../SolvedMath/Eigenvalues.lean#L84) | propext, Quot.sound |
| [`pairDeterminantIdentity`](Challenge.lean#L37) | [Proof](../SolvedMath/Eigenvalues.lean#L94) | propext, Quot.sound |
| [`pairDeterminant`](Challenge.lean#L41) | [Proof](../SolvedMath/Eigenvalues.lean#L100) | propext, Quot.sound |
| [`starDeterminant`](Challenge.lean#L44) | [Proof](../SolvedMath/Eigenvalues.lean#L116) | propext, Quot.sound |
| [`boundaryPlane`](Challenge.lean#L47) | [Proof](../SolvedMath/Eigenvalues.lean#L134) | propext, Quot.sound |
| [`eightComparisons`](Challenge.lean#L58) | [Proof](../SolvedMath/Eigenvalues.lean#L162) | None |
| [`ordinaryPowers`](Challenge.lean#L68) | [Proof](../SolvedMath/Eigenvalues.lean#L207) | propext, Classical.choice, Quot.sound |
| [`exceptionalPowers`](Challenge.lean#L71) | [Proof](../SolvedMath/Eigenvalues.lean#L258) | None |

Run from the repository root on Linux with Lean 4.35.0 and bubblewrap installed.

```sh
cd comparison
lake comparator --config P03/comparator.json --paranoid
```

The [sandboxed run](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) passed all six checkers. See [the output for this paper](../sandboxed-run.txt#L39-L47) and [verification conditions](../README.md#verification-conditions). No human certification is recorded here.

Published PDF SHA-256 is `3fd578b0e45630fc2d164c3192a14a54f2aba803282569783e8558f129f7897f`.
