# 09 · Spectral Bounds for Order and the Randić Index at Fixed Graph Radius

[Project Diderot v1](https://projectdiderot.com/papers/253349e1-fa53-40ab-bb5a-a71a8f940ac4) · [PDF](../../papers/09-radius/main.pdf) · [Detailed proof guide](../../papers/09-radius/#formal-verification) · [Comparator configuration](comparator.json)

## Proposition 1 and selected calculations in Sections 2 and 4–6

**Checked scope.** Radius four and a positive eigenvector of eigenvalue eight for the explicit 270,881-vertex tree, plus arithmetic inequalities.

**Outside this check.** The spectral and rank arguments, the full Randić comparison, the general graph construction and asymptotics remain outside Lean.

**For human review.** Check the parent and child indexing and the definition of the neighbor sum. The eigenvector equation holds for every vertex. The spectral-radius conclusion uses a separate paper argument.

Compare the statement and definitions in [Challenge.lean](Challenge.lean) with the manuscript, then compare the [proof](../SolvedMath/Radius.lean) with the reasoning in the text. The targets were extracted from the Lean development. A successful comparison alone cannot establish either correspondence. The only import in the challenge is Lean’s standard library, `Std`.

## 19 named targets

The left column links to the exact challenge statements, including supporting lemmas. The right column reports the transitive axioms of each proof from `#print axioms`. Intentional holes in the separate challenge are excluded from the proof build.

| Target | Implementation | Axioms |
| --- | --- | --- |
| [`symmetric`](Challenge.lean#L37) | [Proof](../SolvedMath/Radius.lean#L48) | None |
| [`parentLower`](Challenge.lean#L39) | [Proof](../SolvedMath/Radius.lean#L50) | propext, Quot.sound |
| [`loopless`](Challenge.lean#L41) | [Proof](../SolvedMath/Radius.lean#L54) | propext, Quot.sound |
| [`childIff`](Challenge.lean#L43) | [Proof](../SolvedMath/Radius.lean#L61) | propext, Classical.choice, Quot.sound |
| [`depthParent`](Challenge.lean#L47) | [Proof](../SolvedMath/Radius.lean#L67) | propext, Quot.sound |
| [`markParent`](Challenge.lean#L50) | [Proof](../SolvedMath/Radius.lean#L72) | propext, Classical.choice, Quot.sound |
| [`rootWalk`](Challenge.lean#L57) | [Proof](../SolvedMath/Radius.lean#L82) | propext, Quot.sound |
| [`walkVariation`](Challenge.lean#L59) | [Proof](../SolvedMath/Radius.lean#L96) | propext, Classical.choice, Quot.sound |
| [`radiusFour`](Challenge.lean#L64) | [Proof](../SolvedMath/Radius.lean#L113) | propext, Classical.choice, Quot.sound |
| [`neighbors`](Challenge.lean#L66) | [Proof](../SolvedMath/Radius.lean#L132) | propext, Classical.choice, Quot.sound |
| [`indexedChild`](Challenge.lean#L70) | [Proof](../SolvedMath/Radius.lean#L142) | propext, Classical.choice, Quot.sound |
| [`positiveEigenvector`](Challenge.lean#L78) | [Proof](../SolvedMath/Radius.lean#L180) | propext, Quot.sound |
| [`leafDegrees`](Challenge.lean#L83) | [Proof](../SolvedMath/Radius.lean#L195) | propext, Classical.choice, Quot.sound |
| [`countsAndViolations`](Challenge.lean#L86) | [Proof](../SolvedMath/Radius.lean#L202) | None |
| [`jointBound`](Challenge.lean#L95) | [Proof](../SolvedMath/Radius.lean#L232) | propext, Quot.sound |
| [`treeProduct`](Challenge.lean#L99) | [Proof](../SolvedMath/Radius.lean#L243) | propext, Quot.sound |
| [`optimizerIdentity`](Challenge.lean#L103) | [Proof](../SolvedMath/Radius.lean#L264) | propext, Quot.sound |
| [`optimizer`](Challenge.lean#L107) | [Proof](../SolvedMath/Radius.lean#L269) | propext, Quot.sound |
| [`exponentRanges`](Challenge.lean#L110) | [Proof](../SolvedMath/Radius.lean#L278) | propext, Classical.choice, Quot.sound |

Run from the repository root on Linux with Lean 4.35.0 and bubblewrap installed.

```sh
cd comparison
lake comparator --config P09/comparator.json --paranoid
```

The [sandboxed run](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) passed all six checkers. See [the output for this paper](../sandboxed-run.txt#L93-L101) and [verification conditions](../README.md#verification-conditions). No human certification is recorded here.

Published PDF SHA-256 is `8e5a8c0b5619dd62659c6233b382d0c0591892bb7a3ba0b04c5d9bc617198356`.
