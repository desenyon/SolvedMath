# 05 · Logarithmic Fluctuations in Weighted Complementary Sequences

[Project Diderot v1](https://projectdiderot.com/papers/16403007-3886-4c19-96ab-499491e4a5e0) · [PDF](../../papers/05-weighted/main.pdf) · [Detailed proof guide](../../papers/05-weighted/#formal-verification) · [Comparator configuration](comparator.json)

## Sections 4–5, especially inequality (13)

**Checked scope.** The finite graph for k = q = 3, with edge checks, reachability and maximum paired cycle mean one in both orders.

**Outside this check.** The passage from the sequences to the graph, logarithmic extrema and general shifts remain outside Lean.

**For human review.** Check that the seven-bit words and signed weights implement the graph in Section 5. The paired weight one gives a coefficient of one half only through the manuscript’s connection to the sequences.

Compare the statement and definitions in [Challenge.lean](Challenge.lean) with the manuscript, then compare the [proof](../SolvedMath/Weighted.lean) with the reasoning in the text. The targets were extracted from the Lean development. A successful comparison alone cannot establish either correspondence. The only import in the challenge is Lean’s standard library, `Std`.

## 18 named targets

The left column links to the exact challenge statements, including supporting lemmas. The right column reports the transitive axioms of each proof from `#print axioms`. Intentional holes in the separate challenge are excluded from the proof build.

| Target | Implementation | Axioms |
| --- | --- | --- |
| [`wordCount`](Challenge.lean#L54) | [Proof](../SolvedMath/Weighted.lean#L70) | propext |
| [`order12`](Challenge.lean#L56) | [Proof](../SolvedMath/Weighted.lean#L72) | propext |
| [`order21`](Challenge.lean#L58) | [Proof](../SolvedMath/Weighted.lean#L73) | propext |
| [`counts`](Challenge.lean#L60) | [Proof](../SolvedMath/Weighted.lean#L75) | propext |
| [`reach12`](Challenge.lean#L62) | [Proof](../SolvedMath/Weighted.lean#L77) | propext |
| [`reach21`](Challenge.lean#L64) | [Proof](../SolvedMath/Weighted.lean#L78) | propext |
| [`layerSizes`](Challenge.lean#L66) | [Proof](../SolvedMath/Weighted.lean#L80) | propext |
| [`reaches_of_mem`](Challenge.lean#L73) | [Proof](../SolvedMath/Weighted.lean#L91) | propext, Quot.sound |
| [`edgeInfo`](Challenge.lean#L83) | [Proof](../SolvedMath/Weighted.lean#L113) | propext, Quot.sound |
| [`walkBound`](Challenge.lean#L88) | [Proof](../SolvedMath/Weighted.lean#L125) | propext, Quot.sound |
| [`sharp_of_checks`](Challenge.lean#L97) | [Proof](../SolvedMath/Weighted.lean#L144) | propext, Quot.sound |
| [`loop12`](Challenge.lean#L102) | [Proof](../SolvedMath/Weighted.lean#L156) | propext, Classical.choice, Quot.sound |
| [`loop21`](Challenge.lean#L104) | [Proof](../SolvedMath/Weighted.lean#L161) | propext, Classical.choice, Quot.sound |
| [`maxMeanOne`](Challenge.lean#L106) | [Proof](../SolvedMath/Weighted.lean#L166) | propext, Classical.choice, Quot.sound |
| [`loopOffsets`](Challenge.lean#L108) | [Proof](../SolvedMath/Weighted.lean#L171) | propext |
| [`shiftPairing`](Challenge.lean#L112) | [Proof](../SolvedMath/Weighted.lean#L178) | propext, Quot.sound |
| [`rotateCycle`](Challenge.lean#L117) | [Proof](../SolvedMath/Weighted.lean#L192) | propext, Classical.choice, Quot.sound |
| [`lowerBound`](Challenge.lean#L121) | [Proof](../SolvedMath/Weighted.lean#L204) | propext, Classical.choice, Quot.sound |

Run from the repository root on Linux with Lean 4.35.0 and bubblewrap installed.

```sh
cd comparison
lake comparator --config P05/comparator.json --paranoid
```

The [sandboxed run](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) passed all six checkers. See [the output for this paper](../sandboxed-run.txt#L57-L65) and [verification conditions](../README.md#verification-conditions). No human certification is recorded here.

Published PDF SHA-256 is `dbec7596b2dab78145b1297e0a2c6095535b4b6cda8970cf15459da6cc911c92`.
