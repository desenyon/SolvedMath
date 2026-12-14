# 07 · Dilation Errors in Complementary Sequences

[Project Diderot v1](https://projectdiderot.com/papers/9c4fa2e4-67bc-41e9-b6f1-4bbbf4d7ba6b) · [PDF](../../papers/07-dilation/main.pdf) · [Detailed proof guide](../../papers/07-dilation/#formal-verification) · [Comparator configuration](comparator.json)

## Theorem 1, Lemma 3 and Section 3

**Checked scope.** The exact interval criterion for dilation errors under the block formula and the four bit laws.

**Outside this check.** Existence and uniqueness of the complementary pair, derivation of the block laws and frequency results remain outside Lean.

**For human review.** Inspect `B`, `Bits` and `attained`. The equation defining an attained error avoids truncated subtraction. The final criterion assumes the bit laws throughout.

Compare the statement and definitions in [Challenge.lean](Challenge.lean) with the manuscript, then compare the [proof](../SolvedMath/Dilation.lean) with the reasoning in the text. The targets were extracted from the Lean development. A successful comparison alone cannot establish either correspondence. The only import in the challenge is Lean’s standard library, `Std`.

## 17 named targets

The left column links to the exact challenge statements, including supporting lemmas. The right column reports the transitive axioms of each proof from `#print axioms`. Intentional holes in the separate challenge are excluded from the proof build.

| Target | Implementation | Axioms |
| --- | --- | --- |
| [`block`](Challenge.lean#L18) | [Proof](../SolvedMath/Dilation.lean#L28) | propext, Quot.sound |
| [`balance`](Challenge.lean#L21) | [Proof](../SolvedMath/Dilation.lean#L36) | propext, Quot.sound |
| [`small_bounds`](Challenge.lean#L25) | [Proof](../SolvedMath/Dilation.lean#L104) | propext, Classical.choice, Quot.sound |
| [`range_one`](Challenge.lean#L28) | [Proof](../SolvedMath/Dilation.lean#L157) | propext, Classical.choice, Quot.sound |
| [`small_range`](Challenge.lean#L30) | [Proof](../SolvedMath/Dilation.lean#L163) | propext, Classical.choice, Quot.sound |
| [`large_missing`](Challenge.lean#L34) | [Proof](../SolvedMath/Dilation.lean#L214) | propext, Classical.choice, Quot.sound |
| [`large_gap`](Challenge.lean#L37) | [Proof](../SolvedMath/Dilation.lean#L231) | propext, Classical.choice, Quot.sound |
| [`border_row`](Challenge.lean#L45) | [Proof](../SolvedMath/Dilation.lean#L245) | propext, Quot.sound |
| [`border_support`](Challenge.lean#L49) | [Proof](../SolvedMath/Dilation.lean#L260) | propext, Classical.choice, Quot.sound |
| [`border_full`](Challenge.lean#L53) | [Proof](../SolvedMath/Dilation.lean#L283) | propext, Classical.choice, Quot.sound |
| [`border_missing`](Challenge.lean#L57) | [Proof](../SolvedMath/Dilation.lean#L302) | propext, Classical.choice, Quot.sound |
| [`border_obstruction`](Challenge.lean#L64) | [Proof](../SolvedMath/Dilation.lean#L322) | propext, Classical.choice, Quot.sound |
| [`pairs_one`](Challenge.lean#L74) | [Proof](../SolvedMath/Dilation.lean#L369) | propext, Quot.sound |
| [`pairs_two`](Challenge.lean#L77) | [Proof](../SolvedMath/Dilation.lean#L398) | propext, Quot.sound |
| [`initial`](Challenge.lean#L80) | [Proof](../SolvedMath/Dilation.lean#L455) | propext, Quot.sound |
| [`border_range`](Challenge.lean#L86) | [Proof](../SolvedMath/Dilation.lean#L479) | propext, Classical.choice, Quot.sound |
| [`interval_criterion`](Challenge.lean#L90) | [Proof](../SolvedMath/Dilation.lean#L489) | propext, Classical.choice, Quot.sound |

Run from the repository root on Linux with Lean 4.35.0 and bubblewrap installed.

```sh
cd comparison
lake comparator --config P07/comparator.json --paranoid
```

The [sandboxed run](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) passed all six checkers. See [the output for this paper](../sandboxed-run.txt#L75-L83) and [verification conditions](../README.md#verification-conditions). No human certification is recorded here.

Published PDF SHA-256 is `00b854bdb58e409a2309d81d6a3c952732ab0a6e5abaebdf2e321d9c06b289d5`.
