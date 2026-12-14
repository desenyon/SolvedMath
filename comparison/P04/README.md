# 04 · Coincidences Between Consecutive Shifts of a Complementary Equation

[Project Diderot v1](https://projectdiderot.com/papers/262b3f5a-0ca4-48b5-8ca7-a7fe1b67031e) · [PDF](../../papers/04-coincidences/main.pdf) · [Detailed proof guide](../../papers/04-coincidences/#formal-verification) · [Comparator configuration](comparator.json)

## Section 4, Theorem 4 and equation (7)

**Checked scope.** Coincidences, a counting bound and unbounded gaps for the explicit rows at offsets 6 and 7.

**Outside this check.** The derivation of the rows from complementarity, signs, limiting densities and other offsets remain outside Lean.

**For human review.** Check the two explicit row formulas and the stopping rule. The formal counting proof splits arithmetic progressions. The manuscript counts by depth. This difference affects the argument-faithfulness question.

Compare the statement and definitions in [Challenge.lean](Challenge.lean) with the manuscript, then compare the [proof](../SolvedMath/Coincidences.lean) with the reasoning in the text. The targets were extracted from the Lean development. A successful comparison alone cannot establish either correspondence. The only import in the challenge is Lean’s standard library, `Std`.

## 13 named targets

The left column links to the exact challenge statements, including supporting lemmas. The right column reports the transitive axioms of each proof from `#print axioms`. Intentional holes in the separate challenge are excluded from the proof build.

| Target | Implementation | Axioms |
| --- | --- | --- |
| [`next_hit`](Challenge.lean#L15) | [Proof](../SolvedMath/Coincidences.lean#L25) | propext, Quot.sound |
| [`arbitrarily_large`](Challenge.lean#L17) | [Proof](../SolvedMath/Coincidences.lean#L30) | propext, Quot.sound |
| [`infinitely_many`](Challenge.lean#L19) | [Proof](../SolvedMath/Coincidences.lean#L37) | propext, Quot.sound |
| [`progression_bound`](Challenge.lean#L25) | [Proof](../SolvedMath/Coincidences.lean#L98) | propext, Quot.sound |
| [`sparse`](Challenge.lean#L28) | [Proof](../SolvedMath/Coincidences.lean#L121) | propext, Quot.sound |
| [`sparse_up_to`](Challenge.lean#L30) | [Proof](../SolvedMath/Coincidences.lean#L135) | propext, Quot.sound |
| [`empty_interval`](Challenge.lean#L33) | [Proof](../SolvedMath/Coincidences.lean#L160) | propext, Classical.choice, Quot.sound |
| [`unbounded_gaps`](Challenge.lean#L36) | [Proof](../SolvedMath/Coincidences.lean#L222) | propext, Classical.choice, Quot.sound |
| [`same_bits`](Challenge.lean#L46) | [Proof](../SolvedMath/Coincidences.lean#L257) | propext, Quot.sound |
| [`row_equal`](Challenge.lean#L53) | [Proof](../SolvedMath/Coincidences.lean#L274) | propext, Quot.sound |
| [`row_gaps`](Challenge.lean#L55) | [Proof](../SolvedMath/Coincidences.lean#L293) | propext, Classical.choice, Quot.sound |
| [`count_triples`](Challenge.lean#L61) | [Proof](../SolvedMath/Coincidences.lean#L301) | propext, Quot.sound |
| [`row_sparse`](Challenge.lean#L63) | [Proof](../SolvedMath/Coincidences.lean#L325) | propext, Quot.sound |

Run from the repository root on Linux with Lean 4.35.0 and bubblewrap installed.

```sh
cd comparison
lake comparator --config P04/comparator.json --paranoid
```

The [sandboxed run](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) passed all six checkers. See [the output for this paper](../sandboxed-run.txt#L48-L56) and [verification conditions](../README.md#verification-conditions). No human certification is recorded here.

Published PDF SHA-256 is `09dae16080e47d671c42aa6fc4375d5a119b065165cc21d4118261608b223bbe`.
