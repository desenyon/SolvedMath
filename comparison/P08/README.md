# 08 · A Dominant Root Does Not Ensure Rationality in Stanley's Coefficient Problem

[Project Diderot v1](https://projectdiderot.com/papers/3c392f6b-5133-475f-9e7c-71fc51136bc2) · [PDF](../../papers/08-coefficients/main.pdf) · [Detailed proof guide](../../papers/08-coefficients/#formal-verification) · [Comparator configuration](comparator.json)

## Sections 2–4, including equation (5)

**Checked scope.** Finite coefficient counts, the conditional local error estimate, overlap loss and separated digit windows.

**Outside this check.** The identification with the product and the infinite arguments for nonrationality and analytic continuation remain outside Lean.

**For human review.** Check the hypotheses of `local_quarter` and the finite window in `finite_count`. Counting endpoints in a finite family does not prove either generating-function theorem.

Compare the statement and definitions in [Challenge.lean](Challenge.lean) with the manuscript, then compare the [proof](../SolvedMath/Coefficients.lean) with the reasoning in the text. The targets were extracted from the Lean development. A successful comparison alone cannot establish either correspondence. The only import in the challenge is Lean’s standard library, `Std`.

## 43 named targets

The left column links to the exact challenge statements, including supporting lemmas. The right column reports the transitive axioms of each proof from `#print axioms`. Intentional holes in the separate challenge are excluded from the proof build.

| Target | Implementation | Axioms |
| --- | --- | --- |
| [`total_mono`](Challenge.lean#L11) | [Proof](../SolvedMath/Coefficients.lean#L23) | propext, Quot.sound |
| [`total_congr`](Challenge.lean#L14) | [Proof](../SolvedMath/Coefficients.lean#L36) | propext, Quot.sound |
| [`marked_run`](Challenge.lean#L17) | [Proof](../SolvedMath/Coefficients.lean#L44) | propext, Quot.sound |
| [`zero_run`](Challenge.lean#L20) | [Proof](../SolvedMath/Coefficients.lean#L52) | propext, Quot.sound |
| [`interval_total`](Challenge.lean#L23) | [Proof](../SolvedMath/Coefficients.lean#L65) | propext, Quot.sound |
| [`stopping_scale`](Challenge.lean#L26) | [Proof](../SolvedMath/Coefficients.lean#L80) | propext, Classical.choice, Quot.sound |
| [`local_quarter`](Challenge.lean#L31) | [Proof](../SolvedMath/Coefficients.lean#L100) | propext, Classical.choice, Quot.sound |
| [`cover_on_run`](Challenge.lean#L41) | [Proof](../SolvedMath/Coefficients.lean#L128) | propext, Classical.choice, Quot.sound |
| [`many_runs`](Challenge.lean#L45) | [Proof](../SolvedMath/Coefficients.lean#L161) | propext, Quot.sound |
| [`size_majority`](Challenge.lean#L52) | [Proof](../SolvedMath/Coefficients.lean#L180) | propext, Quot.sound |
| [`initial_majority`](Challenge.lean#L57) | [Proof](../SolvedMath/Coefficients.lean#L196) | propext, Classical.choice, Quot.sound |
| [`disjoint_weights`](Challenge.lean#L62) | [Proof](../SolvedMath/Coefficients.lean#L223) | propext, Quot.sound |
| [`merge_cell`](Challenge.lean#L65) | [Proof](../SolvedMath/Coefficients.lean#L241) | propext, Quot.sound |
| [`merge_sum`](Challenge.lean#L71) | [Proof](../SolvedMath/Coefficients.lean#L266) | propext, Quot.sound |
| [`overlap_cost`](Challenge.lean#L77) | [Proof](../SolvedMath/Coefficients.lean#L283) | propext, Quot.sound |
| [`prescribed_overlap`](Challenge.lean#L83) | [Proof](../SolvedMath/Coefficients.lean#L298) | propext, Classical.choice, Quot.sound |
| [`cut_exists`](Challenge.lean#L95) | [Proof](../SolvedMath/Coefficients.lean#L329) | propext, Classical.choice, Quot.sound |
| [`window_cuts`](Challenge.lean#L98) | [Proof](../SolvedMath/Coefficients.lean#L349) | propext, Classical.choice, Quot.sound |
| [`no_interior`](Challenge.lean#L103) | [Proof](../SolvedMath/Coefficients.lean#L373) | propext, Classical.choice, Quot.sound |
| [`window_iff`](Challenge.lean#L110) | [Proof](../SolvedMath/Coefficients.lean#L392) | propext, Classical.choice, Quot.sound |
| [`total_add`](Challenge.lean#L121) | [Proof](../SolvedMath/Coefficients.lean#L417) | propext, Quot.sound |
| [`windows_per_block`](Challenge.lean#L124) | [Proof](../SolvedMath/Coefficients.lean#L427) | propext, Classical.choice, Quot.sound |
| [`symmetric_windows`](Challenge.lean#L131) | [Proof](../SolvedMath/Coefficients.lean#L451) | propext, Classical.choice, Quot.sound |
| [`span_of_small_blocks`](Challenge.lean#L139) | [Proof](../SolvedMath/Coefficients.lean#L470) | propext, Quot.sound |
| [`total_split`](Challenge.lean#L146) | [Proof](../SolvedMath/Coefficients.lean#L502) | propext |
| [`separated_windows`](Challenge.lean#L149) | [Proof](../SolvedMath/Coefficients.lean#L511) | propext, Quot.sound |
| [`separated_count`](Challenge.lean#L154) | [Proof](../SolvedMath/Coefficients.lean#L527) | propext, Quot.sound |
| [`count_separated_blocks`](Challenge.lean#L168) | [Proof](../SolvedMath/Coefficients.lean#L554) | propext, Classical.choice, Quot.sound |
| [`gap_step`](Challenge.lean#L188) | [Proof](../SolvedMath/Coefficients.lean#L595) | propext, Classical.choice, Quot.sound |
| [`gap_diameter`](Challenge.lean#L192) | [Proof](../SolvedMath/Coefficients.lean#L616) | propext, Classical.choice, Quot.sound |
| [`gap_formula`](Challenge.lean#L195) | [Proof](../SolvedMath/Coefficients.lean#L626) | propext, Classical.choice, Quot.sound |
| [`Radix.split`](Challenge.lean#L202) | [Proof](../SolvedMath/Coefficients.lean#L643) | propext, Quot.sound |
| [`Radix.reflect`](Challenge.lean#L205) | [Proof](../SolvedMath/Coefficients.lean#L662) | propext, Quot.sound |
| [`Radix.adjacent`](Challenge.lean#L208) | [Proof](../SolvedMath/Coefficients.lean#L685) | propext, Classical.choice, Quot.sound |
| [`Radix.strict`](Challenge.lean#L211) | [Proof](../SolvedMath/Coefficients.lean#L720) | propext, Classical.choice, Quot.sound |
| [`Radix.mono`](Challenge.lean#L213) | [Proof](../SolvedMath/Coefficients.lean#L730) | propext, Classical.choice, Quot.sound |
| [`Radix.small_block`](Challenge.lean#L215) | [Proof](../SolvedMath/Coefficients.lean#L735) | propext, Classical.choice, Quot.sound |
| [`Radix.boundary`](Challenge.lean#L218) | [Proof](../SolvedMath/Coefficients.lean#L748) | propext, Classical.choice, Quot.sound |
| [`Radix.local_block`](Challenge.lean#L221) | [Proof](../SolvedMath/Coefficients.lean#L773) | propext, Classical.choice, Quot.sound |
| [`Radix.window_formula`](Challenge.lean#L227) | [Proof](../SolvedMath/Coefficients.lean#L810) | propext, Classical.choice, Quot.sound |
| [`readDigits_radix`](Challenge.lean#L242) | [Proof](../SolvedMath/Coefficients.lean#L845) | propext, Quot.sound |
| [`gap_mono`](Challenge.lean#L245) | [Proof](../SolvedMath/Coefficients.lean#L857) | propext, Classical.choice, Quot.sound |
| [`finite_count`](Challenge.lean#L248) | [Proof](../SolvedMath/Coefficients.lean#L873) | propext, Classical.choice, Quot.sound |

Run from the repository root on Linux with Lean 4.35.0 and bubblewrap installed.

```sh
cd comparison
lake comparator --config P08/comparator.json --paranoid
```

The [sandboxed run](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) passed all six checkers. See [the output for this paper](../sandboxed-run.txt#L84-L92) and [verification conditions](../README.md#verification-conditions). No human certification is recorded here.

Published PDF SHA-256 is `e4e1246e51c968be96615a40503c5e6f72ec7b4eb4fe7e58d88d7651a180a948`.
