# 02 · The 2-adic Valuation of Kurkov's Diagonal

[Project Diderot v1](https://projectdiderot.com/papers/ac9fd16e-807b-494e-9249-fa3bb4082444) · [PDF](../../papers/02-valuation/main.pdf) · [Detailed proof guide](../../papers/02-valuation/#formal-verification) · [Comparator configuration](comparator.json)

## Sections 1–5, Theorem 1 and Corollary 2

**Checked scope.** Folded rows, the residue table and its induction, and the diagonal valuations under the coefficient identities.

**Outside this check.** Deriving the necessary coefficient identities from Kurkov’s triangle via the generating function remains a paper argument.

**For human review.** Check the fields of `Identifications` before reading the conclusion. The recurrence and the parity and denominator hypotheses carry the mathematical work of passing from the original triangle to the modular model.

Compare the statement and definitions in [Challenge.lean](Challenge.lean) with the manuscript, then compare the [proof](../SolvedMath/Valuation.lean) with the reasoning in the text. The targets were extracted from the Lean development. A successful comparison alone cannot establish either correspondence. The only import in the challenge is Lean’s standard library, `Std`.

## 52 named targets

The left column links to the exact challenge statements, including supporting lemmas. The right column reports the transitive axioms of each proof from `#print axioms`. Intentional holes in the separate challenge are excluded from the proof build.

| Target | Implementation | Axioms |
| --- | --- | --- |
| [`phase_succ`](Challenge.lean#L9) | [Proof](../SolvedMath/Valuation.lean#L25) | propext, Quot.sound |
| [`inverse_data`](Challenge.lean#L15) | [Proof](../SolvedMath/Valuation.lean#L36) | None |
| [`table_transition`](Challenge.lean#L59) | [Proof](../SolvedMath/Valuation.lean#L88) | propext |
| [`memory_agrees`](Challenge.lean#L61) | [Proof](../SolvedMath/Valuation.lean#L92) | propext, Quot.sound |
| [`residues`](Challenge.lean#L63) | [Proof](../SolvedMath/Valuation.lean#L103) | propext, Quot.sound |
| [`odd_mul`](Challenge.lean#L70) | [Proof](../SolvedMath/Valuation.lean#L120) | propext |
| [`exact_iff`](Challenge.lean#L73) | [Proof](../SolvedMath/Valuation.lean#L124) | propext, Quot.sound |
| [`exact_product`](Challenge.lean#L75) | [Proof](../SolvedMath/Valuation.lean#L142) | propext, Quot.sound |
| [`cancel_odd`](Challenge.lean#L78) | [Proof](../SolvedMath/Valuation.lean#L151) | propext, Quot.sound |
| [`transfer`](Challenge.lean#L81) | [Proof](../SolvedMath/Valuation.lean#L179) | propext, Quot.sound |
| [`normalized`](Challenge.lean#L84) | [Proof](../SolvedMath/Valuation.lean#L186) | propext, Quot.sound |
| [`fac_positive`](Challenge.lean#L94) | [Proof](../SolvedMath/Valuation.lean#L206) | None |
| [`oddPart_odd`](Challenge.lean#L96) | [Proof](../SolvedMath/Valuation.lean#L211) | propext, Quot.sound |
| [`factorial_split`](Challenge.lean#L98) | [Proof](../SolvedMath/Valuation.lean#L217) | propext, Quot.sound |
| [`quotient_exact`](Challenge.lean#L100) | [Proof](../SolvedMath/Valuation.lean#L226) | propext, Quot.sound |
| [`even_index`](Challenge.lean#L107) | [Proof](../SolvedMath/Valuation.lean#L244) | propext, Quot.sound |
| [`ones_even`](Challenge.lean#L115) | [Proof](../SolvedMath/Valuation.lean#L261) | propext, Quot.sound |
| [`ones_odd`](Challenge.lean#L117) | [Proof](../SolvedMath/Valuation.lean#L267) | propext, Quot.sound |
| [`factorial_exact`](Challenge.lean#L119) | [Proof](../SolvedMath/Valuation.lean#L271) | propext, Quot.sound |
| [`bin_zero`](Challenge.lean#L132) | [Proof](../SolvedMath/Valuation.lean#L310) | None |
| [`bin_above`](Challenge.lean#L134) | [Proof](../SolvedMath/Valuation.lean#L312) | propext, Quot.sound |
| [`bin_symm`](Challenge.lean#L136) | [Proof](../SolvedMath/Valuation.lean#L323) | propext, Quot.sound |
| [`central_even`](Challenge.lean#L138) | [Proof](../SolvedMath/Valuation.lean#L345) | propext, Quot.sound |
| [`prefix_pascal`](Challenge.lean#L140) | [Proof](../SolvedMath/Valuation.lean#L352) | propext, Quot.sound |
| [`full_bin`](Challenge.lean#L143) | [Proof](../SolvedMath/Valuation.lean#L361) | propext, Quot.sound |
| [`split_pairs`](Challenge.lean#L145) | [Proof](../SolvedMath/Valuation.lean#L368) | propext, Quot.sound |
| [`positive_even_sum`](Challenge.lean#L149) | [Proof](../SolvedMath/Valuation.lean#L379) | propext, Quot.sound |
| [`sum_mod`](Challenge.lean#L152) | [Proof](../SolvedMath/Valuation.lean#L392) | propext, Quot.sound |
| [`secant_odd`](Challenge.lean#L159) | [Proof](../SolvedMath/Valuation.lean#L406) | propext, Quot.sound |
| [`convolution_odd`](Challenge.lean#L165) | [Proof](../SolvedMath/Valuation.lean#L425) | propext, Quot.sound |
| [`odd_index`](Challenge.lean#L171) | [Proof](../SolvedMath/Valuation.lean#L451) | propext, Quot.sound |
| [`ones_positive`](Challenge.lean#L174) | [Proof](../SolvedMath/Valuation.lean#L464) | propext, Quot.sound |
| [`single_bit`](Challenge.lean#L176) | [Proof](../SolvedMath/Valuation.lean#L473) | propext, Quot.sound |
| [`strip`](Challenge.lean#L178) | [Proof](../SolvedMath/Valuation.lean#L496) | propext, Classical.choice, Quot.sound |
| [`exceptional`](Challenge.lean#L181) | [Proof](../SolvedMath/Valuation.lean#L511) | propext, Classical.choice, Quot.sound |
| [`diagonal`](Challenge.lean#L191) | [Proof](../SolvedMath/Valuation.lean#L561) | propext, Quot.sound |
| [`divisibility`](Challenge.lean#L194) | [Proof](../SolvedMath/Valuation.lean#L567) | propext, Classical.choice, Quot.sound |
| [`even_pair`](Challenge.lean#L204) | [Proof](../SolvedMath/Valuation.lean#L612) | propext, Quot.sound |
| [`first_coefficients`](Challenge.lean#L206) | [Proof](../SolvedMath/Valuation.lean#L619) | propext, Quot.sound |
| [`four_factors`](Challenge.lean#L209) | [Proof](../SolvedMath/Valuation.lean#L632) | propext, Quot.sound |
| [`long_factors`](Challenge.lean#L211) | [Proof](../SolvedMath/Valuation.lean#L647) | propext, Quot.sound |
| [`tail_vanishes`](Challenge.lean#L213) | [Proof](../SolvedMath/Valuation.lean#L658) | propext, Quot.sound |
| [`square_mod`](Challenge.lean#L215) | [Proof](../SolvedMath/Valuation.lean#L665) | propext, Quot.sound |
| [`coeff_period`](Challenge.lean#L217) | [Proof](../SolvedMath/Valuation.lean#L673) | propext, Quot.sound |
| [`weighted_mod`](Challenge.lean#L224) | [Proof](../SolvedMath/Valuation.lean#L704) | propext, Quot.sound |
| [`fullStep_eq`](Challenge.lean#L242) | [Proof](../SolvedMath/Valuation.lean#L752) | propext, Quot.sound |
| [`unique_states`](Challenge.lean#L245) | [Proof](../SolvedMath/Valuation.lean#L759) | propext, Quot.sound |
| [`first_entries`](Challenge.lean#L260) | [Proof](../SolvedMath/Valuation.lean#L785) | None |
| [`boundaries`](Challenge.lean#L265) | [Proof](../SolvedMath/Valuation.lean#L791) | propext |
| [`folded_rows`](Challenge.lean#L270) | [Proof](../SolvedMath/Valuation.lean#L805) | propext, Quot.sound |
| [`coefficient_bridge`](Challenge.lean#L284) | [Proof](../SolvedMath/Valuation.lean#L831) | propext, Quot.sound |
| [`kurkov_conditional`](Challenge.lean#L287) | [Proof](../SolvedMath/Valuation.lean#L840) | propext, Classical.choice, Quot.sound |

Run from the repository root on Linux with Lean 4.35.0 and bubblewrap installed.

```sh
cd comparison
lake comparator --config P02/comparator.json --paranoid
```

The [sandboxed run](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) passed all six checkers. See [the output for this paper](../sandboxed-run.txt#L30-L38) and [verification conditions](../README.md#verification-conditions). No human certification is recorded here.

Published PDF SHA-256 is `9097a2a84a73c3e45e153e9ade11d7d18eb484729feac2b3d73b04fdcf97a8b5`.
