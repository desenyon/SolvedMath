# 06 · A Golden-Ratio Bound for a Shifted Complementary Equation

[Project Diderot v1](https://projectdiderot.com/papers/c64c136a-0af9-44a8-989c-bb7a35efa8b1) · [PDF](../../papers/06-golden/main.pdf) · [Detailed proof guide](../../papers/06-golden/#formal-verification) · [Comparator configuration](comparator.json)

## Section 4, periodic comparison

**Checked scope.** Construction of the inverse profile, transfer under the counting hypotheses, the mean identity and the oscillation bound.

**Outside this check.** The original complementary sequence, grid argument, finite small-shift verification, final extrema and automaton remain outside Lean.

**For human review.** Read the hypotheses of `transfer` against the counting formula. The proof of `constantOscillation` constructs the iterates from a constant profile. It does not by itself bound the original sequence.

Compare the statement and definitions in [Challenge.lean](Challenge.lean) with the manuscript, then compare the [proof](../SolvedMath/Golden.lean) with the reasoning in the text. The targets were extracted from the Lean development. A successful comparison alone cannot establish either correspondence. The only import in the challenge is Lean’s standard library, `Std`.

## 38 named targets

The left column links to the exact challenge statements, including supporting lemmas. The right column reports the transitive axioms of each proof from `#print axioms`. Intentional holes in the separate challenge are excluded from the proof build.

| Target | Implementation | Axioms |
| --- | --- | --- |
| [`twiceQ`](Challenge.lean#L21) | [Proof](../SolvedMath/Golden.lean#L36) | propext, Quot.sound |
| [`sandwich`](Challenge.lean#L24) | [Proof](../SolvedMath/Golden.lean#L43) | propext, Classical.choice, Quot.sound |
| [`transfer`](Challenge.lean#L32) | [Proof](../SolvedMath/Golden.lean#L75) | propext, Classical.choice, Quot.sound |
| [`overlapping`](Challenge.lean#L40) | [Proof](../SolvedMath/Golden.lean#L89) | propext, Classical.choice, Quot.sound |
| [`fPeriod`](Challenge.lean#L47) | [Proof](../SolvedMath/Golden.lean#L98) | propext, Classical.choice, Quot.sound |
| [`periodMultiple`](Challenge.lean#L50) | [Proof](../SolvedMath/Golden.lean#L110) | propext |
| [`qPeriod`](Challenge.lean#L53) | [Proof](../SolvedMath/Golden.lean#L118) | propext, Classical.choice, Quot.sound |
| [`invMono`](Challenge.lean#L57) | [Proof](../SolvedMath/Golden.lean#L133) | propext, Quot.sound |
| [`invStep`](Challenge.lean#L60) | [Proof](../SolvedMath/Golden.lean#L139) | propext, Quot.sound |
| [`invDist`](Challenge.lean#L63) | [Proof](../SolvedMath/Golden.lean#L145) | propext, Classical.choice, Quot.sound |
| [`fBounds`](Challenge.lean#L66) | [Proof](../SolvedMath/Golden.lean#L159) | propext, Classical.choice, Quot.sound |
| [`qDown`](Challenge.lean#L69) | [Proof](../SolvedMath/Golden.lean#L166) | propext, Quot.sound |
| [`fRise`](Challenge.lean#L78) | [Proof](../SolvedMath/Golden.lean#L182) | propext, Classical.choice, Quot.sound |
| [`fFall`](Challenge.lean#L81) | [Proof](../SolvedMath/Golden.lean#L194) | propext, Classical.choice, Quot.sound |
| [`qFall`](Challenge.lean#L85) | [Proof](../SolvedMath/Golden.lean#L208) | propext, Classical.choice, Quot.sound |
| [`qRise`](Challenge.lean#L89) | [Proof](../SolvedMath/Golden.lean#L219) | propext, Classical.choice, Quot.sound |
| [`riseScale`](Challenge.lean#L98) | [Proof](../SolvedMath/Golden.lean#L238) | propext, Classical.choice, Quot.sound |
| [`periodInt`](Challenge.lean#L101) | [Proof](../SolvedMath/Golden.lean#L287) | propext, Quot.sound |
| [`oscillation`](Challenge.lean#L104) | [Proof](../SolvedMath/Golden.lean#L300) | propext, Classical.choice, Quot.sound |
| [`sumAppend`](Challenge.lean#L112) | [Proof](../SolvedMath/Golden.lean#L329) | propext |
| [`sumSlide`](Challenge.lean#L115) | [Proof](../SolvedMath/Golden.lean#L337) | propext, Quot.sound |
| [`sumPeriod`](Challenge.lean#L118) | [Proof](../SolvedMath/Golden.lean#L346) | propext, Quot.sound |
| [`fAtPeak`](Challenge.lean#L127) | [Proof](../SolvedMath/Golden.lean#L369) | propext, Classical.choice, Quot.sound |
| [`fAfterPeak`](Challenge.lean#L130) | [Proof](../SolvedMath/Golden.lean#L378) | propext, Classical.choice, Quot.sound |
| [`pieceSum`](Challenge.lean#L134) | [Proof](../SolvedMath/Golden.lean#L388) | propext, Classical.choice, Quot.sound |
| [`peakMonotone`](Challenge.lean#L139) | [Proof](../SolvedMath/Golden.lean#L413) | propext, Classical.choice, Quot.sound |
| [`sumPieces`](Challenge.lean#L142) | [Proof](../SolvedMath/Golden.lean#L424) | propext, Classical.choice, Quot.sound |
| [`fSum`](Challenge.lean#L147) | [Proof](../SolvedMath/Golden.lean#L444) | propext, Classical.choice, Quot.sound |
| [`sumQ`](Challenge.lean#L151) | [Proof](../SolvedMath/Golden.lean#L457) | propext, Quot.sound |
| [`sumShift`](Challenge.lean#L154) | [Proof](../SolvedMath/Golden.lean#L467) | propext, Quot.sound |
| [`meanIdentity`](Challenge.lean#L158) | [Proof](../SolvedMath/Golden.lean#L479) | propext, Classical.choice, Quot.sound |
| [`peakDist`](Challenge.lean#L163) | [Proof](../SolvedMath/Golden.lean#L494) | propext, Classical.choice, Quot.sound |
| [`scanCorrect`](Challenge.lean#L170) | [Proof](../SolvedMath/Golden.lean#L514) | propext, Quot.sound |
| [`inverseCorrect`](Challenge.lean#L179) | [Proof](../SolvedMath/Golden.lean#L536) | propext, Classical.choice, Quot.sound |
| [`qUp`](Challenge.lean#L181) | [Proof](../SolvedMath/Golden.lean#L561) | propext, Quot.sound |
| [`iterateStep`](Challenge.lean#L188) | [Proof](../SolvedMath/Golden.lean#L574) | propext, Classical.choice, Quot.sound |
| [`trajectoryExists`](Challenge.lean#L191) | [Proof](../SolvedMath/Golden.lean#L583) | propext, Classical.choice, Quot.sound |
| [`constantOscillation`](Challenge.lean#L194) | [Proof](../SolvedMath/Golden.lean#L590) | propext, Classical.choice, Quot.sound |

Run from the repository root on Linux with Lean 4.35.0 and bubblewrap installed.

```sh
cd comparison
lake comparator --config P06/comparator.json --paranoid
```

The [sandboxed run](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) passed all six checkers. See [the output for this paper](../sandboxed-run.txt#L66-L74) and [verification conditions](../README.md#verification-conditions). No human certification is recorded here.

Published PDF SHA-256 is `eb77fbb4398ae6a290536dc3581e58fc352f604eb52b94c729b40fb27c46d86e`.
