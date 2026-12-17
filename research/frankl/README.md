# Repeated traces and internal edges

Research checkpoint, 17 December 2026. Frankl’s union-closed sets conjecture remains open here. This directory holds Lean proofs of reductions and conditional bounds. It contains no paper or claim of priority.

## Scope

[Frankl.Conjecture](Frankl/Base.lean) asks whether every finite union-closed family containing a nonempty set has an element in at least half its members. Compare the [Costa–Sadhu abstract](https://arxiv.org/pdf/2610.02295#page=1) and [Tian on the empty-set convention](https://arxiv.org/pdf/2608.25147#page=1). The empty set is allowed. Each distinct set is a row. The active elements form their union.

A weight w is nonnegative and weakly increasing with inclusion. W is its total and f(y) its total on rows containing y. The score of y is 2 f(y) − W. A common law is a probability distribution on active elements whose mean score is nonnegative for every such w. A least weighted failure has strictly negative scores on all active elements and the minimum possible number of active elements among weighted failures in the ambient type. [Earlier equivalences](weighted.md) explain why an unrestricted counterexample would imply one of these failures. See also [the preceding checkpoint](joint.md).

## When one trace is repeated

Delete x and keep the distinct traces P. A trace is repeated if it has preimages both with and without x. The two copy weights, counting a missing copy as zero, split into their maximum and minimum. The [maximum](Remainder.lean) is increasing on P. Only repeated traces can have positive minimum weight.

Suppose S is the only repeated trace, and P has an active element. The [transfer](OneTrace.lean) of a common law on P to the original table fails precisely when there is an increasing weight g on P and a number 0 ≤ e ≤ g(S) such that every retained score is negative after adding a copy of S of weight e. These inequalities concern *all* retained elements. For the reverse implication [Truncation](Truncation.lean) uses min(g,e) lifted to each original row and max(g−e,0) on P. When P itself has a common law, [UnitCost](UnitCost.lean) proves that e can be normalized to one. In this normalization g(S) ≥ 1, scores inside S must be below −1 and scores outside S below 1.

## Least weighted failures

For a least-frequent pivot in a least weighted failure, [ThreeTwins](ThreeTwins.lean) forces a strict inclusion chain of three repeated traces ending at the full retained ground set. [SupportLoss](SupportLoss.lean) proves that for each projected common law at least two different repeated traces with positive minimum weight each have probability below 1/2.

Let n count the active elements, N the nonempty rows, and a the largest weighted frequency. For any positive integer d and nonnegative integer k with N^d ≤ 2^k, [Cube.strict_rate](Sparse.lean) proves

    2 d n (W − 2a) < k W.

In particular, N^7 ≤ 4^n forces some frequency strictly above 3W/7. The condition N^9 ≤ 4^n forces one strictly above 4W/9. The hypotheses include minimum active ground size among weighted failures. These results give no unconditional four-ninths bound for arbitrary families.

Each repeated trace corresponds to an edge of the Boolean cube. Its contribution is its lower endpoint’s weight. [LocalEdges](LocalEdges.lean) bounds that weight sum from below in each direction using the projected common law. The row missing only a least-frequent element gives strict slack. [CubeCount](CubeCount.lean) proves a dyadic internal-edge estimate by splitting the family in one direction. For the classical edge-isoperimetric context see [Ellis, Keller and Lifshitz](https://arxiv.org/pdf/1702.01675#page=1). [PowerRows](PowerRows.lean) uses products to handle rational rates, and [CubeRate](CubeRate.lean) sums over the layers of a weight. All arithmetic in this comparison uses integer powers. No external isoperimetric theorem is assumed.

[Subcube](Subcube.lean), [EdgeClasses](EdgeClasses.lean) and [Interior](Interior.lean) supply the pieces for finer estimates within groups of rows. They include a bound for classes constant along selected edges, a sum identity after removing the top, bottom and zero-weight rows, and a lower bound within the remaining rows. The proposed next application is described separately in the handoff.

## Reproduction

Use Lean 4.34.1 with the pinned mathlib, Git, Bash, GNU coreutils and Python 3.11 or later. From the extracted directory run

```sh
sha256sum --check --quiet SHA256SUMS
lake exe cache get $(grep -h '^import Mathlib' *.lean Frankl/*.lean | cut -d' ' -f2 | sort -u)
bash replay.sh
```

[Audit](Audit.lean) checks 934 theorem declarations, including helpers, in 97 proof modules. The only permitted background axioms are propext, Classical.choice and Quot.sound. The [build](build.sh) rejects warnings, runs both kernel replays and records [the audit](audit.txt). The five Python checks retained from prior cycles are diagnostics. No Lean theorem relies on their outputs.
