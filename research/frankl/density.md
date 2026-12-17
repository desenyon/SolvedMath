# A quantitative projection bound for Frankl’s conjecture

Private Lean 4.34.1 research checkpoint, 17 December 2026. The unrestricted conjecture remains open in this project. The density result concerns a hypothetical minimum counterexample in an equivalent weighted formulation. A separate construction refutes a proposed shortcut. Neither result is a paper or a priority claim.

## Target and scope

[Frankl.Conjecture](Frankl/Base.lean) says that every union-closed finite family of finite sets having a nonempty member has an element in at least half the sets. Compare [Tian, page 1](https://arxiv.org/pdf/2608.25147#page=1) and [Costa and Sadhu, abstract](https://arxiv.org/pdf/2610.02295#page=1). The formalization allows the empty set, and the ambient type can be infinite.

The [previous argument](weighted.md), included here, proves equivalence with nonnegative real weights w that are increasing under inclusion. Each distinct row S has weight w(S). Write V for the union of the rows, W for total weight, f(x) for the weight of rows containing x, and N for the number of rows. A weighted failure has 2f(x) < W for every x in V. If the original conjecture fails, [choose_least](Minimum.lean) gives a weighted failure with the smallest possible number of active elements in its ambient type. We work with this choice.

## What is proved in Lean

For any x in V there exists a different y with

    2 W ≤ 4 f(y) + f(x).

For every least-frequent x, the row V without x is present and some different y satisfies

    2 W + w(V) ≤ 4 f(y) + f(x).

The top row has positive weight. Combining f(x) ≤ f(y) with W ≤ N w(V) shows that the largest weighted frequency as a proportion of W is at least

    2/5 + 1/(5N).

See [Least.transfer](Accounting.lean), [Least.coatom](Crown.lean), [Least.least_bound and Least.two_fifths](TwoFifths.lean) and [Least.row_count_bound](AllRows.lean). The statements about weights are unnormalized in Lean. The strict bound follows from the positive top weight. This does not give a 40% guarantee for every union-closed family. The smaller projections in the proof have the full half-frequency property by the choice of a least failure.

[Frankl.dense_iff](Density.lean) proves equivalence of the original conjecture with abundance for the class Narrow. This class includes the earlier restrictions, the projection cost conditions below, and the new strict density bound. Excluding the remaining weighted failures still requires a proof.

## Why the bound holds

Project each row by deleting x. Give a trace A total mass m(A) from its one or two original rows, and write u(A) for the weight of A with x adjoined, or zero if absent. Scores of retained elements are unchanged. The projected mass may decrease under inclusion.

[Repair](Repair.lean) proves an exact criterion for fitting an increasing nonnegative mass g within pointwise errors e(A) ≥ 0. The criterion is

    m(A) − m(B) ≤ e(A) + e(B)   whenever A ⊆ B.

Necessity follows from g(A) ≤ g(B). For sufficiency set g(B) to the maximum of zero and all m(A) − e(A) for A ⊆ B. The change of any signed score is at most the sum of the errors.

[Charges](Charges.lean) proves that a strict decrease for A ⊆ B forces A, A plus x and B plus x to be rows, with B absent. In addition,

    m(A) − m(B) ≤ w(A) ≤ u(A) ≤ u(B).

These local estimates apply to arbitrary increasing nonnegative weights on union-closed families. Taking e(A) = u(A)/2 covers every decrease. The total is f(x)/2 by [sum_upperAt](Accounting.lean). Applying the half-frequency statement to the repaired smaller family gives the first bound.

For a least-frequent x, the earlier broken-pair lemma supplies positive weights on a pair differing only at x. If y occurs only together with x, both rows in the pair omit y. The upper row then gives a strict frequency advantage for x over y, a contradiction. Taking the union of the rows omitting x shows V without x is present. The top trace cannot be the lower endpoint of a drop, and it cannot be the upper endpoint either because the x-free copy exists. Its error can be set to zero. This saves w(V)/2.

## A more selective cost estimate

Fix any nonempty proper retained ground K, with duplicate rows merged. By minimality there is a common probability law p on K giving a nonnegative expected signed score for every increasing projected mass. For each trace A write d(A) = 2p(A) − 1. The law can vary with K. For any such law, it suffices to cover decreases with

    A ⊆ B,   d(A) < 0 < d(B).

For every choice of nonnegative errors covering those decreases,

    ∑ p(y) (W − 2 f(y)) ≤ ∑ e(A) |d(A)|.

The left sum is over K. The right sum is over the distinct traces. [LocalCost](LocalCost.lean) uses the same increasing approximation built from negative-score traces only. Rows exactly on the cut cost zero. [Rows.cost_rule](Density.lean) gives the precise weighted inequality. This permits testing any proposed local error allocation without changing the reduction.

## A false strengthening

Deleting a **prescribed** x need not leave a probability law that succeeds in expectation on both the projection P and the paired traces T. It may also fail for P and the x-free family B. Each test here is simply uniform counting on the indicated family.

[Blocks](Blocks.lean) contains the two explicit six-coordinate factors R and G. R consists of the empty set and the first three coordinates together. G has 23 rows. With the last three coordinates all present it allows each choice on the first three. When exactly the j-th of the last three is missing, it allows every choice omitting first-coordinate j, and also all three first coordinates together. The small closure and frequency statements are proved by kernel reduction.

[Boxes](Boxes.lean) proves the product formulas on five disjoint blocks. Write R⁵ and G⁵ for the corresponding products. Put P = R⁵ ∪ G⁵ and B = R⁵ with the 30-element ground adjoined as one more row. The original family consists of B together with all nonempty rows of P with a new x adjoined. The paired family T is B without the empty set.

| Rows or coordinate group | P | B | T |
| --- | ---: | ---: | ---: |
| Number of rows | 6,436,375 | 33 | 32 |
| Signed count for each of 15 first-group elements | −279,841 | 1 | 2 |
| Signed count for each of 15 last-group elements | 3,637,901 | −31 | −30 |

The signed count is twice the occurrence count minus the family size. For every coordinate, 30 times its P score plus 3,917,774 times its T score is strictly negative. The same calculation holds using B. Taking any probability average proves incompatibility. [Clash](Clash.lean) checks both inequalities and [DeletionTest](DeletionTest.lean) verifies the original family, its sections and the obstruction.

The new x itself occurs in 6,436,374 of 6,436,407 rows. Frankl's conclusion holds here. This example leaves open a strategy that only asks for one suitable pivot, or imposes a least-frequency condition on x.

For reproduction and subsequent results see the [current checkpoint](README.md).
