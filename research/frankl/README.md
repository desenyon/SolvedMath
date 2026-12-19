# Local constraints on union-closed families

Research checkpoint, 19 December 2026. **Frankl’s conjecture remains open here.** The results below concern a hypothetical least weighted failure. The separate [eight-set example](CoveringCheck.lean) tests an auxiliary claim in the literature.

## Problem and hypotheses

[Frankl.Conjecture](Frankl/Base.lean) asks whether a finite union-closed family containing at least one nonempty set must have some element in at least half its sets. The empty set is allowed. Each distinct set is one row. The union of the rows is the ground set.

Give row $A$ a nonnegative real weight $w(A)$ that is weakly increasing under inclusion. Let $W$ be the total weight and $f(x)$ the weight of rows containing $x$. A failure has $2 f(x)<W$ for each ground element. A **least weighted failure** minimizes the number of ground elements among these failures in the same ambient type. The [weighted reduction](weighted.md) explains how a failure of the original conjecture would give one. See [the earlier edge estimates](edges.md) for the global size tests and definitions.

Write $M$ for the positive-weight rows excluding the empty set and the whole ground set. Fix a positive integer $d$ and assume the frequency cap
$$
2d f(x) \le (d-1)W \qquad \text{for all }x.
$$
The cases $d=7$ and $d=9$ give caps of $3W/7$ and $4W/9$. The results use this additional hypothesis.

## A connected component with many simultaneous additions

[Cube.choose_partners](Simultaneous.lean) chooses one partner $g(x)\ne x$ for every ground element. Fix any nonempty subset $D$ of the ground set. Connect two rows of $M$ if one is obtained from the other by adding a single element of $D$. For a row $A$, let $T$ be the set of all $x\in D$ for which

* $x$ and $g(x)$ are absent from $A$,
* $A\cup\{x\}$ is a row, and
* $A\cup\{g(x)\}$ is absent from the family.

[Cube.joint_face](JointFace.lean) proves that some $A\in M$ has both
$$
|C(A)|^d>4^{|D|} \qquad\text{and}\qquad d|T|>|D|,
$$
where $C(A)$ is its connected component. Moreover $A\cup B$ is a row for every $B\subseteq T$. The same partners work for **every** choice of $D$. They need not be distinct from each other. The obstruction to adding a partner is asserted only at the base row $A$.

Here is the proof in three steps.

1. On deleting $x$, take the heavier weight on each resulting trace. A common law on the smaller family supplies a partner $z$ with nonnegative score for those weights. [Partners](Partners.lean) shows that the total weight at the starts of $x$-edges is at least $W-2f(z)$ plus twice the part at starts containing $z$.
2. When both $x$ and $z$ can be added separately, union closure lets us add both. Adding $z$ sends such starts injectively into starts containing $z$ without reducing weight. [Blocked](Blocked.lean) cancels these terms. The remaining starts where $z$ is absent and cannot be added have weight at least $W-2f(z)$. Their positive-weight edges lie entirely in $M$. Since $M$ has weight strictly below $W$, the mean number of qualifying additions in $D$ exceeds $|D|/d$. [Simultaneous](Simultaneous.lean) also allows arbitrary nonnegative costs on $D$ of positive total.
3. Some component beats the same mean. The [internal edge bound](Subcube.lean) then forces its size, and some row in that component beats the mean threshold. [Faces](Faces.lean) uses union closure to realize all combinations of the additions. [LocalRate](LocalRate.lean) also gives an inequality for any labeling constant along the selected edges, with an explicit term for rows missing exactly one element.

The argument has no upper bound excluding components of this size. It gives no unconditional frequency bound of $4/9$.

## Equality at three sevenths

Now take $d=7$. Earlier results force equality in every frequency. Deleting $x$ leaves a trace $S$. Its upper copy is $S\cup\{x\}$ and its lower copy is $S$. A trace having both copies is called paired. The [choices](ProfileMatching.lean) for $x$ are the elements with nonnegative score on the family avoiding $x$ under the [test weight](Lower.lean) given by the lower weight plus twice the upper weight, with zero for any missing upper copy.

* [TightSlice](TightSlice.lean) shows that two increasing tests on the projected family have zero mean score separately under any common law. One takes the heavier copy and the other counts upper copies containing a given choice.
* [SliceMatching](SliceMatching.lean) uses Hall’s theorem. [ProfileMatching](ProfileMatching.lean) matches the full trace and every upper-only trace containing some choice to distinct, strictly smaller paired traces. Each match preserves the upper weight and membership of **every** choice. For each positive upper weight and each nonempty proper subset of the choices, the number of paired traces having exactly that subset equals the number of upper-only traces having it.
* [Boundary.four_high](TopPairs.lean) forces at least **four** paired traces of top weight for every $x$. The full trace and its match both contain every choice. On the rows avoiding $x$, a common law is supported on choices and the upper weight has zero mean score. On its top level the two traces each contribute one, while each other trace contributes at least minus one. Two more traces are necessary. Equality of upper and lower weights on pairs follows from [Boundary.flat](Flat.lean).

These restrictions leave the equality case unresolved.

## Check of a proposed covering lemma

[Lemma 4.1 of arXiv:1711.02665v6](https://arxiv.org/pdf/1711.02665v6#page=5) asks for an integer $l$ such that the family has at most $2^l-1$ members and one element occurs in at least $2^{l-1}$ of them. On four elements take all triples, the full set, and all pairs containing one fixed element. There are eight sets with frequencies 7, 5, 5, 5. The first inequality forces $l\ge4$, making the second impossible. [CoveringCheck](CoveringCheck.lean) verifies the failure of the lemma and verifies that this family satisfies Frankl’s conclusion.

## Reproduction

Use Lean 4.34.1 with the pinned mathlib, Git, Bash, GNU coreutils and Python 3.11 or later. From the extracted directory run

```sh
sha256sum --check --quiet SHA256SUMS
lake exe cache get $(grep -h '^import Mathlib' *.lean Frankl/*.lean | cut -d' ' -f2 | sort -u)
bash replay.sh
```

[Audit](Audit.lean) checks 1,017 theorem declarations, including helpers, in 109 proof modules. The only permitted background axioms are propext, Classical.choice and Quot.sound. The [build](build.sh) rejects warnings, runs both kernel replays and records [the audit](audit.txt). The five Python checks retained from prior cycles are diagnostics. No Lean theorem relies on their outputs.
