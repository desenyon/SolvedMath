# The extremal ratio at each rank

This is the second Lean project for [the manuscript](../main.pdf). It proves the sharp factor for arbitrary finite simple matroids. The [first project](../lean/) proves the binary results. The two projects build separately.

[Expanded statement](lean/Fidelity.lean) · [Main proof](lean/MaxGap.lean) · [Declaration list](proof-map.tsv) · [Literature](../LITERATURE.md)

In rank $d+1$, the largest possible ratio, in the sense of a supremum, is $d$. This holds with either choice of order constraint and with either comparison parameter. Any common order admits a cover by $|E|-d$ bases. To see why this can be close to optimal, consider affine space. Every point other than the last point of an allowed basis has a line on which it comes first. The sums over lines define a linear map on functions. Its columns at these first points are linearly independent. The proof bounds its rank by the digit argument for lifted codes of Guo, Kopparty and Sudan.

## Proof guide

| Step | Lean files |
| --- | --- |
| Expansion in base $p$, where $p$ is a power of the characteristic, and count of exponent vectors without a shared zero digit | [Windows](lean/N/Windows.lean) |
| Vanishing line sums via Frobenius and low-degree univariate polynomials | [Line](lean/N/Line.lean) |
| Rank bound by polynomial evaluation and triangularity on first points | [Peel](lean/N/Peel.lean) |
| Affine matroid on the vectors represented by $(1,x)$ | [Affine](lean/N/Affine.lean) |
| Covering parameters, existence and the upper bound for every finite simple matroid | [Covers](lean/N/Covers.lean), [Ceiling](lean/N/Ceiling.lean) |
| At most one exceptional point per basis | [Last](lean/N/Last.lean) |
| Density and independent-set covers in affine space | [Parts](lean/N/Parts.lean) |
| Integer estimates and examples over actual finite fields | [Scale](lean/N/Scale.lean), [MaxGap](lean/MaxGap.lean) |

## Statement audit

The printed type of `Independent.maximum_gap` gives the unrestricted statement for finite matroids on a finite ambient type, including elements outside the ground set. Pairwise independence on the ground set, with equal arguments allowed, expresses simplicity. The labels for a common order need only be injective there. It expands all four parameters with the same conventions as the binary project. It gives an actual cover for each order and proves the inequalities for the minima.

The second clause treats every finite field of characteristic $c$ of the indicated size. It specifies the entire ground set, representation, rank and point count, and gives a necessary inequality for every order and every cover. The third clause constructs fields and matroids for each prime characteristic, rank and accuracy. The field is allowed to vary within that characteristic. The integer factor $dm-1$ on the larger proposed bound, compared with $m$ on the unrestricted minimum, gives the full quantified approximation to $d$.

## Verification

Run the following in this directory on Linux using the prerequisites in [the main guide](../#verification).

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 43 named results. Leanchecker [replayed 11 project modules](lean/local-replay.txt). Nanoda checked the [original export](lean/external.txt) and the [fresh export](lean/fresh.txt), each with 16,259 theorems including dependencies. The two files matched byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.
