# Covering binary projective geometries by bases without broken circuits

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Both parts of [Jafari and Moghaddamzadeh’s Question 7](https://hexagonmath.org/pdf/2612.05078v1#page=48) have negative answers. In the simple binary matroid of the 127 nonzero vectors of dimension seven, the proposed density is 21 and 22 independent sets suffice. For every order, at least 25 bases without broken circuits are needed. This also disproves the proposed upper bound for every prescribed initial basis of this matroid.

In rank $d$, put $D=\max\{\lambda,\operatorname{dec}+1\}$. For each positive integer $r$, every common order requires at least $(2-1/r)D$ bases when $d\ge 2048r^3$. The exact optimum in rank seven and a matching asymptotic upper bound are outside the result.

## Proof guide

Fix the order. Each point appearing in one of the first $t+1$ positions of an allowed basis is the first nonzero point of the subspace spanned by the rest of that basis starting there. Its indicator is a product of at most $t$ affine linear functions in binary coordinates. The indicators for distinct first points are linearly independent by triangular evaluation. The dimension bound for squarefree polynomials now controls the union of all those initial segments, however many bases are used.

| Step | Lean files |
| --- | --- |
| Binary vector matroid, cardinalities, simplicity and rank | [Basic](lean/N/Basic.lean) |
| Order, broken circuits, suffix spans and basis coordinates | [Order](lean/N/Order.lean) |
| Squarefree polynomial evaluations and triangular independence | [Poly](lean/N/Poly.lean), [Front](lean/N/Front.lean) |
| Cover size and binomial sum | [Bound](lean/N/Bound.lean), [Profile](lean/N/Profile.lean) |
| Binomial second moment and tail bound | [Moment](lean/N/Moment.lean) |
| Greedy independent sets and comparison with density | [Greedy](lean/N/Greedy.lean), [Upper](lean/N/Upper.lean) |
| Quantitative separation and rank-seven example | [Ratio](lean/N/Ratio.lean), [Small](lean/N/Small.lean) |
| Existence of covers in prescribed orders | [Exist](lean/N/Exist.lean) |
| Minima, conclusions and independently expanded statement | [BrokenCircuit](lean/BrokenCircuit.lean), [Fidelity](lean/Fidelity.lean) |

## Statement audit

The printed type of `Independent.broken_circuit` requires the ground set to consist of exactly the nonzero binary vectors and matroid independence to agree with linear independence on every set. Every pair of ground elements is independent, including a singleton when the elements coincide. The predicates for bases, circuits and ranks are Mathlib’s. All ranks are finite.

Every order of the finite ground set is represented by injective natural labels on that set. The label of zero has no effect. A single order is fixed for the entire family. The circuit condition excludes every circuit with its least element deleted. The bases may intersect. For the restricted minimum every element of the prescribed basis precedes every element of its complement in the ground set.

The minima use `sInf` on natural numbers. The proof constructs covers even with a prescribed basis first. The ordinary comparison uses independent sets, permitting empty sets. Bounding the density by an integer $p$ amounts to requiring $|S|\le 1+p(\operatorname{rk} S-1)$ for each subset of rank at least two. This implements the ceiling before maximization. The rank-seven conclusion includes both strict inequalities, and the general bound quantifies over every common order and every cover size.

## Verification

The proof uses Lean 4.35.0 with the pinned Mathlib revision. In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom report](lean/audit.txt) covers all 72 named results. Leanchecker [replayed all 14 project modules](lean/local-replay.txt). The [export with one root](lean/single.txt) contains all 72 results in the dependency closure of `Independent.broken_circuit`. Nanoda checked the [full export](lean/external.txt) and the [export from a fresh project build](lean/fresh.txt) with the same pinned dependencies. Both contain 10,409 theorems including dependencies and agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex to typeset the manuscript. This unsigned draft awaits human review.
