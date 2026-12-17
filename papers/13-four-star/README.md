# The exact growth constant for two-colorings without monochromatic four-edge stars

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Checks](verification.txt)

## The extremal question

Give each edge one of two labeled colors and require that no four edges at a vertex have the same color. [Colucci, Győri and Methuku, Theorems 5–6](https://arxiv.org/pdf/1903.04541) report the lower bound 3.61 from copies of $K_{5,5}$ and an upper bound $200^{5/18}$ on the growth constant. This draft proposes the exact value $384080^{1/10}=3.61778013\ldots$.

For every simple graph $G$ on $n$ vertices the proposed inequality is $N(G)^{10}\le384080^n$, where $N(G)$ counts valid colorings. Equality occurs precisely for disjoint unions of $K_{5,5}$. This determines the maximum at multiples of ten. It leaves the exact maxima in other residue classes open.

## How the proof works

When two copies disagree on an edge, switching them at one end changes the signs of certain Fourier terms. One coefficient at degree four has the wrong sign. Correcting that coefficient creates a new dependence, handled by correlating two three-valued random variables at each degree-four vertex. This still lets each variable enter at most five factors. The fifth moments give a strict bound at degrees below five. Equality in Hölder's inequality then forces the neighborhoods in each component to be those of a complete bipartite graph.

## Formal verification

**Theorem 1 is proved in full in Lean 4.19.0.** The [entry point](../../verified/Frontiers/Star.lean) is `Four.main`. Its only mathematical input is a finite simple graph. The [audit](../../verified/frontiers-audit.txt) prints the underlying definitions and the theorem with all its hypotheses. The same entry point proves the decimal enclosure $3.61778013 < 384080^{1/10} < 3.61778014$ as `Four.decimal`.

| Part of the proof | Lean implementation |
| --- | --- |
| What counts as a star | [Star](../../verified/Frontiers/Star.lean) proves `Palette.forbidden_iff`. A forbidden copy has a center and four distinct leaves. Edges among the leaves are unrestricted. [Extremum](../../verified/Frontiers/Extremum.lean) defines the count and proves that each maximum is attained. |
| Reduction and first expansion | [Lift](../../verified/Frontiers/Lift.lean) handles deletion at degree at least six and connects the actual coloring count to the corrected double cover. [Switch](../../verified/Frontiers/Switch.lean), [Incidence](../../verified/Frontiers/Incidence.lean) and [Radial](../../verified/Frontiers/Radial.lean) implement the conditioning and the sign comparison. |
| Second expansion | [Correction](../../verified/Frontiers/Correction.lean), [Major](../../verified/Frontiers/Major.lean) and [Transfer](../../verified/Frontiers/Transfer.lean) carry the degree-four correction through the paired expansion and the correlated spin average. The three spin probabilities are realized with ten equiprobable labels. |
| Upper bound | [Fifth](../../verified/Frontiers/Fifth.lean) proves the product inequality. [Moment](../../verified/Frontiers/Moment.lean) computes the fifth moments. [Upper](../../verified/Frontiers/Upper.lean) proves `Four.sharp_upper`. |
| Necessity of the equality condition | [Rigidity](../../verified/Frontiers/Rigidity.lean) proves strictness using a nonzero two-by-two minor. [Regular](../../verified/Frontiers/Regular.lean) recovers the two sides of each block. [Matrix](../../verified/Frontiers/Matrix.lean) constructs a coloring with opposite majorities at the endpoints of a deleted edge. [Equality](../../verified/Frontiers/Equality.lean) proves that such an edge makes the bound strict. |
| Sufficiency and limit | [Attain](../../verified/Frontiers/Attain.lean) and [Block](../../verified/Frontiers/Block.lean) prove the count 384,080 from the expansion. [Components](../../verified/Frontiers/Components.lean) removes one complete component at a time. `Four.equality` gives the equivalence, `Four.exact_multiple` the finite formula and `Four.growth` the limit. |

The equality predicate `Four.covered` asks that each vertex belong to a pair of disjoint five-element sides whose vertices have exactly the opposite side as their open neighborhood. This excludes any edge going outside a block. The empty graph satisfies the condition vacuously. The limit proof uses supermultiplicativity and the exact subsequence. The all-order lower bound from the paper is also proved as `Four.finite_lower`.

[check.py](check.py) independently transforms the truth tables, tests 321 conditional coefficients and 1,365 coefficients of the second expansion, and computes all moments as exact fractions. A separate dynamic program counts the $5\times5$ binary matrices with every row and column sum in $\{2,3\}$. It returns 384,080.

## Reproduction

From this paper's directory, run the following with assertions enabled. Use Python 3.10 or later and pdfLaTeX with the packages in [main.tex](main.tex).

```sh
python3 check.py > actual.txt && diff -u verification.txt actual.txt
for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error main.tex || exit 1; done
cd ../../verified
lake exe cache get
bash check-frontiers.sh
```

The [transcript](../../verified/frontiers-audit.txt) gives the actual hypotheses and axiom dependencies. The scripts in each paper are independent checks. This unsigned AI-generated research draft has had no independent human review. Historical priority is unconfirmed.
