# Edge colorings avoiding a monochromatic star in two asymptotic regimes

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Checks](verification.txt)

## What is determined

Let $B_{q,k}$ be the limiting maximum number of valid colorings per vertex, measured by taking the $n$th root of the maximum on $n$ vertices. A valid coloring uses $q$ labeled colors with at most $k$ edges of each color at each vertex. The graph order tends to infinity first. Theorems 7–10 of [Colucci, Győri and Methuku](https://arxiv.org/pdf/1903.04541) give bounds for two colors with large stars and for the three-edge star with many colors.

- For each fixed $q$ the draft gives a relative asymptotic formula as $k$ tends to infinity. In particular $B_{2,k}\sim 3\cdot 2^{k-1}/\sqrt{\pi k}$. The upper bound uses the signed integral estimate in [paper 12](../12-pauling/main.pdf), included in the archive.
- For each fixed $k$ the draft gives $\log B_{q,k}=\log((kq)!/((k!)^q q^{kq/2}))+\sqrt q+O_k(\log^2 q)$. This argument is independent of paper 12. It counts choices of a color using the [Alon–Friedland matching bound](https://arxiv.org/abs/0803.2578). Randomizing the order of the colors accounts for missing incidences at both ends of every edge.

Both lower bounds use the simple $d$-dimensional cube. Conditioning on the colors of one coordinate matching gives a sum of squares. Cauchy–Schwarz then reduces the dimension by one. Neither theorem gives an exact optimizer for every finite pair of parameters.

## Formal verification

**Theorem 1 is proved in Lean.** [FixedPalette](../../verified/Frontiers/FixedPalette.lean) proves `Palette.fixed_palette` for each fixed palette and `Palette.binary_palette` for two colors. For all sufficiently large $k$ the absolute relative error is at most $A_q(\log k)/k$. The leading factor is expanded by `Palette.scale_eq`.

| Step | Lean coverage |
| --- | --- |
| Definitions and graph-order limit | [Star](../../verified/Frontiers/Star.lean) identifies the cap with forbidden stars. [Extremum](../../verified/Frontiers/Extremum.lean) and [Growth](../../verified/Frontiers/Growth.lean) prove attainment, multiplicativity and the supremum formula. |
| Common lower bound | [Double](../../verified/Frontiers/Double.lean) constructs the graph, [Reflection](../../verified/Frontiers/Reflection.lean) proves the sum of squares, and [Hypercube](../../verified/Frontiers/Hypercube.lean) gives a finite witness with $2^d$ vertices and derives `Cube.common_lower` for every $d$. |
| Fixed-color lower estimate | [Words](../../verified/Frontiers/Words.lean) and [WordBound](../../verified/Frontiers/WordBound.lean) count words and disjoint deficit profiles. [Factorial](../../verified/Frontiers/Factorial.lean) derives explicit Stirling remainders. [FixedLower](../../verified/Frontiers/FixedLower.lean) gives relative loss at most $(q+2\lceil\sqrt q\rceil^2)/k$ for $k\ge2\lceil\sqrt q\rceil$. |
| Fixed-color upper estimate | [Colored](../../verified/Frontiers/Colored.lean) applies the integral theorem of paper 12 to actual colorings. [Trim](../../verified/Frontiers/Trim.lean) handles isolates and takes the supremum. [Tail](../../verified/Frontiers/Tail.lean) bounds large deficits, [Near](../../verified/Frontiers/Near.lean) handles bounded deficits, and [Fixed](../../verified/Frontiers/Fixed.lean) proves `Palette.fixed_upper`. [Optimizer](../../verified/Frontiers/Optimizer.lean) proves the exact maximum and tie criterion. |
| Growing-color lower estimate | [Distinct](../../verified/Frontiers/Distinct.lean) restricts the missing colors to distinct ones. [ManyLower](../../verified/Frontiers/ManyLower.lean) proves `Cube.many_lower` for every $q\ge4$ and $k\ge1$. The loss below the stated main terms is at most $4+\log\sqrt\pi+\tfrac12\log(2q)$. |

**Remaining work on Theorem 2.** [Palette](../../verified/Frontiers/Palette.lean) proves scalar rank and penalty estimates. [Deficits](../../verified/Frontiers/Deficits.lean) verifies the incidence identity. A complete growing-color upper bound still requires the matching and entropy bounds, control of the random-order expectations and the exponential-moment estimates for summing profiles.

[check.py](check.py) verifies the rank formula by enumerating all permutations for $2\le q\le8$. It checks the directed penalty on 692 incidence cases using rational arithmetic and runs 64 tests of the incidence counts and deficit calculation. Direct enumeration by bit flips tests the cube inequality for 14 parameter choices through dimension three.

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
