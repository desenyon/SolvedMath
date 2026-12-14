# The exact growth constant for two-colorings without monochromatic four-edge stars

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Checks](verification.txt)

## The extremal question

Give each edge one of two labeled colors and require that no four edges at a vertex have the same color. [Colucci, Győri and Methuku, Theorems 5–6](https://arxiv.org/pdf/1903.04541) report the lower bound 3.61 from copies of $K_{5,5}$ and an upper bound $200^{5/18}$ on the growth constant. This draft proposes the exact value $384080^{1/10}=3.61778013\ldots$.

For every simple graph $G$ on $n$ vertices the proposed inequality is $N(G)^{10}\le384080^n$, where $N(G)$ counts valid colorings. Equality occurs precisely for disjoint unions of $K_{5,5}$. This determines the maximum at multiples of ten. It leaves the exact maxima in other residue classes open.

## How the proof works

When two copies disagree on an edge, switching them at one end changes the signs of certain Fourier terms. One coefficient at degree four has the wrong sign. Correcting that coefficient creates a new dependence, handled by correlating two three-valued random variables at each degree-four vertex. This still lets each variable enter at most five factors. The fifth moments give a strict bound at degrees below five. Equality in Hölder's inequality then forces the neighborhoods in each component to be those of a complete bipartite graph.

## Formal verification

- [Four](../../verified/Frontiers/Four.lean) uses kernel reduction on integer numerators for the two local comparisons, divisibility and the fifth moments. The comparison for the first expansion checks the inequality sufficient for the proof. The paper also proves equality of the magnitudes.
- [Network](../../verified/Frontiers/Network.lean) proves Fourier inversion and comparison of averaged products. `Four.switched` takes sign compatibility of the surviving terms as a hypothesis.
- [Fifth](../../verified/Frontiers/Fifth.lean) proves the product inequality for independent uniform finite variables, each read by at most five positive functions. The marginal with probabilities $1/10,8/10,1/10$ is obtained by grouping ten equiprobable labels.

The proof in the paper supplies the incidence interpretation of the finite sums, sign cancellation, the graph reductions, the equality argument and the limit. The Lean files do not yet assemble these statements into a graph theorem.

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

The [transcript](../../verified/frontiers-audit.txt) gives the actual hypotheses and axiom dependencies. The scripts in each paper are independent checks. The arguments for arbitrary graphs are in the paper. This unsigned AI-generated research draft has had no independent human review. Historical priority is unconfirmed.
