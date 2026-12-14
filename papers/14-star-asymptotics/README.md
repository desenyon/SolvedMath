# Edge colorings avoiding a monochromatic star in two asymptotic regimes

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Checks](verification.txt)

## What is determined

Let $B_{q,k}$ be the limiting maximum number of valid colorings per vertex, measured by taking the $n$th root of the maximum on $n$ vertices. A valid coloring uses $q$ labeled colors with at most $k$ edges of each color at each vertex. The graph order tends to infinity first. Theorems 7–10 of [Colucci, Győri and Methuku](https://arxiv.org/pdf/1903.04541) give bounds for two colors with large stars and for the three-edge star with many colors.

- For each fixed $q$ the draft gives a relative asymptotic formula as $k$ tends to infinity. In particular $B_{2,k}\sim 3\cdot 2^{k-1}/\sqrt{\pi k}$. The upper bound uses the signed integral estimate in [paper 12](../12-pauling/main.pdf), included in the archive.
- For each fixed $k$ the draft gives $\log B_{q,k}=\log((kq)!/((k!)^q q^{kq/2}))+\sqrt q+O_k(\log^2 q)$. This argument is independent of paper 12. It counts choices of a color using the [Alon–Friedland matching bound](https://arxiv.org/abs/0803.2578). Randomizing the order of the colors accounts for missing incidences at both ends of every edge.

The lower bound in both regimes uses a random bijection of colored half-edges followed by deletion of parallel edges. Neither theorem gives an exact optimizer for every finite pair of parameters.

## Formal verification

[Palette](../../verified/Frontiers/Palette.lean) proves the ratio criterion for the maximizing deficit, its binary specialization, a tangent bound given two inequalities for the log factorial, the numerical rank average, the incidence identity and the algebraic cancellation of the linear loss. The expectation over random permutations, the entropy and matching bounds, control of the exponential moments, the lower construction and the limiting estimates are written proofs. The first theorem also depends on the analytic argument in the companion paper.

[check.py](check.py) verifies the rank formula by enumerating all permutations for $2\le q\le8$. It checks the directed penalty on 692 incidence cases using rational arithmetic and runs 64 tests of the incidence counts and deficit calculation.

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
