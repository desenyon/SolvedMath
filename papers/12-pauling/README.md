# Pauling's estimate at growing harmonic mean degree

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Diagnostics](verification.txt)

## Question and proposed solution

In an Eulerian orientation of a graph, every vertex has as many incoming as outgoing edges. Pauling's estimate treats the balance events at different vertices as independent. How far can the resulting estimate for the logarithm of the count per vertex be from the truth?

[Isaev, McKay and Zhang, Conjecture 2.2](https://arxiv.org/pdf/2409.04989) predict a vanishing error as the harmonic mean degree $h$ tends to infinity. [Hasheminezhad, Isaev, McKay and Zhang, Theorem 2.1](https://arxiv.org/pdf/2509.20671) treat regular graphs under a condition on short closed trails. Theorem 1 here proposes a quantitative solution for all simple graphs with positive even degrees, including disconnected graphs.

$$
0\le \rho(G)-\widehat\rho(G)
\le \frac1n\sum_i\frac{\log d_i+C}{d_i}
\le \frac{\log h+C}{h}.
$$

Complete graphs of odd order show that the coefficient 1 on the logarithm is necessary. Section 7 compares the count to Schrijver's conjectured upper bound. It leaves a factor $\exp(C'\sum_i1/d_i)$, so the exact finite conjecture is still separate.

## Proof and verification

The Fourier integral is estimated one vertex at a time after adding a diagonal term $1/d_i$. Even when the center of the resulting Gaussian moves off the embedded torus, Lemma 3 controls its mass. Eliminating vertices in increasing degree order lets us use the determinant bound on each initial principal submatrix. Summing these bounds with decreasing weights keeps the accumulated error from changing the leading coefficient.

| Step | What Lean checks |
| --- | --- |
| Lemma 4 | [Entropy](../../verified/Frontiers/Entropy.lean), [Pin](../../verified/Frontiers/Pin.lean) and [Signed](../../verified/Frontiers/Signed.lean) prove determinant positivity and the logarithmic bound with factor 2. Row sums of the unsigned support may be strictly less than the supplied degrees, as needed for principal submatrices. |
| Section 5 | `Ice.schur` checks the simultaneous scalar updates. [Pivots](../../verified/Frontiers/Pivots.lean) proves `Ice.remainders` and `Ice.sharpLoss` from ordered degrees, positive bounded pivots and the prefix estimates. |
| Theorem 1 | `Ice.harmonic` treats the weight $1+\log d$. Changing its constant adds the same multiple of $\sum_i1/d_i=n/h$ on both sides. `Ice.convergence` gives the limit from an error bound. |

The Fourier and pairing identities, the uniform integral estimate, construction of the pivots and their principal determinant products, Stirling estimates and tournament comparison are written arguments. The formalization is partial.

[check.py](check.py) requires NumPy. It tests 56,306 signed adjacency matrices without isolated vertices through order five, including every sorted prefix and comparison with the unsigned pivots. These are floating-point checks. An exact dynamic program separately checks the lower bound on the 772 labeled simple positive even-degree graphs through order six.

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
