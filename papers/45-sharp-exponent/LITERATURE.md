# The exponent in finite-field permanent equidistribution

## Question answered

[Khodabandeh and Shinkar, page 2](https://arxiv.org/pdf/2612.20484v1#page=2) ask for the correct constant in the exponential decay of the distance between the zero probability and $1/q$. For each fixed odd prime power $q$ we obtain the exact exponential base $1/q$, or exponent $1$ in base $q$. The result holds for every sequence of target values. It leaves the subexponential factor undetermined.

## Primary sources

* [Kopparty, Problem 9, Oberwolfach Report 1/2017, p. 76](https://publications.mfo.de/bitstream/handle/mfo/3565/OWR_2017_01.pdf?isAllowed=y&sequence=1#page=72) asked for the zero probability over the field with three elements. [Scheinerman, Conjecture 4.1](https://arxiv.org/pdf/2407.20205v2) proposed asymptotic uniformity in that case.
* [Ghasemi, Gross and Kopparty](https://arxiv.org/pdf/2512.03221v1) conjectured the zero-mass limit for every fixed odd field. Their Theorem 2.1 estimates the failure probability for an $n$ by $m$ matrix with $m\le 0.1\sqrt n$. The case needed for the square distribution has $m=n-1$. The reduction to maximal permanental minors comes from this line of work.
* [Hunter, Kwan and Sauermann, Conjecture 1.2 and Theorems 1.3–1.4](https://arxiv.org/pdf/2603.15856v1) give the full-distribution formulation and separate the permanent and determinant distributions. Their study of nonconstant entry laws over prime fields also addresses a different input model. Our theorem assumes uniform entries.
* [Sun, Yang and Zeng, Corollary 1.3 and §3](https://arxiv.org/pdf/2608.06391v2) establish the qualitative conjecture with a field-uniform error of order $(\log n)/n$. They compare collisions of coordinate classes in a quotient of a square-zero algebra. We use collisions among vectors of minors after deleting a column of a matrix that already has vanishing maximal minors. This extra condition imposes a repeated-column equation. Separating collisions at nonzero vectors lets us bound the last term of a finite system of recurrences.
* [Khodabandeh and Shinkar, Main Theorem and Lemma 3.2](https://arxiv.org/pdf/2612.20484v1) establish an exponential bound with base $q^{-1/2}+(2q)^{-1}$. We use their reduction to three nonzero entries and prove the needed form of their first recurrence with a centered indicator. The new rectangular estimates replace their step relating the case of two excess rows to the case of one.

## Search coverage

Checked through 28 December 2026. Searches covered the original questions, the four recent finite-field papers, the exponent, failure of full permanental rank, nonzero cofactors, zero columns and follow-up work. Sources included web and alphaXiv searches, arXiv version records, Palomar, aiXiv, AIRR and DataCite. The catalog screen returned 134 distinct URLs and the DataCite screen returned 213 records, including versions and unrelated matches. OpenAlex rate-limited the citation checks and Semantic Scholar coverage was incomplete. A Hexagon search returned no usable titles. No prior proof of this exponent was located. Priority remains subject to independent review.
