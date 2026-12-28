# The general-distribution question

[Hunter, Kwan and Sauermann, Theorem 1.4 and the remark on page 3](https://arxiv.org/pdf/2603.15856v1#page=3) study nonconstant iid entries. Over an odd prime field they bound the limiting lower and upper probabilities of each value to within $O(p^{-3})$ of $1/p$. Their general-field remark asks whether the upper limit is at most the determinant benchmark $\alpha_q$ under a subfield hypothesis. The present result gives the limit $1/q$ and verifies $1/q<\alpha_q$.

Here an affine copy of a proper subfield means $u+bK$ with $b\ne 0$ and $K$ a proper subfield. Both translation and scaling matter. The exact condition is explicit in [the formal statement](lean/Fidelity.lean). The paper gives a sufficient condition and leaves the classification of laws supported in such a copy open.

## How this fits the literature

* [Kopparty, Problem 9, Oberwolfach 2017, p. 76](https://publications.mfo.de/bitstream/handle/mfo/3565/OWR_2017_01.pdf?isAllowed=y&sequence=1#page=72) and [Scheinerman, Conjecture 4.1](https://arxiv.org/pdf/2407.20205v2) treat the uniform three-element case. [Ghasemi, Gross and Kopparty](https://arxiv.org/pdf/2512.03221v1) study full permanental rank and pose the zero-mass limit for fixed odd fields. These precedents explain why simultaneous vanishing of all maximal permanental minors is central.
* [Hunter, Kwan and Sauermann, Sections 2 and 3](https://arxiv.org/pdf/2603.15856v1) develop sequential exposure and mixing for prime-field inputs. We need an estimate that allows the number of output coordinates to grow with the matrix. Orthogonality bounds the number of exceptional input coordinates uniformly over all output dimensions.
* [Sun, Yang and Zeng, Section 3](https://arxiv.org/pdf/2608.06391v2) use collisions of coordinate classes and a quotient identifying two variables up to sign. Their inputs are uniform. We use the corresponding difference of two rows. After this operation a nonuniform entry law generally changes. The overlap assumption persists, and the proof also uses collisions modulo proper additive subgroups.
* [Khodabandeh and Shinkar](https://arxiv.org/pdf/2612.20484v1) establish exponential convergence for uniform inputs. [Manuscript 45](../45-sharp-exponent/) treats the sharp exponent in that model. The new paper makes no rate assertion for general entry laws.
* [Kahn and Komlós](https://doi.org/10.1017/S096354830100462X) study the determinant. We consulted the journal abstract and the discussion in the Hunter–Kwan–Sauermann remark. The full journal text was unavailable. The only comparison proved here uses the explicit product in Fact 1.1 of Hunter–Kwan–Sauermann. The permanent argument is independent of the determinant universality theorem.

## Novelty search

Checked 28 December 2026. We checked the arXiv version records of the four recent finite-field papers and searched web, arXiv full text and alphaXiv for nonuniform and Bernoulli entries, random signs modulo primes, finite-field universality, and references to the recent results. Further screening covered 132 distinct URLs across aiXiv, Palomar and AIRR and 411 DataCite records, including unrelated matches. The Semantic Scholar citation data were incomplete, OpenAlex rate-limited some requests, and the Hexagon search yielded no usable titles.

No earlier proof of the general-distribution limit was located. Independent assessment of priority remains open.
