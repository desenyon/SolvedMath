# Literature and priority check

Reviewed 25 December 2026. The problem is the last paragraph of Section 4, page 1057 of [Babai, Hansen, Podolskii and Sun, Weights of exact threshold functions](https://doi.org/10.1070/IM9113). A [full earlier version](https://people.cs.uchicago.edu/~laci/papers/threshold.pdf) asks it at the end of page 11. I checked both versions. The journal version retains the question. The authors ask for analogues of two sign-representation results when one prescribes the zero set. They do not ask for optimal constants.

## Comparison with the source problems

| Source | What it establishes and what this draft addresses |
| --- | --- |
| [Beigel, Perceptrons, PP, and the polynomial hierarchy](https://doi.org/10.1007/BF01263422), 1994, [author page](https://cis.temple.edu/~beigel/papers/delta2p-cc.html) | A low-degree sign representation can require large weights even when given extra degree. [Podolskii and Proskurin](https://arxiv.org/abs/2207.09371), Section 3, Theorem 6, recall the bound for ODD-MAX-BIT. The exact analogue in the question asks for a simple linear equation whose Boolean zero set requires exponential weights even at degree n raised to 1/2 minus epsilon. The draft supplies a single family indexed by n for all positive epsilon. |
| [Podolskii, A uniform lower bound on weights of perceptrons](https://doi.org/10.1007/978-3-540-79709-8_27), 2008, and [Degree-uniform lower bound on the weights of polynomials with given sign function](https://www.mathnet.ru/php/archive.phtml?jrnid=tm&option_lang=eng&paperid=3327&wshow=paper), 2011 | The latter gives a sign bound with exponent $(\delta n/D^4)^d$ in the range $d\le D\le\varepsilon n^{1/5}/\log n$. In the exact model the proof here gives exponent $\lfloor n/(12D^2)\rfloor^d$ for $1\le d\le D$ and $36D^3\le n$, with a stronger version retaining d in the denominator. The input function may depend on the allowed degree D in this tradeoff, as in the source. |
| [Babai et al.](https://doi.org/10.1070/IM9113), Theorems 5, 11 and 12, and [SolvedMath paper 15](../15-threshold-weights/) | Fix the representing degree at the source degree. Those bounds do not address arbitrary new monomials of higher degree. The current proof uses a different mechanism and imports no result from paper 15. |
| [Rajagopalan and Saurabh](https://arxiv.org/abs/2611.11966), [approximate nondeterministic degree](https://arxiv.org/abs/2605.23336) | Nondeterministic polynomials prescribe the nonzero set. Complementing the function gives the same exact representation question. The cited work concerns degrees and their approximate variants. I found no corresponding lower bound for integer coefficient magnitude at higher allowed degree. |

## Search and exclusions

I checked English and Russian results for exact threshold weights, degree-uniform lower bounds, perceptrons, higher-degree representation, exact-zero and nondeterministic polynomials, ODD-MAX-BIT and weight-degree tradeoffs. Sources included Math-Net, arXiv, alphaXiv, DataCite and author copies. The [citation screen](citation-screen.tsv) gives the 167 distinct OpenAlex records returned for citing works of W1569748117, W2010761108, W2102956735, W2128524323, W2150157290, W3178609429, W4255981805 and W1523834128. I supplemented six empty titles from the publisher. The list is a title screen. I followed up on relevant matches.

- The 2026 papers on [central threshold degree](https://arxiv.org/abs/2610.15057) and [logarithmic asymptotics](https://arxiv.org/abs/2610.34378) concern degree and counting for signs.
- [Integer threshold weight amplification](https://doi.org/10.5281/zenodo.24992538) concerns linear sign gates. [Exact threshold decision lists](https://doi.org/10.5281/zenodo.25473979) and [signs of sums of exact threshold gates](https://doi.org/10.5281/zenodo.24423445) count gates or list entries.
- The new argument uses permutations of slots, finite differences and divisibility by a power of two. It forces one common nonconstant coefficient for every exact integer representation up to the allowed degree. It makes no claim for the corresponding sign problem or for a sharp upper bound.

I found no prior resolution in the sources checked. Incomplete indexing and unpublished work remain possible. Priority and the correspondence between the formal result and the question await independent human review.
