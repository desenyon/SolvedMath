# How often does permanental rank fall short?

## Scope

Checked on 28 December 2026. For an $n$ by $m$ matrix of independent uniform entries over a fixed finite field of odd order $q$, a given column vanishes with probability $q^{-n}$. One zero column suffices to kill all maximal permanents. How close does that elementary obstruction come to predicting the probability of failure when the width approaches the height?

The theorem gives a two-sided estimate within fixed factors over the full range $1\le m<n$. At $m=n-1$ it determines the order of the error in each point probability of the square permanent. It gives neither a leading constant nor an estimate uniform in the field. This precise order question is a refinement of the published distribution problems below. We found no source stating it as a separate numbered conjecture.

## Primary comparisons

* [Kopparty, Problem 9, Oberwolfach Report 1/2017, p. 76](https://publications.mfo.de/bitstream/handle/mfo/3565/OWR_2017_01.pdf?isAllowed=y&sequence=1#page=72) asked for the probability of zero over the field of order three. [Scheinerman, Conjecture 4.1](https://arxiv.org/pdf/2407.20205v2) proposed the uniform limit there.
* [Ghasemi, Gross and Kopparty, §§1–2, 5](https://arxiv.org/pdf/2512.03221v1) made the reduction to an $n$ by $n-1$ matrix explicit. Theorem 2.1 gives $m q^{-n}+O(q^{-1.1n})$ when $m\le 0.1\sqrt n$. Their estimate is more precise in that range. They identify extending the range of widths as a motivation for studying jointly permanull subspaces.
* [Hunter, Kwan and Sauermann, Conjecture 1.2 and Theorem 1.3](https://arxiv.org/pdf/2603.15856v1) formulate the full distribution conjecture and separate the zero probability from that of the determinant. Their study of more general entry laws concerns a different set of hypotheses.
* [Sun, Yang and Zeng, Corollary 1.3 and §3](https://arxiv.org/pdf/2608.06391v2) prove the qualitative conjecture, with a total variation bound of order $(\log n)/n$ uniform in odd $q$. They use collisions in a quotient algebra.
* [Khodabandeh and Shinkar, pp. 1–2 and Lemma 3.2](https://arxiv.org/pdf/2612.20484v1) prove exponential decay with base $q^{-1/2}+(2q)^{-1}$ and ask about the constant in the exponent. Their reduction to three surviving coordinates is essential here. We quantify a further saving in that reduction and bound the exceptional configurations using a symmetric trilinear form.

## Relation to the collection

[Manuscript 45](../45-sharp-exponent/) determines the exponential base $1/q$. Its estimate allows any strictly larger base and does not bound the subexponential factor by a polynomial. We reuse the proof of its upper bound, including its Lean development of finite averages, column deletion, repeated columns, collisions and the preliminary induction. This supplies the decay needed to control sparse linear relations. The new estimates concern the shape of the bilinear forms in the three-coordinate argument, concentration on sparse relations, extension by two rows, and a single induction over all widths at the exact scale. The [proof map](proof-map.tsv) and [guide](README.md#proof-guide) identify the corresponding files.

[Manuscript 46](../46-permanent-universality/) allows different entry distributions and establishes convergence under a common overlap bound on differences that generate the field after scaling. That conclusion does not supply a sharp rate for uniform inputs.

## Search coverage

Searches combined the four arXiv identifiers, author names, permanental rank and minors, rectangular matrices, finite fields, zero columns, odd characteristic, bias, equidistribution, and sharp rates. We checked the arXiv version records, searched the web and full-text literature index, and used alphaXiv. The eight DataCite queries returned 214 distinct identifiers. A title screen covered 158 distinct URLs from aiXiv, Palomar, AIRR and Hexagon, including many unrelated matches. The aiXiv entry with the Khodabandeh–Shinkar title links to the same arXiv paper. An AIRR result on permanent rank in the plane concerns repeated rows and additive bases. Neither supplies a different estimate for this random matrix model.

OpenAlex rate-limited citation lookups and Semantic Scholar coverage was incomplete. No earlier proof of this full-range order estimate surfaced. Indexing delays and gaps in coverage leave priority open to independent review.
