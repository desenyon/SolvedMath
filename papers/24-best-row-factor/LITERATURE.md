# Literature and scope

Checked on 26 December 2026.

## Question and quantifiers

[The Nguyen, Random-order entropy bounds for permanents and two conjectures of Gurvits and Samorodnitsky](https://arxiv.org/abs/2612.40351v1), §11, Question 5, p. 19, asks where the random-order factor is minimal among symmetric functions invariant under adding zeros that bound every nonnegative permanent by a product over rows. See (1.3)–(1.4) for the definition and Proposition 1.1 for validity. The unversioned PDF still gave v1 dated 24 December when rechecked. Its SHA-256 was `85ae7644aa5fe57e899750de3f49336f7208d0df8479c70fb6ae08866e280bc8`.

The quantifier here is pointwise. Fix a row b first. Must every such N have N(b) ≥ R(b)? The answer is yes precisely for rows with at most two positive entries or equal positive entries. The zero row has the natural value zero. The proof handles real-valued competitors and derives their nonnegativity. A strictly better competitor at the chosen row can be taken homogeneous. It can exceed R elsewhere. Whether one can decrease R while staying below it everywhere is a different question. We do not compute the infimum where strict improvement is possible.

## Comparison with earlier work

* [Anari and Rezaei](https://arxiv.org/abs/1811.02933v2), §4, compare the matching law with a sequential law in a random order. Nguyen identifies the resulting row functional explicitly in Proposition 2.1 and proves strict concavity in §2. We use a balancing equation, also valid for a reference distribution different from the actual row marginal. The ordinary product inequality is included in the formalization as prior work.
* [Sra](https://hexagonmath.org/pdf/2610.00731v1), Theorem 1.1 and the Orlicz formulation following it, gives a sharp norm bound with equality on constant blocks. Nguyen's Theorems 1.2 and 1.4 place R below the two particular bounds studied there. These comparisons leave open what happens when the class of competitors includes every symmetric padding-invariant factor.
* [Anari](https://arxiv.org/abs/2608.28031v2), Lemma 9 and §6.2, gives a stability estimate relative to balanced two-point laws and encodes matching configurations. Nguyen's Theorem 1.6 concerns near-equality relative to the complementary entropy bound. Here even a fixed row with three very unequal positive entries has to incur a uniform loss relative to R when all remaining profiles are charged their row sums. The size of the loss may depend on the entire fixed profile.
* [Du and Xue](https://arxiv.org/abs/2607.15549v1), Theorems 1.2–1.3, reserve a set of vertices to be revealed last for unweighted bipartite graphs. The proof here also delays selected rows. It retains the unrestricted random order for the reference probabilities and compares two possible final orders of a pair inside a bounded set of rows. The weighted two-row odds exclude equality in both orders.
* [Dong and Jain](https://arxiv.org/abs/2609.02017v1), Theorem 1.3, bound the ratio to the Bethe permanent in terms of girth. That hypothesis concerns the support graph. This question allows arbitrary supports, including four-cycles.
* A [recent conditional study](https://www.transoperability.com/research/1314/) of Nguyen's §11 addresses question 1 about extending the scalar formula under an entry cap. Question 5 imposes no cap and varies the row function itself.

## Priority check

Searches included the title, arXiv number, “best row factor”, “random-order entropy”, pointwise optimality, weighted Brégman bounds, stability, Gurvits and Samorodnitsky. I checked web and alphaXiv results and screened aiXiv and Palomar records. The [record list](citation-screen.tsv) preserves 256 distinct result URLs from the latter two searches, with the queries and titles. These are search hits, including false positives and truncated result sets. They do not constitute a citation graph. The aiXiv record 2612.10270 links to the same Nguyen manuscript.

I found no earlier answer to the pointwise question in these sources. The source question is very recent. Indexing delays and concurrent work make priority particularly uncertain. Independent review of priority, the statement and the proof remains pending.
