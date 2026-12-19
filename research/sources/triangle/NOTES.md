# Directed triangles • 19 December 2026, 08:00 UTC

No new or revised record dated 17 December or later appeared in the seven searches below. None of the sources reviewed establishes the unrestricted threshold here. Database coverage, indexing delays and unverified proof claims limit this finding.

## Scope of the question

[Grzesik, Jaworska and Kuc, Conjecture 1.1](https://arxiv.org/pdf/2611.22909v1#page=1) asks for a directed cycle of length at most ℓ. For ℓ = 3 a nonempty finite orientation with minimum outdegree at least n/3 must then contain a directed triangle. A loop and a pair of opposite arcs are already ruled out. This matches `Triangle.TriangleCase` in the 17 December checkpoint. The paper’s result for sufficiently large lengths does not cover this case.

The [17 December checkpoint](../../directed-triangles/README.md) proves that a weighted obstruction of minimum order and then maximum arc count with a vertex having a single successor has at least 14 vertices. Its all-obstructions bound is through order 10. The [order-11 calculation](../../order-eleven/README.md) concerns positive integer weights and at least two successors and two predecessors per vertex. Counting vertices there differs from counting all vertices of an unweighted graph.

## Sources and limits

* [arXiv:2612.20914v1, §6, Proposition 5 and Theorem 4](https://arxiv.org/pdf/2612.20914v1#page=19) states the indegree form, which agrees after arc reversal. Proposition 5 reformulates the conjecture via the ABC game on digraphs of girth greater than γ. Theorem 4 gives an indegree below 3n/(2g) for finite girth g. At g = 4 that is 3n/8, still above n/3.
* The following checks used DataCite metadata only. Ma reports [a result under exclusion of a transitive tournament on 11 vertices](https://doi.org/10.5281/zenodo.25224633) and [bounds under related restrictions](https://doi.org/10.5281/zenodo.25243786). Replacing weighted vertices by large graphs with internal arcs can create transitive tournaments within one part. This would break the exclusion.
* [Uyar](https://doi.org/10.5281/zenodo.24765051) reports a Lean proof with threshold 1453/4292. This is strictly larger than 1/3 since 3 × 1453 − 4292 = 67. I did not audit the Lean files. [Wang](https://doi.org/10.5281/zenodo.24275079) claims a general proof in the title. No abstract appeared in the DOI response, and the Zenodo API returned HTTP 403. I could not verify that claim.

## A conditional test for future work

Assume the reported 1453/4292 threshold. For positive integer weights of total W on a triangle-free orientation, write s = minᵢ (3w(Oᵢ) + wᵢ − W). Then 4292s ≤ 67W.

To see this, let q = 4292. Replace vertex i by 3qwᵢ cyclically ordered vertices with arcs forward by 1 through qwᵢ − 1 positions. Use all arcs between parts prescribed by the original orientation. A triangle within one part cannot go all the way around the cycle in three steps. A triangle using exactly two parts would require opposite directions between them, and one meeting three parts would project to a triangle. The new minimum outdegree is q(W + s) − 1 on 3qW vertices. If qs > 67W, integrality gives minimum outdegree at least (q + 67)W = 1453 × 3W, a contradiction.

This gives W ≥ 65 for a strict obstruction, conditional on the stated threshold. It bounds total weight only, so the 11-vertex case remains. No Lean verification or novelty claim is attached to this observation.

## Reproduction

Run `python3 refresh.py` in a scratch directory containing the scripts, then `python3 compare.py`. The scripts use Python's standard library and curl. Saved snapshots are local. Optional comparisons read the previous snapshots from `../../../twentieth` and hash the two PDFs under `../../../sources`.

* DataCite DOI title phrase searches for Caccetta, Haggkvist, directed triangle and Häggkvist returned 47, 24, 6 and 25 records respectively, with overlap. The newest update was 15 December. All title matches fit in one page per query.
* arXiv API queries `all:"Caccetta"`, `all:"directed triangle"` and `all:"Haggkvist" AND all:"outdegree"` inspected the most recent 18, 18 and 2 metadata hits by update date. The newest update was 13 December.
* The ID and update-time pairs were identical to the earlier snapshot for both of the first two DataCite searches and the first arXiv search.
