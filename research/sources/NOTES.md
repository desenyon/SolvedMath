# Source check of 19 December 2026

These searches identify leads. A repository title or abstract alone cannot certify a proof, and index coverage is incomplete.

## OpenAI mathematics archive

The [main branch](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676) still pointed at `d8a83e95f2784780115951f4e26343f0de305676`, unchanged from the 17 December snapshot. Two scope distinctions matter here.

* [Result 173](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md) counts distinct vertices at directed distance exactly two in a finite nonempty oriented graph. Sinks are allowed. This applies after each deletion in the [Bermond–Thomassen note](../bermond-thomassen/README.md).
* [Result 175](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/175.md) compares integral and fractional **expectation thresholds** of increasing families with a multiplicative factor of 25 × 512⁴. Its other statement concerns unions of 2⁷⁵ members. Neither is a general lossless rounding theorem for disjoint cycles.

## Frankl’s union-closed sets conjecture

The target allows the empty set, requires some nonempty member and asks whether an element occurs in at least half the sets. [Costa and Sadhu, arXiv:2610.02295v1](https://arxiv.org/pdf/2610.02295v1#page=1) report a universal lower bound of 0.3828852549667978. [Jahangiri, arXiv:2612.17059v1](https://arxiv.org/abs/2612.17059v1) reports a finite-size correction of 0.07 divided by the natural logarithm of the family size, added to (3 − √5)/2. The correction tends to zero. The [claim above 2/5](https://doi.org/10.5281/zenodo.25186499) and the [equivalence to Sawin’s question](https://doi.org/10.5281/zenodo.25307943) were seen in metadata. The associated proof files have not been audited here.

### A checkable obstruction to one proposed proof

[T. Agama, arXiv:1711.02665v6](https://arxiv.org/pdf/1711.02665v6#page=5), Definition 2.1 and Lemma 4.1, uses a union-closed family of subsets of a finite universe. The covering lemma requires an integer ℓ and an element occurring in at least $2^{\ell-1}$ sets, subject to the family having at most $2^\ell-1$ sets. Theorem 5.1 invokes this step.

On {0,1,2,3}, take all four triples, the whole set and the three pairs containing 0. This family has eight members. Unions of distinct pairs have size three and any union involving a larger member has size at least three. The frequencies are 7,5,5,5. The size bound forces ℓ ≥ 4, requiring frequency at least eight. Thus the covering lemma fails, while Frankl’s conclusion holds. This diagnoses one route to the conjecture and leaves the full question open in this investigation.

[Frankl.CoveringCheck.check](../frankl/CoveringCheck.lean) verifies closure, activity, abundance and the absence of any permitted ℓ. It imports only `Frankl.Base` and was checked using Lean 4.34.1 with automatic implicit parameters disabled. Its reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction and related checks

Run `python3 refresh.py` then `python3 additional.py` in a writable scratch directory containing both scripts. They use curl and Python’s standard library and print exact URLs and returned identifiers. The arXiv queries inspect up to 25 records sorted by update time. DataCite queries inspect up to 40 records sorted by creation time. The arXiv phrases include “union-closed”, “induced communities”, “Frankl conjecture”, “Bermond-Thomassen” and “Bermond and Thomassen”. The scripts also include a secondary search on metric lines. For the [directed triangle check](triangle/NOTES.md), the queries and caveats are recorded separately.
