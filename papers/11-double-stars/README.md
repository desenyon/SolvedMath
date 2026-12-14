# Color-avoiding Ramsey numbers of double stars

[Paper](main.pdf) · [LaTeX](main.tex) · [Lean sources](../../verified/Ramsey/) · [Proof audit](../../verified/ramsey-audit.txt) · [SAT transcript](verification.txt) · [Certificate hashes](checks/certificates.tsv)

A double star has two adjacent centers and disjoint sets of leaves. In a coloring from a palette of t colors the goal is a copy missing at least one color. For three colors, R(a) denotes the first order forcing such a copy with a leaves per center. The questions are [Problems 9.1 and 9.2 of Khamseh and Safareh](https://arxiv.org/pdf/2612.18292v1#page=7).

## Results and proof review

| Question | Result | Verification |
| --- | --- | --- |
| When does R(a) first exceed 2a + 2? | Exactly at a = 6. The strict inequality persists at every larger a. | Theorem 2 uses [the 13-label construction](../../verified/Ramsey/Threshold.lean) and [the obstruction test](../../verified/Ramsey/Spanning.lean) in Lean. The a = 1 case is cited. For a = 2 through 5 the proof uses external SAT certificates and the paper's reduction. |
| Can R(a) beat 2a by a linear amount? Does the ratio converge? | The limit exists, equals the supremum in Theorem 1 and lies between 16/7 and 3. Its exact value remains open. | [Criterion](../../verified/Ramsey/Criterion.lean), [large colors](../../verified/Ramsey/Scarcity.lean), [scaling](../../verified/Ramsey/Scaling.lean), [sixteen labels](../../verified/Ramsey/Clebsch.lean), [limit and gap](../../verified/Ramsey/Limit.lean). |
| Does the proposed formula fail for each t ≥ 4? | Yes, for infinitely many balanced pairs for each t. | [Two reserved slopes](../../verified/Ramsey/Affine.lean) and [the star comparison](../../verified/Ramsey/Stars.lean). |
| Can the formula fail for three colors when the star threshold is larger than the order of the double star? | Yes, for (14r − 1, 28r + 2) for every positive integer r. | [The star comparison and joint witness](../../verified/Ramsey/Stars.lean). |

### Checking the formal statements

See the [reproduction instructions](../../verified/). The [base definitions](../../verified/Ramsey/Base.lean) require distinct centers, disjoint sets of leaves of the indicated sizes, and the same missing color on every required edge. The symmetric table has a diagonal for convenience. A diagonal entry is never an edge of a copy. The property `Bad t a b n` exhibits a bad coloring on n vertices. It is the witness formulation of a strict lower bound. The balanced three-color threshold is defined explicitly in [Limit](../../verified/Ramsey/Limit.lean), with the equivalence proved in `ramsey`.

- The leaf criterion counts the centers in each other's available neighborhoods. Erasing them changes the union bound by two. The proof constructs disjoint leaves by choosing exclusive vertices first.
- The arbitrary blow-up argument checks edges between clusters and within one cluster separately. The latter step needs the uniqueness of a color with available degree above 2a. The weaker common-neighbor argument for fixed constructions already includes repeated labels.
- The supremum argument transfers each fixed witness to every sufficiently large parameter by rounding down the cluster size. This is why a convergent subsequence suffices for the numerical lower bound but would not by itself give convergence.
- The two star comparisons include the lower and upper witnesses needed to compare with the proposed maximum. At r = 1 the double star has order 45, the star threshold is 46 or 47 and a bad coloring exists at 48.

### Finite certificates

The DRAT checker verifies the unsatisfiability of each particular CNF formula. The translation from the local obstruction to CNF and the proof that the symmetry reductions preserve at least one representative are in Section 4. These steps and the DRAT refutations are outside Lean. Neither the asymptotic statements nor the other infinite families depend on the external solver.

From this directory, run with CPython 3.12, [CaDiCaL](https://github.com/arminbiere/cadical) 2.1.3 and [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) on PATH.

```sh
python3 checks/sanity.py
python3 checks/replay.py
```

The [sanity check](sanity.txt) tests all pairs in both finite label sets. It also compares each possible pair of incident rows against direct leaf selection for a = 1 through 5, after fixing a central edge avoiding the chosen color.

The [replay script](checks/replay.py) regenerates the complete set of sorted triples by a second loop, checks all 41 input hashes, requires solver status 20, then runs DRAT-trim on each proof. A different proof hash is allowed only when the checker accepts it. Use `--save DIR` with an empty directory to retain the binary proofs and `--reuse DIR` to replay them without the solver. The repository stores hashes and the means to regenerate the traces. The largest binary trace in the reference run was 94,759,911 bytes.

## Prior work and scope

The source preprint was submitted on 11 December 2026. The two-center condition is a reformulation of its Lemma 2.2. Diameter-two decompositions and the sixteen-vertex triangle-free coloring are classical. The claims to compare are their applications to the proposed double-star formula, the general scaling argument and the resulting limit and threshold statements. Searching for the preprint, its authors, color-avoiding double stars, the constant and the finite constructions as of 14 December 2026 found no earlier direct resolution. Very recent or unindexed work may overlap. This draft was produced by OpenAI ChatGPT without independent human review.

Build the paper by running `pdflatex -halt-on-error main.tex` three times in this directory with a standard TeX Live installation.
