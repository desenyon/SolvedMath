# ![SolvedMath — Papers, proofs and open problems](docs/solvedmath.svg)

<p align="center">
  <a href="PAPERS.md"><strong>All 63 papers</strong></a> &nbsp; · &nbsp;
  <a href="IMPACT.md">Impact ranking</a> &nbsp; · &nbsp;
  <a href="VERIFICATION.md">Verification guide</a> &nbsp; · &nbsp;
  <a href="#open-problems">Open problems</a> &nbsp; · &nbsp;
  <a href="#authorship-and-citation">Cite</a>
</p>

**SolvedMath** collects mathematical manuscripts, their sources and computer-checked proofs. Each paper has a guide explaining the argument and the scope of its formal verification.

| [10 preprints](PAPERS.md#publication-records) | [53 research drafts](PAPERS.md#creation-order) | [3 open problems](#open-problems) |
| :--- | :--- | :--- |
| Author-reviewed papers 00–09 | AI-generated manuscripts awaiting independent human review | Exploratory work with explicit gaps |

## Papers

### Start here

| Question | Read | Check |
| :--- | :--- | :--- |
| How often is the number of perfect matchings divisible by an odd prime at the matching threshold? | [63 · The critical window](papers/63-matching-window/main.pdf) | [Statement and replay](papers/63-matching-window/) |
| How sparse can independent entries be while still forcing a uniform permanent? | [62 · The exact threshold](papers/62-permanent-endpoint/main.pdf) | [Proof guide](papers/62-permanent-endpoint/) |
| Can a coloring strategy handle lists revealed one offer at a time? | [61 · Weighted painting](papers/61-weighted-painting/main.pdf) | [Strategy and hypotheses](papers/61-weighted-painting/) |
| How can two binary matroids violate a fractional coloring bound? | [52 · A 13-element example](papers/52-fractional-coloring/main.pdf) | [Construction](papers/52-fractional-coloring/) |
| How far does a permanent inequality extend to mixed discriminants? | [18 · The Brégman–Minc bound](papers/18-mixed-discriminants/main.pdf) | [Statement and proof](papers/18-mixed-discriminants/) |

> **From the cover** · How many two-colorings of the nine edges of $K_{3,3}$ let every vertex see both colors? The diagram shows one of 102. [Paper 10](papers/10-stars/) explains why disjoint copies of this graph attain the sharp bound.

### Browse by subject

Open a subject to see its papers in number order. Each title opens a PDF. Use **Notes** for the argument and **Source** for the manuscript archive. The [full index](PAPERS.md) lists every paper with its first commit and proof coverage. The [separate impact ranking](IMPACT.md) gives a reason for every placement.

<details>
<summary><strong>Random matrices and matching counts</strong> · 9 papers</summary>

| ID | Paper and files | Lean coverage |
| :-- | :--- | :--- |
| **44** | [A dyadic local limit theorem for the permanent of a random sign matrix](papers/44-dyadic-law/main.pdf)<br>[Notes](papers/44-dyadic-law/) · [Source](papers/44-dyadic-law/source.zip) | [Dyadic residues](papers/44-dyadic-law/#proof-guide) |
| **45** | [The sharp exponent for permanent equidistribution over finite fields](papers/45-sharp-exponent/main.pdf)<br>[Notes](papers/45-sharp-exponent/) · [Source](papers/45-sharp-exponent/source.zip) | [Sharp exponent](papers/45-sharp-exponent/#proof-guide) |
| **46** | [Universality of the permanent over finite fields of odd order](papers/46-permanent-universality/main.pdf)<br>[Notes](papers/46-permanent-universality/) · [Source](papers/46-permanent-universality/source.zip) | [Universality](papers/46-permanent-universality/#proof-guide) |
| **47** | [Perfect matching counts modulo integers in random hypergraphs](papers/47-modular-matchings/main.pdf)<br>[Notes](papers/47-modular-matchings/) · [Source](papers/47-modular-matchings/source.zip) | [Matchings](papers/47-modular-matchings/#proof-guide) |
| **48** | [The probability of deficient permanental rank over finite fields](papers/48-sharp-order/main.pdf)<br>[Notes](papers/48-sharp-order/) · [Source](papers/48-sharp-order/source.zip) | [Sharp order](papers/48-sharp-order/#proof-guide) |
| **49** | [A threshold for perfect matching counts modulo odd primes](papers/49-sparse-permanent/main.pdf)<br>[Notes](papers/49-sparse-permanent/) · [Source](papers/49-sparse-permanent/source.zip) | [Sparse permanents](papers/49-sparse-permanent/#proof-guide) |
| **50** | [A sharp threshold for permanent universality over prime fields](papers/50-sharp-threshold/main.pdf)<br>[Notes](papers/50-sharp-threshold/) · [Source](papers/50-sharp-threshold/source.zip) | [Sharp threshold](papers/50-sharp-threshold/#proof-guide) |
| **62** | [The additive threshold for permanent universality](papers/62-permanent-endpoint/main.pdf)<br>[Notes](papers/62-permanent-endpoint/) · [Source](papers/62-permanent-endpoint/source.zip) | [Permanent universality](papers/62-permanent-endpoint/#proof-guide) |
| **63** | [Perfect matching counts modulo odd primes in the critical window](papers/63-matching-window/main.pdf)<br>[Notes](papers/63-matching-window/) · [Source](papers/63-matching-window/source.zip) | [Matching law](papers/63-matching-window/#proof-guide) |

</details>

<details>
<summary><strong>Matroid colorings and circuit covers</strong> · 11 papers</summary>

| ID | Paper and files | Lean coverage |
| :-- | :--- | :--- |
| **51** | [Sharp bounds for covering matroids by bases without broken circuits](papers/51-broken-circuits/main.pdf)<br>[Notes](papers/51-broken-circuits/) · [Source](papers/51-broken-circuits/source.zip) | [Broken circuits](papers/51-broken-circuits/#proof-guide) |
| **52** | [A counterexample to the fractional coloring bound for the intersection of two matroids](papers/52-fractional-coloring/main.pdf)<br>[Notes](papers/52-fractional-coloring/) · [Source](papers/52-fractional-coloring/source.zip) | [Fractional coloring](papers/52-fractional-coloring/#proof-guide) |
| **53** | [Common and coherent colorings of paving matroids](papers/53-paving-colorings/main.pdf)<br>[Notes](papers/53-paving-colorings/) · [Source](papers/53-paving-colorings/source.zip) | [Paving matroids](papers/53-paving-colorings/#proof-guide) |
| **54** | [Base orderability and the common covering problem of Davies and McDiarmid](papers/54-base-orderability/main.pdf)<br>[Notes](papers/54-base-orderability/) · [Source](papers/54-base-orderability/source.zip) | [Base orderability](papers/54-base-orderability/#proof-guide) |
| **55** | [Binary matroids whose circuits cannot be covered by a path](papers/55-circuit-paths/main.pdf)<br>[Notes](papers/55-circuit-paths/) · [Source](papers/55-circuit-paths/source.zip) | [Circuit covers](papers/55-circuit-paths/#proof-guide) |
| **56** | [Nearly quadratic circuit covers in binary matroids of covering number two](papers/56-affine-circuit-covers/main.pdf)<br>[Notes](papers/56-affine-circuit-covers/) · [Source](papers/56-affine-circuit-covers/source.zip) | [Affine lines](papers/56-affine-circuit-covers/#proof-guide) |
| **57** | [Coherent forest colorings for two single-edge deletions](papers/57-coherent-forests/main.pdf)<br>[Notes](papers/57-coherent-forests/) · [Source](papers/57-coherent-forests/source.zip) | [Coherent forests](papers/57-coherent-forests/#proof-guide) |
| **58** | [Two vertex deletions with incompatible forest colorings](papers/58-vertex-deletions/main.pdf)<br>[Notes](papers/58-vertex-deletions/) · [Source](papers/58-vertex-deletions/source.zip) | [Vertex deletions](papers/58-vertex-deletions/#proof-guide) |
| **59** | [An exact selection criterion for wheel arrays](papers/59-wheel-arrays/main.pdf)<br>[Notes](papers/59-wheel-arrays/) · [Source](papers/59-wheel-arrays/source.zip) | [Wheel arrays](papers/59-wheel-arrays/#proof-guide) |
| **60** | [An additive list bound for intersections of matroids](papers/60-common-lists/main.pdf)<br>[Notes](papers/60-common-lists/) · [Source](papers/60-common-lists/source.zip) | [List coloring](papers/60-common-lists/#proof-guide) |
| **61** | [Weighted painting for intersections of matroids](papers/61-weighted-painting/main.pdf)<br>[Notes](papers/61-weighted-painting/) · [Source](papers/61-weighted-painting/source.zip) | [Weighted painting](papers/61-weighted-painting/#proof-guide) |

</details>

<details>
<summary><strong>Matrix inequalities and complex geometry</strong> · 17 papers</summary>

| ID | Paper and files | Lean coverage |
| :-- | :--- | :--- |
| **18** | [A Brégman–Minc Inequality for Mixed Discriminants](papers/18-mixed-discriminants/main.pdf)<br>[Notes](papers/18-mixed-discriminants/) · [Source](papers/18-mixed-discriminants/source.zip) | [Spectral inequality, trace bounds and eigenvalue cap](papers/18-mixed-discriminants/#proof-guide) |
| **23** | [A strict upper bound for the Alexandrov–Fenchel constant of mixed discriminants](papers/23-af-constant/main.pdf)<br>[Notes](papers/23-af-constant/) · [Source](papers/23-af-constant/source.zip) | [Gurvits’s Conjecture 5.3](papers/23-af-constant/#proof-guide) |
| **24** | [When is the random-order bound for permanents sharp at a row?](papers/24-best-row-factor/main.pdf)<br>[Notes](papers/24-best-row-factor/) · [Source](papers/24-best-row-factor/source.zip) | [Nguyen’s Question 5](papers/24-best-row-factor/#proof-guide) |
| **25** | [A negative double mixed discriminant in dimension six](papers/25-quantum-permanent/main.pdf)<br>[Notes](papers/25-quantum-permanent/) · [Source](papers/25-quantum-permanent/source.zip) | [Sra’s sign questions](papers/25-quantum-permanent/#proof-guide) |
| **26** | [Nonconvexity of the bistochastic slice of hereditary determinant positivity](papers/26-bistochastic-slice/main.pdf)<br>[Notes](papers/26-bistochastic-slice/) · [Source](papers/26-bistochastic-slice/source.zip) | [Sra’s convexity question](papers/26-bistochastic-slice/#proof-guide) |
| **27** | [Completely positive additions can destroy hereditary determinant positivity](papers/27-coherent-addition/main.pdf)<br>[Notes](papers/27-coherent-addition/) · [Source](papers/27-coherent-addition/source.zip) | [A single Kraus perturbation](papers/27-coherent-addition/#proof-guide) |
| **28** | [The determinant Lefschetz map under Nakano and dual Nakano positivity](papers/28-nakano-lefschetz/main.pdf)<br>[Notes](papers/28-nakano-lefschetz/) · [Source](papers/28-nakano-lefschetz/source.zip) | [Chen’s Question 6.2](papers/28-nakano-lefschetz/#proof-guide) |
| **29** | [A strong modulus inequality for pairs of orthogonal vectors](papers/29-marcus-modulus/main.pdf)<br>[Notes](papers/29-marcus-modulus/) · [Source](papers/29-marcus-modulus/source.zip) | [Petkov’s Remark 1.4 (1)](papers/29-marcus-modulus/#proof-guide) |
| **30** | [A bounded remainder for the real Bapat–Sunder eigenvalue ratio](papers/30-bapat-sunder-remainder/main.pdf)<br>[Notes](papers/30-bapat-sunder-remainder/) · [Source](papers/30-bapat-sunder-remainder/source.zip) | [Real eigenvalue ratio](papers/30-bapat-sunder-remainder/#proof-guide) |
| **31** | [The second term in Drury’s transposition ratio](papers/31-drury-transposition/main.pdf)<br>[Notes](papers/31-drury-transposition/) · [Source](papers/31-drury-transposition/source.zip) | [Transposition ratio](papers/31-drury-transposition/#proof-guide) |
| **32** | [The sharp constant in Drury’s transposition inequality for real rank two](papers/32-real-rank-two/main.pdf)<br>[Notes](papers/32-real-rank-two/) · [Source](papers/32-real-rank-two/source.zip) | [Real rank two](papers/32-real-rank-two/#proof-guide) |
| **33** | [A Stieltjes moment representation for the regular tetrahedron](papers/33-simplex-four/main.pdf)<br>[Notes](papers/33-simplex-four/) · [Source](papers/33-simplex-four/source.zip) | [Simplex moments](papers/33-simplex-four/#proof-guide) |
| **34** | [Counterexamples to chiral dominance for Kronecker permanents](papers/34-chiral-permanents/main.pdf)<br>[Notes](papers/34-chiral-permanents/) · [Source](papers/34-chiral-permanents/source.zip) | [Tensor permanents](papers/34-chiral-permanents/#proof-guide) |
| **35** | [Sharp powers in Lieb’s permanent inequality](papers/35-lieb-stability/main.pdf)<br>[Notes](papers/35-lieb-stability/) · [Source](papers/35-lieb-stability/source.zip) | [Block permanents](papers/35-lieb-stability/#proof-guide) |
| **36** | [Sharp spectral Bethe bounds for mixed discriminants](papers/36-spectral-bethe/main.pdf)<br>[Notes](papers/36-spectral-bethe/) · [Source](papers/36-spectral-bethe/source.zip) | [Mixed discriminants](papers/36-spectral-bethe/#proof-guide) |
| **37** | [Sharp permanent bounds from fractional packings of bases](papers/37-fractional-bases/main.pdf)<br>[Notes](papers/37-fractional-bases/) · [Source](papers/37-fractional-bases/source.zip) | [Subgroup permanents](papers/37-fractional-bases/#proof-guide) |
| **38** | [Stieltjes moments of repeated permanents for a shifted identity and a regular simplex](papers/38-laguerre-moments/main.pdf)<br>[Notes](papers/38-laguerre-moments/) · [Source](papers/38-laguerre-moments/source.zip) | [Laguerre moments](papers/38-laguerre-moments/#proof-guide) |

</details>

<details>
<summary><strong>Lorentzian matrices</strong> · 4 papers</summary>

| ID | Paper and files | Lean coverage |
| :-- | :--- | :--- |
| **39** | [Unbounded optimal constants for normalized ratios of Lorentzian matrices](papers/39-lorentzian-ratios/main.pdf)<br>[Notes](papers/39-lorentzian-ratios/) · [Source](papers/39-lorentzian-ratios/source.zip) | [Lorentzian ratios](papers/39-lorentzian-ratios/#proof-guide) |
| **40** | [Rank bounds for normalized ratios of Lorentzian matrices](papers/40-fixed-rank/main.pdf)<br>[Notes](papers/40-fixed-rank/) · [Source](papers/40-fixed-rank/source.zip) | [Fixed-rank bounds](papers/40-fixed-rank/#proof-guide) |
| **41** | [Sharp Lorentzian ratios for long odd cycles](papers/41-long-cycles/main.pdf)<br>[Notes](papers/41-long-cycles/) · [Source](papers/41-long-cycles/source.zip) | [Odd cycles](papers/41-long-cycles/#proof-guide) |
| **42** | [The Catalan threshold for Lorentzian clique-web ratios](papers/42-catalan-threshold/main.pdf)<br>[Notes](papers/42-catalan-threshold/) · [Source](papers/42-catalan-threshold/source.zip) | [Clique-web ratios](papers/42-catalan-threshold/#proof-guide) |

</details>

<details>
<summary><strong>Permanent values and rank</strong> · 3 papers</summary>

| ID | Paper and files | Lean coverage |
| :-- | :--- | :--- |
| **19** | [How many distinct permanents do sign matrices have?](papers/19-sign-permanents/main.pdf)<br>[Notes](papers/19-sign-permanents/) · [Source](papers/19-sign-permanents/source.zip) | [Sign matrices, path weights and range size](papers/19-sign-permanents/#proof-guide) |
| **20** | [The first missing permanent of a zero-one matrix](papers/20-binary-gap/main.pdf)<br>[Notes](papers/20-binary-gap/) · [Source](papers/20-binary-gap/source.zip) | [Consecutive values and the first gap](papers/20-binary-gap/#proof-guide) |
| **43** | [A sharp rank threshold for sign matrices with zero permanent](papers/43-zero-rank/main.pdf)<br>[Notes](papers/43-zero-rank/) · [Source](papers/43-zero-rank/source.zip) | [Rank and vanishing](papers/43-zero-rank/#proof-guide) |

</details>

<details>
<summary><strong>Graphs, Ramsey theory and hat guessing</strong> · 8 papers</summary>

| ID | Paper and files | Lean coverage |
| :-- | :--- | :--- |
| **03** | [A Quantitative Gap Between Second Adjacency and Laplacian Eigenvalues](papers/03-eigenvalues/main.pdf)<br>[Notes](papers/03-eigenvalues/) · [Source](papers/03-eigenvalues/source.zip) · [Diderot](https://projectdiderot.com/papers/8491b3e5-906f-43fe-b777-b4a0576776eb) | [Integer inequalities](SolvedMath/Eigenvalues.lean) · [Calculus supplement](calculus/) |
| **09** | [Spectral Bounds for Order and the Randić Index at Fixed Graph Radius](papers/09-radius/main.pdf)<br>[Notes](papers/09-radius/) · [Source](papers/09-radius/source.zip) · [Diderot](https://projectdiderot.com/papers/253349e1-fa53-40ab-bb5a-a71a8f940ac4) | [Tree, eigenvector and inequalities](SolvedMath/Radius.lean) |
| **10** | [Counting Two-Edge-Colorings Without a Monochromatic Three-Edge Star](papers/10-stars/main.pdf)<br>[Notes](papers/10-stars/) · [Source](papers/10-stars/source.zip) | [Sharp bound, equality, stability and recurrence](verified/Stars/) |
| **11** | [Color-Avoiding Ramsey Numbers of Double Stars](papers/11-double-stars/main.pdf)<br>[Notes](papers/11-double-stars/) · [Source](papers/11-double-stars/source.zip) | [Limit and infinite families](verified/Ramsey/)<br>[Separate SAT checks](papers/11-double-stars/checks/) |
| **13** | [The Exact Growth Constant for Two-Colorings Without Monochromatic Four-Edge Stars](papers/13-four-star/main.pdf)<br>[Notes](papers/13-four-star/) · [Source](papers/13-four-star/source.zip) | [All of Theorem 1 and the decimal bound](verified/Frontiers/Star.lean) |
| **14** | [Counting Edge Colorings Without a Monochromatic Star as the Number of Colors Grows](papers/14-many-colors/main.pdf)<br>[Notes](papers/14-many-colors/) · [Source](papers/14-many-colors/source.zip) | [Theorem 1, both limits and the explicit bounds](papers/14-many-colors/lean/Many/Main.lean) |
| **21** | [The proper hat guessing number of books](papers/21-proper-books/main.pdf)<br>[Notes](papers/21-proper-books/) · [Source](papers/21-proper-books/source.zip) | [Exact maximum and extremal cost](papers/21-proper-books/#proof-guide) |
| **22** | [How many pages does a hat guessing strategy need?](papers/22-page-counts/main.pdf)<br>[Notes](papers/22-page-counts/) · [Source](papers/22-page-counts/source.zip) | [Least page count and finite counterexample](papers/22-page-counts/#proof-guide) |

</details>

<details>
<summary><strong>Threshold functions</strong> · 3 papers</summary>

| ID | Paper and files | Lean coverage |
| :-- | :--- | :--- |
| **15** | [Sharp Integer Weights for Polynomial Threshold Functions of Fixed Degree](papers/15-threshold-weights/main.pdf)<br>[Notes](papers/15-threshold-weights/) · [Source](papers/15-threshold-weights/source.zip) | [All three limits at every fixed positive degree](papers/15-threshold-weights/#proof-guide) |
| **16** | [Large Integer Weights for Higher-Degree Exact Representations](papers/16-exact-tradeoff/main.pdf)<br>[Notes](papers/16-exact-tradeoff/) · [Source](papers/16-exact-tradeoff/source.zip) | [Full tradeoff and linear corollary](papers/16-exact-tradeoff/#proof-guide) |
| **17** | [The Maximum Integer Weight of a Polynomial Threshold Gate](papers/17-maximum-weight/main.pdf)<br>[Notes](papers/17-maximum-weight/) · [Source](papers/17-maximum-weight/source.zip) | [Full limit, finite bounds and arbitrary polynomial expressions](papers/17-maximum-weight/#proof-guide) |

</details>

<details>
<summary><strong>Sequences, words and coefficients</strong> · 8 papers</summary>

| ID | Paper and files | Lean coverage |
| :-- | :--- | :--- |
| **00** | [Gap Frequencies in a Complementary Sequence of Kimberling and Moses](papers/00-gaps/main.pdf)<br>[Notes](papers/00-gaps/) · [Source](papers/00-gaps/source.zip) · [Zenodo](https://zenodo.org/records/25172515) | [Theorem 1](SolvedMath/Gaps.lean) |
| **01** | [The First Parity Imbalance in Words Avoiding a Single Pattern](papers/01-parity/main.pdf)<br>[Notes](papers/01-parity/) · [Source](papers/01-parity/source.zip) · [Zenodo](https://zenodo.org/records/25174936) | [Binary criterion and sharpness](SolvedMath/Parity.lean) |
| **02** | [The 2-adic Valuation of Kurkov's Diagonal](papers/02-valuation/main.pdf)<br>[Notes](papers/02-valuation/) · [Source](papers/02-valuation/source.zip) · [Diderot](https://projectdiderot.com/papers/ac9fd16e-807b-494e-9249-fa3bb4082444) | [Valuations given coefficient identities](SolvedMath/Valuation.lean) |
| **04** | [Coincidences Between Consecutive Shifts of a Complementary Equation](papers/04-coincidences/main.pdf)<br>[Notes](papers/04-coincidences/) · [Source](papers/04-coincidences/source.zip) · [Diderot](https://projectdiderot.com/papers/262b3f5a-0ca4-48b5-8ca7-a7fe1b67031e) | [Offsets 6 and 7](SolvedMath/Coincidences.lean) |
| **05** | [Logarithmic Fluctuations in Weighted Complementary Sequences](papers/05-weighted/main.pdf)<br>[Notes](papers/05-weighted/) · [Source](papers/05-weighted/source.zip) · [Diderot](https://projectdiderot.com/papers/16403007-3886-4c19-96ab-499491e4a5e0) | [Graph certificate and cycle bounds](SolvedMath/Weighted.lean) |
| **06** | [A Golden-Ratio Bound for a Shifted Complementary Equation](papers/06-golden/main.pdf)<br>[Notes](papers/06-golden/) · [Source](papers/06-golden/source.zip) · [Diderot](https://projectdiderot.com/papers/c64c136a-0af9-44a8-989c-bb7a35efa8b1) | [Comparison and oscillation bounds](SolvedMath/Golden.lean) |
| **07** | [Dilation Errors in Complementary Sequences](papers/07-dilation/main.pdf)<br>[Notes](papers/07-dilation/) · [Source](papers/07-dilation/source.zip) · [Diderot](https://projectdiderot.com/papers/9c4fa2e4-67bc-41e9-b6f1-4bbbf4d7ba6b) | [Criterion given the block laws](SolvedMath/Dilation.lean) |
| **08** | [A Dominant Root Does Not Ensure Rationality in Stanley's Coefficient Problem](papers/08-coefficients/main.pdf)<br>[Notes](papers/08-coefficients/) · [Source](papers/08-coefficients/source.zip) · [Diderot](https://projectdiderot.com/papers/3c392f6b-5133-475f-9e7c-71fc51136bc2) | [Coefficient counts and error bounds](SolvedMath/Coefficients.lean) |

</details>

## Verify the results

The [verification guide](VERIFICATION.md) records hypotheses, proof coverage, build instructions and independent checks. A successful replay checks the formal statement. Readers should also compare that statement with the manuscript and its cited problems.

| Papers | Lean version | Instructions |
| :--- | :--- | :--- |
| 00–09 | 4.19.0 | [Root library](SolvedMath/) · [Axiom audit](scripts/Audit.lean) · [Calculations](VERIFICATION.md#calculations) |
| 03, Section 4 | 4.35.0 | [Separate calculus supplement](calculus/) |
| 10, 11, 13 | 4.19.0 | [Graph library](verified/) · [Additional SAT checks for 11](papers/11-double-stars/checks/) |
| 14–63 | 4.35.0 | Each paper has its own Lean project. Follow the verification section in its notes, for example [paper 63](papers/63-matching-window/#verification). |

The Lean proofs for 02–09 cover selected parts of the arguments. Paper 11 uses a cited case and 41 externally checked SAT refutations for its finite threshold. See [scope and prior work](PAPERS.md#scope-and-prior-work) for details.

## Open problems

Each project records partial results and a remaining gap. All three conjectures remain open here.

| Problem | Progress | Proofs and notes |
| :--- | :--- | :--- |
| Frankl’s union-closed sets conjecture | A Boolean cube in a connected component of a least weighted failure under a frequency cap | [Project](research/frankl/) · [Lean audit](research/frankl/audit.txt) |
| Caccetta–Häggkvist for directed triangles | Weighted bound through 11 vertices and a fractional covering inequality at arbitrary orders | [Finite bound](research/order-eleven/formal/Twelve.lean) · [Covering proof](research/order-eleven/structural/Fractional.lean) |
| Bermond–Thomassen for disjoint directed cycles | A bound on maximal packings of directed triangles in oriented graphs | [Project](research/bermond-thomassen/) · [Lean proof](research/bermond-thomassen/Packing.lean) |

[Research overview](research/) · [Handoff and remaining gaps](research/HANDOFF.md) · [Literature notes](research/sources/NOTES.md)

## Standalone graph results

The [graph library](verified/#frontiers) also proves bounds and convergence for Eulerian orientations, a signed integral formula, fixed-palette asymptotics and a lower bound for growing palettes. The [audit transcript](verified/frontiers-audit.txt) lists the statements and their dependencies.

## Authorship and citation

For papers **00–09**, OpenAI’s ChatGPT identified the questions, searched the literature and developed the original proofs, drafts and verification programs. Naitik Gupta independently reviewed the proofs and calculations. OpenAI Codex assisted with revision, further checks and Lean formalization. Six AI reviewers checked the nine follow-up papers separately from the author’s review.

Papers **10, 11 and 13–63** are unsigned research drafts. Independent assessment of their arguments and priority is pending.

The collection makes no claim of journal peer review. Literature searches cannot rule out earlier work. Cite the individual preprints using [BibTeX](references.bib) and link to a specific commit for the exact version. See [CITATION.cff](CITATION.cff) for the collection.
