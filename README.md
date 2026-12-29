# ![SolvedMath — Papers, proofs and open problems](docs/solvedmath.svg)

<p align="center">
  <a href="#papers"><strong>Papers</strong></a> &nbsp; · &nbsp;
  <a href="PAPERS.md#creation-order">Creation order</a> &nbsp; · &nbsp;
  <a href="PAPERS.md#ranked-by-mathematical-significance">Significance ranking</a> &nbsp; · &nbsp;
  <a href="VERIFICATION.md">Verification guide</a> &nbsp; · &nbsp;
  <a href="#open-problems">Open problems</a>
</p>

**SolvedMath** collects 62 manuscripts in combinatorics, complex geometry, matrix theory, number theory, spectral graph theory and theoretical computer science. Each paper comes with its source, a guide to the argument and a record of what Lean verifies.

> **From the cover** · How many ways can you color the nine edges of $K_{3,3}$ with two colors so that every vertex sees both colors? The diagram shows one of 102. [Paper 10](papers/10-stars/) proves why disjoint copies of this graph attain the sharp bound.

## Papers

Titles open the PDFs. **Notes** links to the proof guide and **Source** downloads the manuscript files. Paper IDs stay fixed across revisions.

### Public preprints · 00–09

Naitik Gupta reviewed the original proofs and calculations in these ten preprints. The publication links were checked on December 14, 2026. The Lean proofs for 02–09 cover selected parts of the written arguments.

| ID | Paper · PDF and files | Lean coverage |
| :-- | :--- | :--- |
| **00** | [Gap Frequencies in a Complementary Sequence of Kimberling and Moses](papers/00-gaps/main.pdf)<br>[Notes](papers/00-gaps/) · [Source](papers/00-gaps/source.zip) · [Zenodo](https://zenodo.org/records/25172515) | [Theorem 1](SolvedMath/Gaps.lean) |
| **01** | [The First Parity Imbalance in Words Avoiding a Single Pattern](papers/01-parity/main.pdf)<br>[Notes](papers/01-parity/) · [Source](papers/01-parity/source.zip) · [Zenodo](https://zenodo.org/records/25174936) | [Binary criterion and sharpness](SolvedMath/Parity.lean) |
| **02** | [The 2-adic Valuation of Kurkov's Diagonal](papers/02-valuation/main.pdf)<br>[Notes](papers/02-valuation/) · [Source](papers/02-valuation/source.zip) · [Diderot](https://projectdiderot.com/papers/ac9fd16e-807b-494e-9249-fa3bb4082444) | [Valuations given coefficient identities](SolvedMath/Valuation.lean) |
| **03** | [A Quantitative Gap Between Second Adjacency and Laplacian Eigenvalues](papers/03-eigenvalues/main.pdf)<br>[Notes](papers/03-eigenvalues/) · [Source](papers/03-eigenvalues/source.zip) · [Diderot](https://projectdiderot.com/papers/8491b3e5-906f-43fe-b777-b4a0576776eb) | [Integer inequalities](SolvedMath/Eigenvalues.lean) · [Calculus supplement](calculus/) |
| **04** | [Coincidences Between Consecutive Shifts of a Complementary Equation](papers/04-coincidences/main.pdf)<br>[Notes](papers/04-coincidences/) · [Source](papers/04-coincidences/source.zip) · [Diderot](https://projectdiderot.com/papers/262b3f5a-0ca4-48b5-8ca7-a7fe1b67031e) | [Offsets 6 and 7](SolvedMath/Coincidences.lean) |
| **05** | [Logarithmic Fluctuations in Weighted Complementary Sequences](papers/05-weighted/main.pdf)<br>[Notes](papers/05-weighted/) · [Source](papers/05-weighted/source.zip) · [Diderot](https://projectdiderot.com/papers/16403007-3886-4c19-96ab-499491e4a5e0) | [Graph certificate and cycle bounds](SolvedMath/Weighted.lean) |
| **06** | [A Golden-Ratio Bound for a Shifted Complementary Equation](papers/06-golden/main.pdf)<br>[Notes](papers/06-golden/) · [Source](papers/06-golden/source.zip) · [Diderot](https://projectdiderot.com/papers/c64c136a-0af9-44a8-989c-bb7a35efa8b1) | [Comparison and oscillation bounds](SolvedMath/Golden.lean) |
| **07** | [Dilation Errors in Complementary Sequences](papers/07-dilation/main.pdf)<br>[Notes](papers/07-dilation/) · [Source](papers/07-dilation/source.zip) · [Diderot](https://projectdiderot.com/papers/9c4fa2e4-67bc-41e9-b6f1-4bbbf4d7ba6b) | [Criterion given the block laws](SolvedMath/Dilation.lean) |
| **08** | [A Dominant Root Does Not Ensure Rationality in Stanley's Coefficient Problem](papers/08-coefficients/main.pdf)<br>[Notes](papers/08-coefficients/) · [Source](papers/08-coefficients/source.zip) · [Diderot](https://projectdiderot.com/papers/3c392f6b-5133-475f-9e7c-71fc51136bc2) | [Coefficient counts and error bounds](SolvedMath/Coefficients.lean) |
| **09** | [Spectral Bounds for Order and the Randić Index at Fixed Graph Radius](papers/09-radius/main.pdf)<br>[Notes](papers/09-radius/) · [Source](papers/09-radius/source.zip) · [Diderot](https://projectdiderot.com/papers/253349e1-fa53-40ab-bb5a-a71a8f940ac4) | [Tree, eigenvector and inequalities](SolvedMath/Radius.lean) |

### Unsigned research drafts · 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61 and 62

These AI-generated manuscripts await independent human review of the arguments and their historical priority. Paper 11 also uses a cited case and 41 externally checked refutations for its finite threshold.

| ID | Paper · PDF and files | Lean coverage |
| :-- | :--- | :--- |
| **10** | [Counting Two-Edge-Colorings Without a Monochromatic Three-Edge Star](papers/10-stars/main.pdf)<br>[Notes](papers/10-stars/) · [Source](papers/10-stars/source.zip) | [Sharp bound, equality, stability and recurrence](verified/Stars/) |
| **11** | [Color-Avoiding Ramsey Numbers of Double Stars](papers/11-double-stars/main.pdf)<br>[Notes](papers/11-double-stars/) · [Source](papers/11-double-stars/source.zip) | [Limit and infinite families](verified/Ramsey/)<br>[Separate SAT checks](papers/11-double-stars/checks/) |
| **13** | [The Exact Growth Constant for Two-Colorings Without Monochromatic Four-Edge Stars](papers/13-four-star/main.pdf)<br>[Notes](papers/13-four-star/) · [Source](papers/13-four-star/source.zip) | [All of Theorem 1 and the decimal bound](verified/Frontiers/Star.lean) |
| **14** | [Counting Edge Colorings Without a Monochromatic Star as the Number of Colors Grows](papers/14-many-colors/main.pdf)<br>[Notes](papers/14-many-colors/) · [Source](papers/14-many-colors/source.zip) | [Theorem 1, both limits and the explicit bounds](papers/14-many-colors/lean/Many/Main.lean) |
| **15** | [Sharp Integer Weights for Polynomial Threshold Functions of Fixed Degree](papers/15-threshold-weights/main.pdf)<br>[Notes](papers/15-threshold-weights/) · [Source](papers/15-threshold-weights/source.zip) | [All three limits at every fixed positive degree](papers/15-threshold-weights/#proof-guide) |
| **16** | [Large Integer Weights for Higher-Degree Exact Representations](papers/16-exact-tradeoff/main.pdf)<br>[Notes](papers/16-exact-tradeoff/) · [Source](papers/16-exact-tradeoff/source.zip) | [Full tradeoff and linear corollary](papers/16-exact-tradeoff/#proof-guide) |
| **17** | [The Maximum Integer Weight of a Polynomial Threshold Gate](papers/17-maximum-weight/main.pdf)<br>[Notes](papers/17-maximum-weight/) · [Source](papers/17-maximum-weight/source.zip) | [Full limit, finite bounds and arbitrary polynomial expressions](papers/17-maximum-weight/#proof-guide) |
| **18** | [A Brégman–Minc Inequality for Mixed Discriminants](papers/18-mixed-discriminants/main.pdf)<br>[Notes](papers/18-mixed-discriminants/) · [Source](papers/18-mixed-discriminants/source.zip) | [Spectral inequality, trace bounds and eigenvalue cap](papers/18-mixed-discriminants/#proof-guide) |
| **19** | [How many distinct permanents do sign matrices have?](papers/19-sign-permanents/main.pdf)<br>[Notes](papers/19-sign-permanents/) · [Source](papers/19-sign-permanents/source.zip) | [Sign matrices, path weights and range size](papers/19-sign-permanents/#proof-guide) |
| **20** | [The first missing permanent of a zero-one matrix](papers/20-binary-gap/main.pdf)<br>[Notes](papers/20-binary-gap/) · [Source](papers/20-binary-gap/source.zip) | [Consecutive values and the first gap](papers/20-binary-gap/#proof-guide) |
| **21** | [The proper hat guessing number of books](papers/21-proper-books/main.pdf)<br>[Notes](papers/21-proper-books/) · [Source](papers/21-proper-books/source.zip) | [Exact maximum and extremal cost](papers/21-proper-books/#proof-guide) |
| **22** | [How many pages does a hat guessing strategy need?](papers/22-page-counts/main.pdf)<br>[Notes](papers/22-page-counts/) · [Source](papers/22-page-counts/source.zip) | [Least page count and finite counterexample](papers/22-page-counts/#proof-guide) |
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
| **39** | [Unbounded optimal constants for normalized ratios of Lorentzian matrices](papers/39-lorentzian-ratios/main.pdf)<br>[Notes](papers/39-lorentzian-ratios/) · [Source](papers/39-lorentzian-ratios/source.zip) | [Lorentzian ratios](papers/39-lorentzian-ratios/#proof-guide) |
| **40** | [Rank bounds for normalized ratios of Lorentzian matrices](papers/40-fixed-rank/main.pdf)<br>[Notes](papers/40-fixed-rank/) · [Source](papers/40-fixed-rank/source.zip) | [Fixed-rank bounds](papers/40-fixed-rank/#proof-guide) |
| **41** | [Sharp Lorentzian ratios for long odd cycles](papers/41-long-cycles/main.pdf)<br>[Notes](papers/41-long-cycles/) · [Source](papers/41-long-cycles/source.zip) | [Odd cycles](papers/41-long-cycles/#proof-guide) |
| **42** | [The Catalan threshold for Lorentzian clique-web ratios](papers/42-catalan-threshold/main.pdf)<br>[Notes](papers/42-catalan-threshold/) · [Source](papers/42-catalan-threshold/source.zip) | [Clique-web ratios](papers/42-catalan-threshold/#proof-guide) |
| **43** | [A sharp rank threshold for sign matrices with zero permanent](papers/43-zero-rank/main.pdf)<br>[Notes](papers/43-zero-rank/) · [Source](papers/43-zero-rank/source.zip) | [Rank and vanishing](papers/43-zero-rank/#proof-guide) |
| **44** | [A dyadic local limit theorem for the permanent of a random sign matrix](papers/44-dyadic-law/main.pdf)<br>[Notes](papers/44-dyadic-law/) · [Source](papers/44-dyadic-law/source.zip) | [Dyadic residues](papers/44-dyadic-law/#proof-guide) |
| **45** | [The sharp exponent for permanent equidistribution over finite fields](papers/45-sharp-exponent/main.pdf)<br>[Notes](papers/45-sharp-exponent/) · [Source](papers/45-sharp-exponent/source.zip) | [Sharp exponent](papers/45-sharp-exponent/#proof-guide) |
| **46** | [Universality of the permanent over finite fields of odd order](papers/46-permanent-universality/main.pdf)<br>[Notes](papers/46-permanent-universality/) · [Source](papers/46-permanent-universality/source.zip) | [Universality](papers/46-permanent-universality/#proof-guide) |
| **47** | [Perfect matching counts modulo integers in random hypergraphs](papers/47-modular-matchings/main.pdf)<br>[Notes](papers/47-modular-matchings/) · [Source](papers/47-modular-matchings/source.zip) | [Matchings](papers/47-modular-matchings/#proof-guide) |
| **48** | [The probability of deficient permanental rank over finite fields](papers/48-sharp-order/main.pdf)<br>[Notes](papers/48-sharp-order/) · [Source](papers/48-sharp-order/source.zip) | [Sharp order](papers/48-sharp-order/#proof-guide) |
| **49** | [A threshold for perfect matching counts modulo odd primes](papers/49-sparse-permanent/main.pdf)<br>[Notes](papers/49-sparse-permanent/) · [Source](papers/49-sparse-permanent/source.zip) | [Sparse permanents](papers/49-sparse-permanent/#proof-guide) |
| **50** | [A sharp threshold for permanent universality over prime fields](papers/50-sharp-threshold/main.pdf)<br>[Notes](papers/50-sharp-threshold/) · [Source](papers/50-sharp-threshold/source.zip) | [Sharp threshold](papers/50-sharp-threshold/#proof-guide) |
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
| **62** | [The additive threshold for permanent universality](papers/62-permanent-endpoint/main.pdf)<br>[Notes](papers/62-permanent-endpoint/) · [Source](papers/62-permanent-endpoint/source.zip) | [Permanent universality](papers/62-permanent-endpoint/#proof-guide) |

<details>
<summary><strong>Scope, assumptions and prior work</strong></summary>

- **00 and 01** start from the sequence and word definitions. The Lean proof for 01 covers the binary case.
- **03** proves the real exponential bound in a [separate project](calculus/) assuming two spectral estimates from the paper.
- **05 and 06** treat different weights. Paper 05 covers the weighted rows in the two source tables. Positivity for arbitrary longer shifts remains open. Paper 06 treats unit weights for every positive shift.
- **08** builds on Singh’s counterexample to Stanley’s original conjecture. **09** credits the earlier trureturing counterexamples and studies a smaller tree and asymptotic bounds.
- **14** combines a new upper estimate with the [existing hypercube lower bound](verified/Frontiers/ManyLower.lean). The [literature review](papers/14-many-colors/LITERATURE.md) distinguishes growing palettes from fixed-palette results.
- **15** determines the leading constant for fixed degrees two and above. The [literature review](papers/15-threshold-weights/LITERATURE.md) covers previous weight bounds and the known linear case.
- **16** addresses the [question of Babai, Hansen, Podolskii and Sun](papers/16-exact-tradeoff/LITERATURE.md) about representing an exact threshold function with a higher-degree polynomial.
- **17** determines the leading double logarithm for [Podolskii’s maximum over all degrees](papers/17-maximum-weight/LITERATURE.md).
- **18** answers [Barvinok’s upper-bound question](papers/18-mixed-discriminants/LITERATURE.md) for real positive semidefinite tuples under an eigenvalue cap.
- **19** determines the [order of the logarithm of the number of distinct permanents](papers/19-sign-permanents/LITERATURE.md) of square sign matrices.
- **20** determines the [linear term in the logarithm of the first missing permanent](papers/20-binary-gap/LITERATURE.md) of zero-one matrices.
- **21** determines the [maximum proper hat guessing number of books](papers/21-proper-books/LITERATURE.md) for every fixed spine size, answering Problem 7.3 of Adriaensen et al.
- **22** gives [the first winning page count up to additive o(d)](papers/22-page-counts/LITERATURE.md) for growing spines with d legal colors per page in the subexponential range, and disproves Zhai’s Conjecture 9.1.
- **23** proves [AF(n) ≤ 15n/16 for n ≥ 2](papers/23-af-constant/LITERATURE.md), ruling out the proposed limit 1 for AF(n)/n.
- **24** classifies [the rows where the random-order bound is pointwise best](papers/24-best-row-factor/LITERATURE.md) among all symmetric factors invariant under adding zeros.
- **25** constructs [a negative double mixed discriminant](papers/25-quantum-permanent/LITERATURE.md) for positive bistochastic maps in every dimension at least six.
- **26** proves [nonconvexity under the two bistochastic constraints](papers/26-bistochastic-slice/LITERATURE.md) for hereditary determinant positivity in every dimension at least nine.
- **27** gives a [completely positive perturbation](papers/27-coherent-addition/LITERATURE.md) that produces a negative quantum permanent on the full space in every dimension at least sixteen.
- **28** answers [Chen’s Question 6.2](papers/28-nakano-lefschetz/LITERATURE.md) by proving that the two Nakano conditions force the determinant Lefschetz map in bidegree (1,1) to be invertible for two by two matrices on complex four-space.
- **29** answers [Petkov’s first question in Remark 1.4](papers/29-marcus-modulus/LITERATURE.md) for any number of two by two blocks with diagonal blocks themselves diagonal. The comparison allows arbitrary phases of the block permanents.
- **30** answers [the first question of Section 10](papers/30-bapat-sunder-remainder/LITERATURE.md) of the paper on logarithmic growth of the Bapat–Sunder eigenvalue ratio. For real correlation matrices the supremum differs from half the natural logarithm of the order by a bounded amount.
- **31** answers [the first question at the end of Section 7](papers/31-drury-transposition/LITERATURE.md) in the third edition of Schubr’s paper on Drury’s transposition ratio. Over both fields the loss from log n equals log log log n up to a bounded error.
- **32** answers [the second question at the end of Section 7](papers/32-real-rank-two/LITERATURE.md) in the third edition of Schubr’s paper on Drury’s transposition ratio. The sharp uniform constant over real matrices of rank at most two is (1 + √7)/6.
- **33** answers [Eriksson’s tetrahedral moment question](papers/33-simplex-four/LITERATURE.md). One probability measure on [0, 256/81] represents every normalized permanent of the repeated simplex matrix.
- **34** refutes [Eriksson’s chiral dominance conjecture](papers/34-chiral-permanents/LITERATURE.md). Even for positive definite matrices, the permanent of a tensor square can be arbitrarily small relative to that of the conjugate product.
- **35** answers [Conjecture 7.4 on Lieb’s permanent inequality](papers/35-lieb-stability/LITERATURE.md). For block sizes p, q ≥ 2, the smallest uniform power of the Frobenius norm is 4 over the reals and 2 max(p, q) over the complex numbers.
- **36** gives a [noncommutative analogue of Nguyen’s row inequality](papers/36-spectral-bethe/LITERATURE.md). A function of the second and third spectral moments bounds mixed discriminants of complex positive semidefinite matrices with unit traces. The sharp entropy factor is √2 per matrix.
- **37** proves a [sharp power bound](papers/37-fractional-bases/LITERATURE.md) for absolute sums of permutation monomials. It applies to transitive groups of sufficiently small base density and all their subgroups. The general subgroup conjecture remains outside its scope.
- **38** answers [Eriksson’s Open Problem 7.3](papers/38-laguerre-moments/LITERATURE.md) for both matrix families in every dimension at least four. A common probability law for Laguerre squares gives a Stieltjes representation throughout the allowed interval of shifts.
- **39** answers the [universal constant question of Huang, Huh, Soskin and Wang](papers/39-lorentzian-ratios/LITERATURE.md). The optimal constants of normalized reduced bounded ratios for Lorentzian matrices are unbounded as the matrix order varies.
- **40** answers [Jung’s fixed-rank question](papers/40-fixed-rank/LITERATURE.md). At rank at most $r\ge3$, the same ratios are at most $e^2(r-1)$ in every matrix order.
- **41** proves sharpness of the [regular polygon construction](papers/41-long-cycles/LITERATURE.md) for the two-apex clique-web ratio. For odd cycle length $p\ge7$ the exact supremum is $(1+\cos(\pi/p))^p$.
- **42** answers the [finite polygon question](papers/42-catalan-threshold/LITERATURE.md). Every finite polygon value is below the Catalan threshold. Matrices of rank at most three exceed it with both parameters arbitrarily large.
- **43** gives the [sharp uniform rank threshold](papers/43-zero-rank/LITERATURE.md) for sign matrices with zero permanent. A nonsingular example exists exactly when $n+1$ is not a power of two.
- **44** proves a [dyadic local limit theorem](papers/44-dyadic-law/LITERATURE.md) for random sign permanents. The first $k$ free bits are asymptotically uniform with vanishing relative error whenever $4^k=o(n)$.
- **45** answers [Khodabandeh and Shinkar’s question about the exponent](papers/45-sharp-exponent/LITERATURE.md). Over each fixed field of odd order $q$, the $n$th root of the absolute error at any target value of the permanent tends to $1/q$.
- **46** answers the [general-distribution question of Hunter, Kwan and Sauermann](papers/46-permanent-universality/LITERATURE.md). For any nonconstant iid entry law on an odd prime field, the permanent tends to the uniform law. The result extends to odd extension fields under an affine support condition.
- **47** proves that perfect matching counts in independent random uniform hypergraphs become uniform modulo every fixed integer at least two. Edge size is at least three, a perfect matching has at least two edges and inclusion probabilities stay away from zero and one. The result includes graphs for odd moduli.
- **48** determines the order of the probability that all maximal permanents vanish in a uniform $n$ by $m$ matrix over a fixed finite field of odd order $q$. It is $\Theta_q(mq^{-n})$ for every $1\le m<n$. The error at each value of the square permanent has order $nq^{-n}$.
- **49** gives the threshold scale $\log n/n$ for the count of perfect matchings modulo a fixed odd prime in a sparse random balanced bipartite graph. The proof bounds the error for permanent values over finite fields of odd order with independent entries whose laws can vary with the matrix size.
- **50** proves that the permanent over a fixed odd prime field approaches uniformity if the entries are independent and no atom exceeds $1-(1+\varepsilon)\log n/n$ for fixed $\varepsilon>0$. A sparse bipartite graph shows that the leading constant one is sharp.
- **51** answers both parts of Jafari and Moghaddamzadeh’s Question 7 in the negative. For simple matroids of rank $s+1$, the sharp multiplier for each proposed covering bound is $s$. For binary projective geometry of growing rank $d$, both cover numbers are asymptotic to $2^{d+1}/d$.
- **52** disproves the fractional coloring conjecture of Aharoni, Berger, Joó, Kotlar and Ziv. Two binary matroids on thirteen elements require three common independent sets to cover the ground set. Their fractional minimum is $13/7$.
- **53** proves that separate $k$-colorings of two paving matroids on the same set guarantee a common $k$-coloring. The coherent coloring theorem allows arbitrary exception sets.
- **54** answers the Davies–McDiarmid question in the negative. Two base orderable matroids of rank six have individual covering numbers two and common covering number three.
- **55** disproves the alternating path conjecture of Bérczi and Schwarcz. In the binary examples every cyclic order misses a circuit, even if the bases need not alternate.
- **56** answers Question 3 of Bérczi and Schwarcz in the negative. Binary matroids of covering number two can require nearly quadratically many edges in any graph covering the circuits. Every partition reduction has a class of nearly linear size.
- **57** settles the graphic case of the singleton question of Bérczi, Chandrasekaran, Király and Szabo for every number of colors. One edge coloring works after either of two specified deletions.
- **58** answers the vertex question of Bérczi, Chandrasekaran, Király and Szabo in the negative. A simple graph admits a decomposition into two spanning trees after either of two vertex deletions, yet no common two-coloring works.
- **59** proves that Jung’s divisibility condition for the wheel arrays arising from Harvey’s counterexample to Kahn’s basis conjecture is sufficient in all even ranks. The proof gives an explicit selection whenever the condition holds.
- **60** proves the list bound suggested by Aharoni, Berger, Guo and Kotlar. Lists of size $1+\sum_i(q_i-1)$ suffice when matroid $i$ admits a coloring with $q_i$ colors.
- **61** gives a winning strategy for weighted online list coloring of matroid intersections. One token per requested color plus one for each absence from the supplied independent sets suffices at each element.
- **62** characterizes the atom bounds that force the permanent to approach the uniform law over a fixed odd prime field. For independent entries with atoms at most $1-\alpha_n$, the necessary and sufficient condition is $n\alpha_n-\log n\to+\infty$.

The [verification guide](VERIFICATION.md) lists the formal statements, assumptions and computations. The [Project Diderot comparison](comparison/) maps 214 targets to eight preprints.

</details>

## Open problems

Each project records partial results and a remaining gap. All three conjectures remain open here.

| Problem | Progress | Proofs and notes |
| :--- | :--- | :--- |
| Frankl’s union-closed sets conjecture | A Boolean cube in a connected component of a least weighted failure under a frequency cap | [Project](research/frankl/) · [Lean audit](research/frankl/audit.txt) |
| Caccetta–Häggkvist for directed triangles | Weighted bound through 11 vertices and a fractional covering inequality at arbitrary orders | [Finite bound](research/order-eleven/formal/Twelve.lean) · [Covering proof](research/order-eleven/structural/Fractional.lean) |
| Bermond–Thomassen for disjoint directed cycles | A bound on maximal packings of directed triangles in oriented graphs | [Project](research/bermond-thomassen/) · [Lean proof](research/bermond-thomassen/Packing.lean) |

[Research overview](research/) · [Handoff and remaining gaps](research/HANDOFF.md) · [Literature notes](research/sources/NOTES.md)

## Verify the results

| Project | Pinned Lean | Where to start |
| :--- | :--- | :--- |
| Papers 00–09 | 4.19.0 | [Root library](SolvedMath/) · [Axiom audit](scripts/Audit.lean) |
| Papers 10, 11 and 13 | 4.19.0 | [Graph library and build instructions](verified/) |
| Paper 14 | 4.35.0 | [Standalone proof and replay instructions](papers/14-many-colors/#verification) |
| Paper 15 | 4.35.0 | [Standalone proof and replay instructions](papers/15-threshold-weights/#verification) |
| Paper 16 | 4.35.0 | [Standalone proof and replay instructions](papers/16-exact-tradeoff/#verification) |
| Paper 17 | 4.35.0 | [Standalone proof and replay instructions](papers/17-maximum-weight/#verification) |
| Paper 18 | 4.35.0 | [Standalone proof and replay instructions](papers/18-mixed-discriminants/#verification) |
| Paper 19 | 4.35.0 | [Standalone proof and replay instructions](papers/19-sign-permanents/#verification) |
| Paper 20 | 4.35.0 | [Standalone proof and replay instructions](papers/20-binary-gap/#verification) |
| Paper 21 | 4.35.0 | [Standalone proof and replay instructions](papers/21-proper-books/#verification) |
| Paper 22 | 4.35.0 | [Standalone proof and replay instructions](papers/22-page-counts/#verification) |
| Paper 23 | 4.35.0 | [Standalone proof and replay instructions](papers/23-af-constant/#verification) |
| Paper 24 | 4.35.0 | [Standalone proof and replay instructions](papers/24-best-row-factor/#verification) |
| Paper 25 | 4.35.0 | [Standalone proof and replay instructions](papers/25-quantum-permanent/#verification) |
| Paper 26 | 4.35.0 | [Standalone proof and replay instructions](papers/26-bistochastic-slice/#verification) |
| Paper 27 | 4.35.0 | [Standalone proof and replay instructions](papers/27-coherent-addition/#verification) |
| Paper 28 | 4.35.0 | [Standalone proof and replay instructions](papers/28-nakano-lefschetz/#verification) |
| Paper 29 | 4.35.0 | [Standalone proof and replay instructions](papers/29-marcus-modulus/#verification) |
| Paper 30 | 4.35.0 | [Standalone proof and replay instructions](papers/30-bapat-sunder-remainder/#verification) |
| Paper 31 | 4.35.0 | [Standalone proof and replay instructions](papers/31-drury-transposition/#verification) |
| Paper 32 | 4.35.0 | [Standalone proof and replay instructions](papers/32-real-rank-two/#verification) |
| Paper 33 | 4.35.0 | [Standalone proof and replay instructions](papers/33-simplex-four/#verification) |
| Paper 34 | 4.35.0 | [Standalone proofs and replay instructions](papers/34-chiral-permanents/#verification) |
| Paper 35 | 4.35.0 | [Standalone proofs and replay instructions](papers/35-lieb-stability/#verification) |
| Paper 36 | 4.35.0 | [Standalone proofs and replay instructions](papers/36-spectral-bethe/#verification) |
| Paper 37 | 4.35.0 | [Standalone proofs and replay instructions](papers/37-fractional-bases/#verification) |
| Paper 38 | 4.35.0 | [Standalone proofs and replay instructions](papers/38-laguerre-moments/#verification) |
| Paper 39 | 4.35.0 | [Standalone proofs and replay instructions](papers/39-lorentzian-ratios/#verification) |
| Paper 40 | 4.35.0 | [Standalone proofs and replay instructions](papers/40-fixed-rank/#verification) |
| Paper 41 | 4.35.0 | [Standalone proofs and replay instructions](papers/41-long-cycles/#verification) |
| Paper 42 | 4.35.0 | [Standalone proofs and replay instructions](papers/42-catalan-threshold/#verification) |
| Paper 43 | 4.35.0 | [Standalone proofs and replay instructions](papers/43-zero-rank/#verification) |
| Paper 44 | 4.35.0 | [Standalone proofs and replay instructions](papers/44-dyadic-law/#verification) |
| Paper 45 | 4.35.0 | [Standalone proofs and replay instructions](papers/45-sharp-exponent/#verification) |
| Paper 46 | 4.35.0 | [Standalone proofs and replay instructions](papers/46-permanent-universality/#verification) |
| Paper 47 | 4.35.0 | [Standalone proofs and replay instructions](papers/47-modular-matchings/#verification) |
| Paper 48 | 4.35.0 | [Standalone proofs and replay instructions](papers/48-sharp-order/#verification) |
| Paper 49 | 4.35.0 | [Standalone proofs and replay instructions](papers/49-sparse-permanent/#verification) |
| Paper 50 | 4.35.0 | [Standalone proofs and replay instructions](papers/50-sharp-threshold/#verification) |
| Paper 51 | 4.35.0 | [Standalone proofs and replay instructions](papers/51-broken-circuits/#verification) |
| Paper 52 | 4.35.0 | [Standalone proofs and replay instructions](papers/52-fractional-coloring/#verification) |
| Paper 53 | 4.35.0 | [Standalone proofs and replay instructions](papers/53-paving-colorings/#verification) |
| Paper 54 | 4.35.0 | [Standalone proofs and replay instructions](papers/54-base-orderability/#verification) |
| Paper 55 | 4.35.0 | [Standalone proofs and replay instructions](papers/55-circuit-paths/#verification) |
| Paper 56 | 4.35.0 | [Standalone proofs and replay instructions](papers/56-affine-circuit-covers/#verification) |
| Paper 57 | 4.35.0 | [Standalone proofs and replay instructions](papers/57-coherent-forests/#verification) |
| Paper 58 | 4.35.0 | [Standalone proofs and replay instructions](papers/58-vertex-deletions/#verification) |
| Paper 59 | 4.35.0 | [Standalone proofs and replay instructions](papers/59-wheel-arrays/#verification) |
| Paper 60 | 4.35.0 | [Standalone proofs and replay instructions](papers/60-common-lists/#verification) |
| Paper 61 | 4.35.0 | [Standalone proofs and replay instructions](papers/61-weighted-painting/#verification) |
| Paper 62 | 4.35.0 | [Standalone proofs and replay instructions](papers/62-permanent-endpoint/#verification) |
| Paper 03, Section 4 | 4.35.0 | [Calculus proof and comparison](calculus/) |
| Open problems | 4.34.1 | [Project-specific replay instructions](research/#reproduction) |

For **00–09**, run the following from the repository root. The calculation checks use Python 3.12 and NumPy. Rebuilding the PDFs requires pdfLaTeX. The Lean build uses the standard library.

```sh
make lean    # Build and audit the Lean proofs
make check   # Reproduce the calculations
make pdf     # Rebuild the manuscripts
```

Use `make all` for all three steps. To check one paper, for example paper 01, run `lake build SolvedMath.Parity` and `python3 scripts/reproduce.py all --only 1`.

### Standalone graph results

The [graph library](verified/#frontiers) also proves bounds and convergence for Eulerian orientations, a signed integral formula, fixed-palette asymptotics and a lower bound for growing palettes. The [audit transcript](verified/frontiers-audit.txt) lists the statements and their dependencies.

## Authorship and citation

For papers **00–09**, OpenAI’s ChatGPT identified the questions, searched the literature and developed the original proofs, drafts and verification programs. Naitik Gupta independently reviewed the proofs and calculations. OpenAI Codex assisted with revision, further checks and Lean formalization. Six AI reviewers checked the nine follow-up papers separately from the author’s review.

The collection makes no claim of journal peer review. Literature searches cannot rule out earlier work. Cite the individual preprints using [BibTeX](references.bib) and link to a specific commit for the exact version. See [CITATION.cff](CITATION.cff) for the collection.
