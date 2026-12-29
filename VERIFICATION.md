# Verification guide

[Collection](README.md) · [All papers](PAPERS.md) · [Paper 63](#critical-window-manuscript-63) · [Reproduction](#reproduction)

## Preprints 00–09

Each row links to the hypotheses, theorem names and limits of one Lean file. The last column links to the output of the accompanying Python programs. These programs check calculations and examples. Two papers also use finite computations inside their proofs.

| Paper | Scope of the Lean proof | Python |
| --- | --- | --- |
| [00 · Gap frequencies](papers/00-gaps/#formal-verification) | [Theorem 1, including the unique complementary solution, all five gaps and the density](SolvedMath/Gaps.lean) | [Output](papers/00-gaps/verification.txt) |
| [01 · Parity of pattern-avoiding words](papers/01-parity/#formal-verification) | [Theorem 1 and Corollary 2 for actual binary words, including sharpness](SolvedMath/Parity.lean) | [Output](papers/01-parity/verification.txt) |
| [02 · Kurkov’s diagonal](papers/02-valuation/#formal-verification) | [The residue recurrence and valuations conditional on coefficient identities](SolvedMath/Valuation.lean) | [Output](papers/02-valuation/verification.txt) |
| [03 · Second graph eigenvalues](papers/03-eigenvalues/#formal-verification) | [Integer energy, determinant and power inequalities](SolvedMath/Eigenvalues.lean) | [Output](papers/03-eigenvalues/verification.txt) |
| [04 · Coincidences of shifted sequences](papers/04-coincidences/#formal-verification) | [Counting and gaps for the explicit rows at offsets 6 and 7](SolvedMath/Coincidences.lean) | [Output](papers/04-coincidences/verification.txt) |
| [05 · Weighted complementary sequences](papers/05-weighted/#formal-verification) | [The graph certificate at $k=q=3$ and cycle bounds](SolvedMath/Weighted.lean) | [Output](papers/05-weighted/verification.txt) |
| [06 · A golden-ratio bound](papers/06-golden/#formal-verification) | [The periodic comparison, mean and oscillation bounds](SolvedMath/Golden.lean) | [Output](papers/06-golden/verification.txt) |
| [07 · Dilation errors](papers/07-dilation/#formal-verification) | [The full interval criterion assuming the block laws](SolvedMath/Dilation.lean) | [Output](papers/07-dilation/verification.txt) |
| [08 · Stanley’s coefficient problem](papers/08-coefficients/#formal-verification) | [Finite coefficient counts, local error and overlap inequalities](SolvedMath/Coefficients.lean) | [Output](papers/08-coefficients/verification.txt) |
| [09 · Order and the Randić index](papers/09-radius/#formal-verification) | [The explicit tree’s radius and eigenvector, plus arithmetic inequalities](SolvedMath/Radius.lean) | [Output](papers/09-radius/verification.txt) |

## Graph manuscripts 10, 11 and 13

Use the [separate Lean and Mathlib build](verified/). The root Makefile covers papers 00–09.

- [10](papers/10-stars/) proves the sharp bound, both directions of equality, the growth constant, quantitative stability and the recurrence for every n ≥ 494. The [31 axiom checks](verified/audit.txt) include the equivalence with the forbidden star and the characterization of all large maximizers. The separate graph enumeration is a cross-check.
- [11](papers/11-double-stars/) proves the limit, linear gap, infinite families and spanning criterion. [Twenty axiom checks](verified/ramsey-audit.txt) audit the Lean development. The exact first failure also uses a cited case and [41 externally checked refutations](papers/11-double-stars/verification.txt). The paper gives the Boolean reduction and symmetry argument.
- [13](papers/13-four-star/) has a [Lean proof](verified/Frontiers/Star.lean) of all four assertions in Theorem 1 and the decimal enclosure of the growth constant. This includes equality precisely for disjoint unions of copies of $K_{5,5}$. The [finite checks](papers/13-four-star/verification.txt) reproduce the truth tables, rational moments and block count.

## Graph manuscript 14

[Paper 14](papers/14-many-colors/) uses its own Lean 4.35.0 project. The [formal theorem](papers/14-many-colors/lean/Many/Main.lean) includes the two-sided estimate and the normalized limit for every fixed positive cap. The [proof guide](papers/14-many-colors/#proof-guide) maps the paper to all 17 modules. See the [axiom audit](papers/14-many-colors/lean/audit.txt), [kernel replay](papers/14-many-colors/lean/local-replay.txt) and [six-checker export results](papers/14-many-colors/lean/external.txt). The small-graph tests are independent diagnostics.

## Threshold weights manuscript 15

[Paper 15](papers/15-threshold-weights/) uses a standalone Lean 4.35.0 project. The [strict and exact theorem](papers/15-threshold-weights/lean/Weight/Core.lean) and [nonnegative gate theorem](papers/15-threshold-weights/lean/Weight.lean) cover all of Theorem 1. The [proof guide](papers/15-threshold-weights/#proof-guide) maps the argument to 24 modules. See the [axiom audit](papers/15-threshold-weights/lean/audit.txt), [kernel replay](papers/15-threshold-weights/lean/local-replay.txt) and [six-checker export results](papers/15-threshold-weights/lean/external.txt). The rational examples are separate diagnostics.

## Higher-degree exact representations manuscript 16

[Paper 16](papers/16-exact-tradeoff/) uses a standalone Lean 4.35.0 project. The [degree tradeoff](papers/16-exact-tradeoff/lean/Higher/Bounds.lean) and [linear case](papers/16-exact-tradeoff/lean/Higher.lean) cover Theorem 1 and Corollary 2. See the [proof guide](papers/16-exact-tradeoff/#proof-guide), [audit](papers/16-exact-tradeoff/lean/audit.txt), [local replay](papers/16-exact-tradeoff/lean/local-replay.txt) and [six-checker export results](papers/16-exact-tradeoff/lean/external.txt). The proof is independent of paper 15.

## Maximum threshold weight manuscript 17

[Paper 17](papers/17-maximum-weight/) uses a standalone Lean 4.35.0 project. The [limit](papers/17-maximum-weight/lean/Extreme.lean) and [polynomial expressions](papers/17-maximum-weight/lean/Extreme/Ordinary.lean) are covered in the [proof guide](papers/17-maximum-weight/#proof-guide). See the [audit](papers/17-maximum-weight/lean/audit.txt), [local replay](papers/17-maximum-weight/lean/local-replay.txt), [six-checker export results](papers/17-maximum-weight/lean/external.txt) and [sources for the shared library](papers/17-maximum-weight/lean/SOURCES.md).

## Mixed discriminants manuscript 18

[Paper 18](papers/18-mixed-discriminants/) uses Lean 4.35.0. See the [statements](papers/18-mixed-discriminants/lean/Mixed.lean), [proof guide](papers/18-mixed-discriminants/#proof-guide), [audit](papers/18-mixed-discriminants/lean/audit.txt), [local replay](papers/18-mixed-discriminants/lean/local-replay.txt) and [six-checker export results](papers/18-mixed-discriminants/lean/external.txt). The export covers all 144 named theorems, including the coefficient definition, the original problem and the sharper bound.

## Sign permanents manuscript 19

[Paper 19](papers/19-sign-permanents/) uses Lean 4.35.0. See the [statements](papers/19-sign-permanents/lean/Range.lean), [proof guide](papers/19-sign-permanents/#proof-guide), [audit](papers/19-sign-permanents/lean/audit.txt), [local replay](papers/19-sign-permanents/lean/local-replay.txt) and [six-checker export results](papers/19-sign-permanents/lean/external.txt). The 74 named results include the identification of the range, an injection into ordered pairs of values, explicit bounds and the asymptotic theorem.

## Binary permanents manuscript 20

[Paper 20](papers/20-binary-gap/) uses Lean 4.35.0. See the [statements](papers/20-binary-gap/lean/Range.lean), [proof guide](papers/20-binary-gap/#proof-guide), [audit](papers/20-binary-gap/lean/audit.txt), [local replay](papers/20-binary-gap/lean/local-replay.txt) and [six-checker export results](papers/20-binary-gap/lean/external.txt). The 72 named results cover the binary matrix construction, the initial interval, the least omitted positive integer and its second-order logarithmic estimate.

## Proper hat guessing manuscript 21

[Paper 21](papers/21-proper-books/) uses Lean 4.35.0. See the [statements](papers/21-proper-books/lean/Spine/Result.lean), [proof guide](papers/21-proper-books/#proof-guide), [audit](papers/21-proper-books/lean/audit.txt), [local replay](papers/21-proper-books/lean/local-replay.txt) and [six-checker export results](papers/21-proper-books/lean/external.txt). The 174 named results include the projection bounds, sharp support cost, finite cases, matching argument and both directions of the game theorem.

## Winning page counts manuscript 22

[Paper 22](papers/22-page-counts/) uses Lean 4.35.0. See the [uniform theorem](papers/22-page-counts/lean/Spine/Onset.lean), [finite counterexample](papers/22-page-counts/lean/Spine/Blocks.lean), [audit](papers/22-page-counts/lean/audit.txt), [local replay](papers/22-page-counts/lean/local-replay.txt) and [external checks](papers/22-page-counts/lean/external.txt). The 237 named results include all 174 results from the library of paper 21. Both random experiments are proved using exact sums.

## Mixed discriminant constant manuscript 23

[Paper 23](papers/23-af-constant/) uses Lean 4.35.0. The [final statements](papers/23-af-constant/lean/AF/Conjecture.lean) connect multiplicity vectors, weighted logarithms and the limiting conjecture. The [product inequality](papers/23-af-constant/lean/AF/Gap.lean) includes singular inputs. See the [axiom audit](papers/23-af-constant/lean/audit.txt), [local replay](papers/23-af-constant/lean/local-replay.txt) and [external checks](papers/23-af-constant/lean/external.txt) for all 182 named theorems in 28 modules including the root.

## Permanent row factor manuscript 24

[Paper 24](papers/24-best-row-factor/) uses Lean 4.35.0. The [classification](papers/24-best-row-factor/lean/Best/Question.lean) quantifies over all admissible factors. The [product bound](papers/24-best-row-factor/lean/Best/Product.lean) includes zero rows. See the [axiom audit](papers/24-best-row-factor/lean/audit.txt), [local replay](papers/24-best-row-factor/lean/local-replay.txt) and [external checks](papers/24-best-row-factor/lean/external.txt) covering all 152 named theorems in 22 modules including the root.

## Double mixed discriminant manuscript 25

[Paper 25](papers/25-quantum-permanent/) uses Lean 4.35.0. The [explicit example](papers/25-quantum-permanent/lean/QP/Sign.lean) extends to [all dimensions at least six](papers/25-quantum-permanent/lean/QP/Family.lean). A [perturbation](papers/25-quantum-permanent/lean/QP/Strict.lean) handles strict positivity. See the [axiom audit](papers/25-quantum-permanent/lean/audit.txt), [local replay](papers/25-quantum-permanent/lean/local-replay.txt) and [external checks](papers/25-quantum-permanent/lean/external.txt) covering all 80 named theorems in 15 modules including the root.

## Bistochastic slice manuscript 26

[Paper 26](papers/26-bistochastic-slice/) uses Lean 4.35.0. The [nonconvexity theorem](papers/26-bistochastic-slice/lean/K/Question.lean) uses [classical additions](papers/26-bistochastic-slice/lean/K/Classical.lean) to [balance each map](papers/26-bistochastic-slice/lean/K/Balance.lean). See the [axiom audit](papers/26-bistochastic-slice/lean/audit.txt), [local replay](papers/26-bistochastic-slice/lean/local-replay.txt) and [external checks](papers/26-bistochastic-slice/lean/external.txt) covering all 140 named theorems in 31 modules including the root.

## Completely positive additions manuscript 27

[Paper 27](papers/27-coherent-addition/) uses Lean 4.35.0. The [instability theorem](papers/27-coherent-addition/lean/K/Kraus.lean), [asymptotic constant](papers/27-coherent-addition/lean/K/Limit.lean) and [four-dimensional noncentral value](papers/27-coherent-addition/lean/K/Shifted.lean) use one construction. The [axiom audit](papers/27-coherent-addition/lean/audit.txt), [local replay](papers/27-coherent-addition/lean/local-replay.txt) and [external checks](papers/27-coherent-addition/lean/external.txt) cover all 179 named theorems in 37 modules including the root.

## Determinant Lefschetz manuscript 28

[Paper 28](papers/28-nakano-lefschetz/) uses Lean 4.35.0. The [coordinate theorem](papers/28-nakano-lefschetz/lean/N/Coordinates.lean) proves bijectivity over the complex numbers. The [axiom audit](papers/28-nakano-lefschetz/lean/audit.txt), [local replay](papers/28-nakano-lefschetz/lean/local-replay.txt) and [external checks](papers/28-nakano-lefschetz/lean/external.txt) cover 50 named theorems in 12 modules including the root.

## Block permanent manuscript 29

[Paper 29](papers/29-marcus-modulus/) uses Lean 4.35.0. [Modulus.strong_modulus](papers/29-marcus-modulus/lean/Modulus.lean) states both permanent comparisons and their equality criteria. The [axiom audit](papers/29-marcus-modulus/lean/audit.txt), [local replay](papers/29-marcus-modulus/lean/local-replay.txt) and [external checks](papers/29-marcus-modulus/lean/external.txt) cover 477 named theorems in 86 modules including the root.

## Bapat–Sunder manuscript 30

[Paper 30](papers/30-bapat-sunder-remainder/) uses Lean 4.35.0. [Remainder.real_remainder](papers/30-bapat-sunder-remainder/lean/Remainder.lean) states the bounded remainder estimate. The [axiom audit](papers/30-bapat-sunder-remainder/lean/audit.txt), [local replay](papers/30-bapat-sunder-remainder/lean/local-replay.txt) and [external checks](papers/30-bapat-sunder-remainder/lean/external.txt) cover 216 named theorems in 38 modules including the root.

## Drury manuscript 31

[Paper 31](papers/31-drury-transposition/) uses Lean 4.35.0. [Transposition.real_second and Transposition.complex_second](papers/31-drury-transposition/lean/Transposition.lean) give the two asymptotic estimates. The [axiom audit](papers/31-drury-transposition/lean/audit.txt), [local replay](papers/31-drury-transposition/lean/local-replay.txt) and [external checks](papers/31-drury-transposition/lean/external.txt) cover 300 named theorems in 50 modules including the root.

## Real rank-two manuscript 32

[Paper 32](papers/32-real-rank-two/) uses Lean 4.35.0. [Plane.at_most_two and Plane.exactly_two](papers/32-real-rank-two/lean/TwoPlane.lean) give the two least upper bound statements. The [axiom audit](papers/32-real-rank-two/lean/audit.txt), [local replay](papers/32-real-rank-two/lean/local-replay.txt) and [external checks](papers/32-real-rank-two/lean/external.txt) cover 156 named theorems in 29 modules including the root.

## Tetrahedral moment manuscript 33

[Paper 33](papers/33-simplex-four/) uses Lean 4.35.0. [Four.simplex_stieltjes](papers/33-simplex-four/lean/SimplexFour.lean) covers all replication orders in the permanent and Laguerre formulas. The [axiom audit](papers/33-simplex-four/lean/audit.txt), [local replay](papers/33-simplex-four/lean/local-replay.txt) and [external checks](papers/33-simplex-four/lean/external.txt) cover 176 named theorems in 31 modules including the root.

## Kronecker permanent manuscript 34

[Paper 34](papers/34-chiral-permanents/) uses Lean 4.35.0. [Orbit.dominance_failure and Orbit.coefficient_failure](papers/34-chiral-permanents/lean/Chiral.lean) address positive definite tensor squares and positive semidefinite coefficient tests. [Chir.skew_real](papers/34-chiral-permanents/lean/C/Skew.lean) certifies the example of order five. The [verification record](papers/34-chiral-permanents/#verification) covers all 815 named theorems in 69 modules, with two builds and six external checks of each proof export.

## Lieb stability manuscript 35

[Paper 35](papers/35-lieb-stability/) uses Lean 4.35.0. [Modulus.real_threshold and Modulus.complex_threshold](papers/35-lieb-stability/lean/LiebPower.lean) include the lower bounds and counterexamples to every smaller nonnegative exponent. The [verification record](papers/35-lieb-stability/#verification) covers all 93 named theorems in 21 modules. Two builds gave identical exports and six external kernels checked each export.

## Mixed discriminant manuscript 36

[Paper 36](papers/36-spectral-bethe/) uses Lean 4.35.0. The [formal statements](papers/36-spectral-bethe/lean/Bethe.lean) give both upper bounds, equality for the row factor, and examples proving sharpness. The [verification record](papers/36-spectral-bethe/#verification) covers all 248 named theorems in 36 modules. Two builds gave identical exports and six kernels checked each export.

## Subgroup permanents manuscript 37

[Paper 37](papers/37-fractional-bases/) uses Lean 4.35.0. The [formal statements](papers/37-fractional-bases/lean/Bases.lean) cover the row product, fractional packing, transitive action and character inequalities. [Sharpness](papers/37-fractional-bases/lean/M/Sharp.lean) holds in every positive even order. The [verification record](papers/37-fractional-bases/#verification) covers all 377 named theorems in 67 modules. Both exports matched and each passed six kernel checks.

## Laguerre moments manuscript 38

[Paper 38](papers/38-laguerre-moments/) uses Lean 4.35.0. The [formal statements](papers/38-laguerre-moments/lean/Laguerre.lean) cover the signed shift interval, both families in Open Problem 7.3 and the common law for Laguerre squares. An [entrywise restatement](papers/38-laguerre-moments/lean/Fidelity.lean) expands the Kronecker product and permanent. The [verification record](papers/38-laguerre-moments/#verification) covers all 2,096 named theorems in 246 modules. The two builds produced byte-identical exports. Nanoda accepted the full dependency closure.

## Lorentzian ratios manuscript 39

[Paper 39](papers/39-lorentzian-ratios/) uses Lean 4.35.0. The [main theorem](papers/39-lorentzian-ratios/lean/Ratio.lean) proves unboundedness of the infimal constants. The [statement audit](papers/39-lorentzian-ratios/lean/Fidelity.lean) counts positive eigenvalues and spells out the product and normalization over strictly ordered pairs. The [verification record](papers/39-lorentzian-ratios/#verification) covers 78 named results, all 14 project modules and two byte-identical exports accepted by Nanoda.

## Fixed-rank manuscript 40

[Paper 40](papers/40-fixed-rank/) uses Lean 4.35.0. The [two bounds](papers/40-fixed-rank/lean/FixedRank.lean) require only the rank-two boundedness test. The [independent restatement](papers/40-fixed-rank/lean/Fidelity.lean) quantifies the uniform constant before the order, exponents and matrix. The [verification record](papers/40-fixed-rank/#verification) covers all 94 named results from one proof root, all 19 module replays and two byte-identical exports accepted by Nanoda.

## Long odd cycles manuscript 41

[Paper 41](papers/41-long-cycles/) uses Lean 4.35.0. The [cycle theorem](papers/41-long-cycles/lean/LongCycles.lean) gives the least upper bound including the limiting construction. The [independent statement](papers/41-long-cycles/lean/Fidelity.lean) defines the edge set by cyclic distance and counts positive eigenvalues. The [verification record](papers/41-long-cycles/#verification) covers all 52 named results from one proof root, all 13 module replays and two byte-identical exports accepted by Nanoda.

## Catalan threshold manuscript 42

[Paper 42](papers/42-catalan-threshold/) uses Lean 4.35.0. The [main results](papers/42-catalan-threshold/lean/WebSeparation.lean) compare the normalized polygon product and clique-web ratios with the Catalan threshold. The [independent statement](papers/42-catalan-threshold/lean/Fidelity.lean) specifies the cyclic distance, diagonal exponents, normalization, positive eigenvalue count and matrix rank. The [verification record](papers/42-catalan-threshold/#verification) covers 84 named results from one root, 16 module replays and two byte-identical exports accepted by Nanoda.

## Rank and vanishing manuscript 43

[Paper 43](papers/43-zero-rank/) uses Lean 4.35.0. The [main theorems](papers/43-zero-rank/lean/ZeroRank.lean) give the sharp uniform rank threshold, the exact spectra for one missing binary digit and the nonsingular criterion. The [independent statement](papers/43-zero-rank/lean/Fidelity.lean) expands the permutation sum, column span and sign condition. The [verification record](papers/43-zero-rank/#verification) covers all 70 named results from one root, 17 module replays and two byte-identical exports accepted by Nanoda.

## Dyadic local limit manuscript 44

[Paper 44](papers/44-dyadic-law/) uses Lean 4.35.0. The [main theorems](papers/44-dyadic-law/lean/DyadicLaw.lean) give the divisibility, explicit relative error and limit for growing powers of two. The [independent statement](papers/44-dyadic-law/lean/Fidelity.lean) specifies the full sign ensemble, its cardinality and the congruence event for the integer permanent. The [verification record](papers/44-dyadic-law/#verification) covers all 135 named results from one root, 21 module replays and two byte-identical exports accepted by Nanoda.

## Sharp exponent manuscript 45

[Paper 45](papers/45-sharp-exponent/) uses Lean 4.35.0. The [proof](papers/45-sharp-exponent/lean/SharpExponent.lean) gives the exact exponential rate of convergence to uniformity over every fixed finite field of odd order. The [independent statement](papers/45-sharp-exponent/lean/Fidelity.lean) spells out the permutation sum, normalized counts, finite lower bound, eventual upper bound and root limit for every sequence of targets. The [verification record](papers/45-sharp-exponent/#verification) covers all 132 named results from one root, 19 module replays and two byte-identical exports accepted by Nanoda.

## Permanent universality manuscript 46

[Paper 46](papers/46-permanent-universality/) uses Lean 4.35.0. The [proof](papers/46-permanent-universality/lean/Universality.lean) treats nonconstant iid entries over odd prime fields and a wider class of independent entries. The [independent statement](papers/46-permanent-universality/lean/Fidelity.lean) gives the product weights, permutation sum, support hypotheses and strict comparison with the limiting product in the question. The [verification record](papers/46-permanent-universality/#verification) covers 157 named results from one root, 24 module replays and two byte-identical exports accepted by Nanoda.

## Perfect matching manuscript 47

[Paper 47](papers/47-modular-matchings/) uses Lean 4.35.0. The [proof](papers/47-modular-matchings/lean/Matchings.lean) gives a common order threshold for all permitted factorizations, inclusion probabilities and residues. The [independent statement](papers/47-modular-matchings/lean/Fidelity.lean) counts exact covers by present edges and sums the probability of each qualifying hypergraph. The [verification record](papers/47-modular-matchings/#verification) covers 146 named results from one root, 27 module replays and two byte-identical exports accepted by Nanoda.

## Permanental rank manuscript 48

[Paper 48](papers/48-sharp-order/) uses Lean 4.35.0. The [proof](papers/48-sharp-order/lean/SharpOrder.lean) bounds the normalized rank failure probability and error at each permanent value. The [independent statement](papers/48-sharp-order/lean/Fidelity.lean) uses explicit matrix counts and permutation sums with a common upper constant for all sizes and targets over each fixed field. The [verification record](papers/48-sharp-order/#verification) covers 283 named results from one root, 48 module replays and two byte-identical exports accepted by Nanoda.

## Sparse permanent manuscript 49

[Paper 49](papers/49-sparse-permanent/) uses Lean 4.35.0. The [proof](papers/49-sparse-permanent/lean/SparsePermanent.lean) gives a quantitative estimate for independent entries over odd finite fields and both limits for perfect matching counts modulo odd primes. The [independent statement](papers/49-sparse-permanent/lean/Fidelity.lean) expands the matrix and graph laws and counts matchings by permutations. The [verification record](papers/49-sparse-permanent/#verification) covers 149 named results from one root, 25 module replays and two byte-identical exports accepted by Nanoda.

## Sharp threshold manuscript 50

[Paper 50](papers/50-sharp-threshold/) uses Lean 4.35.0. The [proof](papers/50-sharp-threshold/lean/SharpThreshold.lean) gives the sharp leading constant for permanent universality over odd prime fields and both limits for perfect matching counts modulo odd primes. The [independent statement](papers/50-sharp-threshold/lean/Fidelity.lean) expands the matrix and graph laws and counts matchings by permutations. The [verification record](papers/50-sharp-threshold/#verification) covers 274 named results from one root, 48 module replays and two byte-identical exports accepted by Nanoda.

## Broken-circuit manuscript 51

[Paper 51](papers/51-broken-circuits/) uses Lean 4.35.0. The [proof](papers/51-broken-circuits/lean/BrokenCircuit.lean) gives a rank-seven counterexample to both proposed cover bounds and matching asymptotic bounds for both cover numbers in growing rank. The [independent statement](papers/51-broken-circuits/lean/Fidelity.lean) uses Mathlib matroids and spells out the order, circuit, cover and density conditions. The [verification record](papers/51-broken-circuits/#verification) covers 99 named results from one root, 21 module replays and two byte-identical exports accepted by Nanoda. The separate [extremal proof](papers/51-broken-circuits/extremal/) gives the universal upper bound and examples approaching it in every prime characteristic. Its 43 named results belong to one dependency closure, with 11 modules replayed and two matching exports checked by Nanoda.

## Fractional coloring manuscript 52

[Paper 52](papers/52-fractional-coloring/) uses Lean 4.35.0. The [proof](papers/52-fractional-coloring/lean/Fractional.lean) computes both covering numbers. The [independent statement](papers/52-fractional-coloring/lean/Fidelity.lean) quantifies over binary matroids and uses nonnegative real weights on all common independent sets. The [verification record](papers/52-fractional-coloring/#verification) covers 52 named results from one root, ten module replays and two byte-identical exports accepted by Nanoda.

## Paving matroid manuscript 53

[Paper 53](papers/53-paving-colorings/) uses Lean 4.35.0. The [proof](papers/53-paving-colorings/lean/Joint.lean) constructs a common coloring on overlapping domains. The [independent statement](papers/53-paving-colorings/lean/Fidelity.lean) includes all positive color counts and arbitrary exception sets in a paving matroid. The [verification record](papers/53-paving-colorings/#verification) covers 35 named results from one root, ten module replays and two byte-identical exports accepted by Nanoda.

## Base orderability manuscript 54

[Paper 54](papers/54-base-orderability/) uses Lean 4.35.0. The [proof](papers/54-base-orderability/lean/Rainbow.lean) computes both individual minima and the common minimum. The [independent statement](papers/54-base-orderability/lean/Fidelity.lean) specifies both families of bases and the symmetric exchange requirement. The [verification record](papers/54-base-orderability/#verification) covers 72 named results, 41 module replays and two byte-identical exports checked by Nanoda.

## Circuit covers manuscript 55

[Paper 55](papers/55-circuit-paths/) uses Lean 4.35.0. The [proof](papers/55-circuit-paths/lean/CircuitPaths.lean) rules out every cyclic ordering. The [independent statement](papers/55-circuit-paths/lean/Fidelity.lean) specifies binary representations, complementary bases, and a missed circuit for each ordering. The [verification record](papers/55-circuit-paths/#verification) covers 30 named results, seven module replays and two byte-identical exports checked by Nanoda.

## Affine lines and circuit covers manuscript 56

[Paper 56](papers/56-affine-circuit-covers/) uses Lean 4.35.0. The [proof](papers/56-affine-circuit-covers/lean/LineCovers.lean) constructs the matroids from affine lines. The [independent statement](papers/56-affine-circuit-covers/lean/Fidelity.lean) specifies binary representability, covering number two, the edge and class bounds and the obstruction for pairs of bases. The [verification record](papers/56-affine-circuit-covers/#verification) covers 54 named results, 11 module replays and two byte-identical exports checked by Nanoda.

## Coherent forest colorings manuscript 57

[Paper 57](papers/57-coherent-forests/) uses Lean 4.35.0. The [proof](papers/57-coherent-forests/lean/Coherent.lean) shortens a walk of exchanges by recoloring two classes. The [independent statement](papers/57-coherent-forests/lean/Fidelity.lean) derives a single coloring for both deletions with a leaf in every nonempty monochromatic subgraph. The [verification record](papers/57-coherent-forests/#verification) covers 61 named results, 18 module replays and two byte-identical exports checked by Nanoda.

## Vertex deletions manuscript 58

[Paper 58](papers/58-vertex-deletions/) uses Lean 4.35.0. The [proof](papers/58-vertex-deletions/lean/StarPair.lean) rules out a common coloring. The [independent statement](papers/58-vertex-deletions/lean/Fidelity.lean) requires simplicity, two spanning trees for each deletion and failure of every coherent two-coloring. The [verification record](papers/58-vertex-deletions/#verification) covers 28 named results, 12 module replays and two byte-identical exports checked by Nanoda.

## Spanning trees in wheel arrays manuscript 59

[Paper 59](papers/59-wheel-arrays/) uses Lean 4.35.0. The [proof](papers/59-wheel-arrays/lean/Wheels.lean) gives both directions of the criterion. The [independent statement](papers/59-wheel-arrays/lean/Fidelity.lean) specifies the endpoints, the lists and the cut and edge counts for every spanning tree. The [verification record](papers/59-wheel-arrays/#verification) covers 33 named results, eight module replays and two byte-identical exports checked by Nanoda.

## List coloring of matroid intersections manuscript 60

[Paper 60](papers/60-common-lists/) uses Lean 4.35.0. The [proof](papers/60-common-lists/lean/CommonLists.lean) applies a convex potential to simultaneous exchanges. The [independent statement](papers/60-common-lists/lean/Fidelity.lean) specifies the separate input colorings, a common choice from the lists and the number of independence queries. The [verification record](papers/60-common-lists/#verification) covers 20 named results, eight module replays and two byte-identical exports checked by Nanoda.

## Weighted painting manuscript 61

[Paper 61](papers/61-weighted-painting/) uses Lean 4.35.0. The [strategy](papers/61-weighted-painting/lean/Painting.lean) preserves feasible covers as choices become irrevocable. The [independent game](papers/61-weighted-painting/lean/Fidelity.lean) checks every adaptive offer through the full token horizon. The [verification record](papers/61-weighted-painting/#verification) covers 18 named results, seven module replays and two byte-identical exports checked by Nanoda.

## The additive threshold for permanents manuscript 62

[Paper 62](papers/62-permanent-endpoint/) uses Lean 4.35.0. The [proof](papers/62-permanent-endpoint/lean/Endpoint.lean) proves sufficiency and constructs a family witnessing necessity. The [independent statement](papers/62-permanent-endpoint/lean/Fidelity.lean) expands the product laws, permutation sum and perfect matching counts. The [verification record](papers/62-permanent-endpoint/#verification) covers 389 named results, 86 module replays and two byte-identical exports checked by Nanoda.

## Critical window manuscript 63

[Paper 63](papers/63-matching-window/) gives the limiting residue law for independent bipartite edges at bounded additive slack. The [proof](papers/63-matching-window/lean/Mixture.lean) ends with a [fully expanded statement](papers/63-matching-window/lean/Fidelity.lean) in terms of Boolean matrices, product probabilities and counts of supported permutations. The modulus is a fixed odd prime. The target can depend on the size.

The [proof map](papers/63-matching-window/proof-map.tsv) and [axiom audit](papers/63-matching-window/lean/audit.txt) cover all 816 named results. The [single-root check](papers/63-matching-window/lean/single.txt) includes them all. Leanchecker [replayed 184 modules](papers/63-matching-window/lean/local-replay.txt). Nanoda accepted both the [original export](papers/63-matching-window/lean/external.txt) and the [fresh export](papers/63-matching-window/lean/fresh.txt), each with 26,890 theorems including dependencies. See the [Lean 4.35.0 instructions](papers/63-matching-window/#verification) to reproduce these checks.

## Standalone graph results

| Result | Lean statements | Independent checks |
| --- | --- | --- |
| Eulerian orientations | [Finite bounds and convergence](verified/Frontiers/Pauling.lean) and [signed integral](verified/Frontiers/Gauge.lean) | [Signed matrices, prefixes and exact counts](verified/checks/orientations.txt) |
| Star colorings | [Two-sided relative error for fixed palettes](verified/Frontiers/FixedPalette.lean), [cube construction](verified/Frontiers/Hypercube.lean) and [lower bound for growing palettes](verified/Frontiers/ManyLower.lean) | [Rank, penalty, incidence and hypercube checks](verified/checks/palettes.txt) |

The [Frontiers audit](verified/frontiers-audit.txt) covers these results and paper 13. Follow the [graph verification guide](verified/) for the Lean builds and independent checks. The growing-palette result is one-sided.

## Project Diderot

[Paper 03, Section 4](calculus/) has a separate Lean and Mathlib proof of the exponential bound from the two spectral estimates. Its nine additional statements include the integral for the logarithm bound and the derivative argument for all real x ≥ 11.

The [comparison project](comparison/) covers 214 explicit Lean statements across papers 02–09. It records the scope of each partial formalization, the successful [sandboxed six-kernel run](comparison/sandboxed-run.txt), and instructions for independent replay.

## Where finite computations enter the proof

[Paper 05, Section 5](papers/05-weighted/main.pdf) uses a finite graph to determine the coefficient for two orders of the weights at $q=k=3$. The [Python program](papers/05-weighted/verify.py) checks 298 and 313 paired edges. [Weighted.lean](SolvedMath/Weighted.lean) proves the bounds for walks of arbitrary length in these graphs. Connecting the graph to the original sequence uses the preceding sections of the paper.

[Paper 06, Sections 3 and 4](papers/06-golden/main.pdf) uses [grid.py](papers/06-golden/grid.py) for a rational interval estimate and [periods.py](papers/06-golden/periods.py) for $1\le k\le1023$. The [supplementary block check](papers/06-golden/blocks.py) is separate. The Lean proof covers periodic comparison and bounds on the iterates. The grid and finite search are checked in Python.

## Reproduction

The release was checked using CPython 3.12.16, NumPy 2.3.5, pdfLaTeX and Lean 4.19.0. The ten Lean modules use `Std`. The audit also imports `Lean`. Both are included in the pinned toolchain.

### Calculations

```sh
python3 -m pip install -r requirements.txt
python3 scripts/reproduce.py check
```

Each program runs in its paper directory with assertions enabled. The runner compares its output line by line with `verification.txt`. Paper 03 uses NumPy for the additional numerical eigenvalue tests. Its exact bounds use integer or rational arithmetic. Running its verifier directly without NumPy skips the numerical tests, so the resulting output will differ from the recorded run.

### Typesetting

```sh
python3 scripts/reproduce.py pdf
```

Use TeX Live with the article class, standard AMS packages, Latin Modern, geometry, microtype, booktabs and hyperref. The bibliographies are embedded in the LaTeX files. The script makes three passes in a fresh directory for each paper with shell escape disabled. A final-pass warning, missing glyph or bad box stops the build. Read the resulting PDF and logs in `build/<paper>/`. Different TeX installations may change line breaks and PDF metadata.

### Formal proofs

```sh
lake build
lake env lean scripts/Audit.lean
```

The [audit](scripts/Audit.lean) visits the dependencies of every theorem declaration from all ten compiled modules, including generated helper lemmas. It fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. In particular, a theorem depending on `sorryAx` fails. Generated declarations contribute to the diagnostic counts, so those counts do not measure how many mathematical results are in a paper.

A successful audit checks the Lean statements as written. To see exactly which assumptions a theorem takes, open its linked source and read its signature. For instance, `kurkov_conditional` in [Valuation.lean](SolvedMath/Valuation.lean) requires coefficient identities established by the written generating-function argument. Lean verifies the deduction from those identities. The same distinction applies to the block hypotheses in [Dilation.lean](SolvedMath/Dilation.lean).

## Checks on this edition

The following checks concern preprints 00–09.

All ten Python outputs matched. The PDFs were rebuilt from their LaTeX sources, the extracted text agreed page by page, and the page layouts were inspected. Each standalone source ZIP was opened and its contents compared with the corresponding files. The root Lean build and dependency audit passed for all ten modules. A full account of the mathematical limits appears in each paper directory.

[Return to the papers](README.md)
