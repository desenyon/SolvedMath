# Lean checks for eight Project Diderot papers

These are **partial formalizations** of the published first versions. Each paper link opens a guide with the exact statements, their proofs, their axioms and what remains in the manuscript. The 214 targets include supporting lemmas. They are not 214 independent research results.

| Paper | Targets | Checked in Lean | Outside the check |
| --- | ---: | --- | --- |
| [02 · Valuation](P02/) | 52 | Folded rows, the residue table and its induction, and the diagonal valuations under the coefficient identities. | Deriving the necessary coefficient identities from Kurkov’s triangle via the generating function remains a paper argument. |
| [03 · Eigenvalues](P03/) | 14 | Integer energy and determinant inequalities, the boundary quadratic form and integer power comparisons. | The graph construction, real variational argument, ceiling step and asymptotic result remain outside Lean. |
| [04 · Coincidences](P04/) | 13 | Coincidences, a counting bound and unbounded gaps for the explicit rows at offsets 6 and 7. | The derivation of the rows from complementarity, signs, limiting densities and other offsets remain outside Lean. |
| [05 · Weighted](P05/) | 18 | The finite graph for k = q = 3, with edge checks, reachability and maximum paired cycle mean one in both orders. | The passage from the sequences to the graph, logarithmic extrema and general shifts remain outside Lean. |
| [06 · Golden](P06/) | 38 | Construction of the inverse profile, transfer under the counting hypotheses, the mean identity and the oscillation bound. | The original complementary sequence, grid argument, finite small-shift verification, final extrema and automaton remain outside Lean. |
| [07 · Dilation](P07/) | 17 | The exact interval criterion for dilation errors under the block formula and the four bit laws. | Existence and uniqueness of the complementary pair, derivation of the block laws and frequency results remain outside Lean. |
| [08 · Coefficients](P08/) | 43 | Finite coefficient counts, the conditional local error estimate, overlap loss and separated digit windows. | The identification with the product and the infinite arguments for nonrationality and analytic continuation remain outside Lean. |
| [09 · Radius](P09/) | 19 | Radius four and a positive eigenvector of eigenvalue eight for the explicit 270,881-vertex tree, plus arithmetic inequalities. | The spectral and rank arguments, the full Randić comparison, the general graph construction and asymptotics remain outside Lean. |

For paper 03 there is also a [separate calculus proof](../calculus/) with nine targets. It uses the manuscript’s derivative argument and is separate from the 214 targets in this table.

## Verification conditions

**Sandboxed run passed.** [GitHub Actions run 49230057569](https://github.com/desenyon/SolvedMath/actions/runs/49230057569) checked [commit 23a6fa4](https://github.com/desenyon/SolvedMath/tree/23a6fa4b91c10b8ce70e3a4aa35f66ea0b603c26) with Lean 4.35.0. The [archived output](sandboxed-run.txt) records each paper and kernel. The [workflow](../.github/workflows/lean-comparison.yml) also ran the proof audit. All eight configurations passed statement comparison and replay by the default Lean kernel, the paranoid Lean checker, lean4lean, nanoda, con-leche and con-ron. In a disposable copy of each challenge, replacing the first target by `False` produced a statement mismatch in every case. The [audit](Audit.lean) examined 1,280 proof declarations including private and generated helpers. Each proof used a subset of `propext`, `Quot.sound` and `Classical.choice`.

**Earlier local run.** The [local comparison and negative controls](results.txt) ran with `--inadvisably-no-sandbox` because the local host could not start nested bubblewrap. The subsequent GitHub Actions run used Lake’s sandbox for every unmodified challenge. Use the sandboxed commands below to check the repository independently. They stop on a failed check and never fall back to an unsandboxed run.

The checked solutions match the [original Lean 4.19.0 modules](../SolvedMath/) verbatim except for one API rename, `Int.ediv_add_emod` to `Int.mul_ediv_add_emod` in [Golden.lean](SolvedMath/Golden.lean#L313). The original project and its audit still build separately. The eight v1 PDFs downloaded from Diderot matched the corresponding files in this repository byte for byte. [papers.json](papers.json) records the URLs and SHA-256 digests. [inputs.sha256](inputs.sha256) pins the proof and challenge sources.

## Reproduce

Use Linux with bubblewrap, working user namespaces, Python 3 and the [pinned toolchain](lean-toolchain). The comparison project has no package dependencies beyond Lean. From the repository root run

```sh
cd comparison
python3 verify.py
```

To check one paper, run e.g. `lake comparator --config P05/comparator.json --paranoid` in this directory. To check the file hashes, source parity and target coverage without running Lean, use `python3 verify.py --inputs-only`. To audit the compiled proof modules separately in a trusted checkout, run `lake build` followed by `lake env lean Audit.lean`.

## How to review the statements

The targets in each `Challenge.lean` were extracted from the corresponding proof signatures and fixed in separate files. Each imports only `Std`. The `sorry` placeholders stand for problems to solve in the challenge. The solution modules import no challenges and use no proof holes. The [metadata](../formalization.yaml) follows the formalization.yaml v0.4 schema.

A comparator can establish that a proof meets its Lean statement. A reader must judge whether the definitions, quantifiers and hypotheses match the paper, then compare the arguments. In particular, papers 03 and 04 use different methods for some estimates. These checks do not establish novelty, peer review, full-paper correctness or a human [Diderot certificate](https://projectdiderot.com/documentation).
