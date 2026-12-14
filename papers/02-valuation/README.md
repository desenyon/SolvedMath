# The 2-adic Valuation of Kurkov's Diagonal

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Valuation.lean)

How many factors of two divide an entry on the diagonal of Kurkov’s triangle? The paper proves Luschny’s proposed formula. At an odd index the answer agrees with the exponent for the factorial of that index. At even indices, after a linear term is removed, a table of residues modulo 16 supplies the correction. See also [the diagonal itself](https://oeis.org/A386381).

**Source problem**  [Luschny · OEIS A402435 and A386381](https://oeis.org/A402435)

## Computational checks

16 residue transitions, 64 rational coefficient columns and the original triangle through index 512. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 2`. The rebuilt PDF and output go to `build/02-valuation/`.

## Formal verification

The file `SolvedMath/Valuation.lean` uses the namespace `SolvedMath.Valuation` and imports only `Std`. The final result for the original sequence, `kurkov_conditional`, is **conditional**. Its hypothesis `Identifications` lists what remains to be proved in Lean. The residue certificate itself is unconditional.

### What Lean proves

- **Sections 1–2.** `triangle` and `kurkov` implement equation (1). `first_entries` checks the ten printed terms. `boundaries` and `folded_rows` prove the boundary identities and the coefficient relation of Lemma 3 with factorial denominators cleared.
- **Sections 3–4.** `inverse_data` checks the tangent residues and the inverse of every odd square modulo 16. `first_coefficients`, `tail_vanishes`, `coeff_period` and `weighted_mod` reduce a full sum over k = 2 through i to the two terms in the paper, with arbitrary integral residues for the other factors. The proof includes i = 0, 1, 2. The operation `fullStep` is Lemma 4 in modular form. Its two unrestricted tail functions account for all factors at k ≥ 4. `fullStep_eq` and `unique_states` show that every trajectory with the prescribed initialization obeys the same truncated update.
- **Table 1.** `table_transition` evaluates every transition, including column 15 back to column 0. `memory_agrees` and `residues` prove the result for all indices by induction, checking the zero-padded start separately. `normalized` extracts the exact period-eight exponent from the last row.
- **Section 5.** `Exact x d` means that x equals 2 to the power d times an odd natural number. `cancel_odd` justifies clearing odd denominators. `factorial_split`, `quotient_exact` and `factorial_exact` prove the factorial identities. `positive_even_sum`, `central_even`, `secant_odd` and `convolution_odd` give the parity argument from the secant recurrence modulo two. `even_index` and `odd_index` conclude the valuations given the coefficient identities.
- **Theorem 1 and Corollary 2.** `coefficient_bridge` converts `Identifications` into the inputs for `diagonal` and `divisibility`. The latter proves the power-of-two divisibility and the full odd-quotient criterion, including n = 0. `kurkov_conditional` combines both statements for Kurkov’s diagonal.

### What remains outside Lean

The paper supplies the passage from the folded rows to the formal differential equation, the separation of even and odd parts, the exact rational recurrence and integrality in the ring of rationals with odd denominators. The formal result requires the resulting modular update, the secant recurrence modulo two and the two denominator-cleared coefficient formulas at the precision used in Section 5. Lean does not yet construct these data for the original triangle. The input hypotheses contain no entries from Table 1.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
