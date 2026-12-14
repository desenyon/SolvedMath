Gap Frequencies in a Complementary Sequence of Kimberling and Moses
Naitik Gupta

Source and computational checks

From the directory containing main.tex, run

    pdflatex -interaction=nonstopmode -halt-on-error main.tex
    pdflatex -interaction=nonstopmode -halt-on-error main.tex
    python3 anc/verify_sequences.py
    python3 anc/verify_frequencies.py
    python3 anc/verify_words.py

Use a TeX Live installation with the article class and lmodern, geometry,
amsmath, amssymb, amsthm, booktabs, microtype and hyperref. All bibliography
entries are in main.tex. No BibTeX run or shell escape is required.

The Python programs require Python 3.9 or later and use only the standard
library. They were tested with CPython 3.12.16. Run without -O. They need no
external files or network connection. All three scripts can run separately.

Section 9. Computational checks

1. verify_sequences.py builds the two sequences directly by complementation.
   It compares them with Proposition 2, verifies the first million positions
   and checks Table 1. The first witnesses printed by the program follow the
   one-based positions of Kimberling and Moses's Program 7.4. Subtract one
   from each endpoint to obtain the indices of Section 3. The script also
   checks the related equations of Section 8. For a smaller sample, run
   python3 anc/verify_sequences.py 10000 instead.

2. verify_frequencies.py uses two algorithms to compute the series in
   Theorem 5. The first propagates affine coefficients. The second works
   with integer representatives of residue classes. They must agree at
   every level up to 36. The script uses rational bounds to check the
   rounding of each frequency in Table 1.

3. verify_words.py counts the five gap patterns directly. It uses the density
   from Theorem 1 and the substitution property of Lemma 3, without using
   the five-frequency formula or the pair recursion. It returns exact
   rational enclosures at depth 42 and checks their widths and rounding.

Expected results at default settings

    Marks below 1,000,000           400036
    Complete gaps                   400035
    Gap counts for d = 1 to 5       99985  123660  86150  56958  33282
    Parameter triples               144
    U_36                            8843
    B_36                            128225624847894056
    Undecided classes at depth 42   1  36445  72892  36445  1

The first calculation is a finite test. The last two give enclosures for
the limits using the mathematical arguments of Sections 3 to 6. See
the Methodology paragraph of Section 1 for the role of AI in this work.
