# The first coefficient after Zheglov’s shear

**Daniil Kiselev · Research note for independent review**

[Two-page proof (PDF)](02-Zheglov-shear.pdf) · [Hand proof](02-Zheglov-shear.md) · [Symbolic check](check_scalar.py) · [Exact checks](checks/) · [Lean](lean/) · [Zheglov v5, §6.2](https://arxiv.org/html/2410.06959v5#S6.SS2)

Does the distinguished coefficient in Step 7 vary with the shear parameter $N$? In Step 4, normal ordering the square of the sheared generator already produces an extra term $N\partial^{N-1}$. The note tracks the corrections for both operators and uses a residue identity for the original polynomial Weyl partner to conclude that the displayed Step 7 scalar is constant.

The proposed correction concerns this inference in the 19 January 2026 revision. Independent review of how the two corrected coefficients pass through the original normalizations is welcome.

```sh
python -m pip install sympy
python check_scalar.py
```

The script checks the scalar simplification and cancellation. Page 2 proves the residue condition used in the calculation.

## Hardened revision (6 December 2026)

The note was revised after two internal referee rounds. Proposition 1 (the coefficients after the shear) is restated with hypotheses p >= 1, L >= 1, N > L; the first published version stated it without these hypotheses, and it was false at L = 0, N = 1. The note now also fixes the exact locations in v5, the version examined, and its status. Added files: `checks/` (eight exact scripts and two helper modules; `bash checks/run_all.sh`, about 1 minute, needs sympy and python-flint) and `lean/` (three Lean 4 files with compiler outputs; they cover the shear formulas in a coefficient-function model of the Weyl algebra, the scalar identity and one integer identity behind the residue lemma, not the residue lemma itself). Review is internal (AI agents, two referee rounds); no outside specialist has reviewed the note.
