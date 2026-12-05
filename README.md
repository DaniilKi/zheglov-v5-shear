# The first coefficient after Zheglov’s shear

**Daniil Kiselev · Research note for independent review**

[Two-page proof (PDF)](02-Zheglov-shear.pdf) · [Hand proof](02-Zheglov-shear.md) · [Symbolic check](check_scalar.py) · [Zheglov v5, §6.2](https://arxiv.org/html/2410.06959v5#S6.SS2)

Does the distinguished coefficient in Step 7 vary with the shear parameter $N$? In Step 4, normal ordering the square of the sheared generator already produces an extra term $N\partial^{N-1}$. The note tracks the corrections for both operators and uses a residue identity for the original polynomial Weyl partner to conclude that the displayed Step 7 scalar is constant.

The proposed correction concerns this inference in the 19 January 2026 revision. Independent review of how the two corrected coefficients pass through the original normalizations is welcome.

```sh
python -m pip install sympy
python check_scalar.py
```

The script checks the scalar simplification and cancellation. Page 2 proves the residue condition used in the calculation.
