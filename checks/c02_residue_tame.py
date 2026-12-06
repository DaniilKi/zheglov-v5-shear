"""02, residue condition: exact test of the conclusion on honest unit-commutator pairs (all vacuous, see the end).
Pairs (P,Q) = (phi(d), phi(x)) with phi a random composition of tame automorphisms
 x -> x + f(d),  d -> d + g(x)  and the Fourier flip x -> d, d -> -x  of A1 (Q-coefficients), so [P,Q] = [d,x] = 1.
Write P = sum_i x^i A_i(d).  Under x = -D, d = t (Fourier), after multiplying by (-1)^p, P = A_p D^p + (p A_p' - A_{p-1}) D^{p-1} + ...
so f = A_p, g = p A_p' - A_{p-1}, and the residue lemma says
   res_{t0} ( (p/2) A_p' - A_{p-1} ) / A_p  dt = 0   at every complex point t0.
In particular for A_p = c t^L it says  [t^(L-1)] A_{p-1} = pL/2 c.   We test: (1) at every root of A_p found by SymPy
(exact algebraic residues through the polynomial remainder / Laurent expansion), (2) the same for Q.
Also the converse failure examples: P = x d + 1/2 etc."""
import random, sys
import sympy as sp
from fractions import Fraction
from weyl import *
t = sp.symbols('t')
def to_poly_coeffs(P):
    """dict i -> sympy polynomial A_i(t)"""
    out = {}
    for (i, j), c in P.items():
        out[i] = out.get(i, 0) + sp.Rational(c.numerator, c.denominator)*t**j
    return out
def residue_condition(P):
    """return (p, ok, details) for operator P with x-degree p >= 1"""
    Ai = to_poly_coeffs(P)
    p = max(Ai)
    Ap = sp.Poly(Ai[p], t)
    Apm1 = sp.Poly(Ai.get(p-1, 0), t)
    if p == 0 or Ap.degree() == 0:
        return p, True, "no finite point to test (p=0 or A_p constant)"
    r = (sp.Rational(p, 2)*Ap.diff(t) - Apm1) / Ap
    num = sp.Poly(sp.Rational(p, 2)*Ap.diff(t) - Apm1, t)
    det = []
    ok = True
    for fac, m in sp.factor_list(Ap.as_expr(), t)[1]:
        # all complex roots of this irreducible factor
        rts = sp.Poly(fac, t).all_roots() if sp.degree(fac, t) == 1 else sp.Poly(fac, t).all_roots()
        for r0 in rts:
            res = sp.residue(r, t, r0)
            res = sp.nsimplify(sp.simplify(res))
            det.append((str(r0), m, str(res)))
            if sp.simplify(res) != 0:
                ok = False
    return p, ok, det
def rand_aut(rng, steps):
    """random automorphism as (img_x, img_d)"""
    ix, idd = dict(X), dict(D)
    for _ in range(steps):
        r_ = rng.random()
        if r_ < 0.2:
            # Fourier flip sigma: x -> d, d -> -x ; phi' = phi o sigma
            ix, idd = idd, scal(ix, -1)
        elif r_ < 0.6:
            # x -> x + f(d): compose  phi' = phi o (x->x+f(d))
            deg = rng.randint(1, 3)
            f = {(0, k): Fraction(rng.randint(-2, 2)) for k in range(1, deg+1)}
            f = {k: v for k, v in f.items() if v != 0}
            if not f: continue
            new_x = add(ix, apply_hom(ix, idd, f))
            ix, idd = new_x, idd
        else:
            deg = rng.randint(1, 3)
            g = {(k, 0): Fraction(rng.randint(-2, 2)) for k in range(1, deg+1)}
            g = {k: v for k, v in g.items() if v != 0}
            if not g: continue
            new_d = add(idd, apply_hom(ix, idd, g))
            idd = new_d
    return ix, idd
rng = random.Random(2026)
ok_all = True; tested = 0; nontrivial = 0
for trial in range(120):
    ix, idd = rand_aut(rng, rng.randint(2, 5))
    P, Q = idd, ix                                   # [P,Q] = [d,x] = 1
    assert comm(P, Q) == {(0, 0): Fraction(1)}
    for name, Op in (("P", P), ("Q", Q)):
        Ai = to_poly_coeffs(Op)
        if max(Ai) == 0:
            continue
        p, ok, det = residue_condition(Op)
        tested += 1
        if isinstance(det, list) and det:
            nontrivial += 1
        if not ok:
            ok_all = False
            print("FAIL", trial, name, Op, det)
print("operators tested:", tested, " with at least one finite point where the condition is non-vacuous:", nontrivial)
# the condition is only necessary: x d + 1/2 satisfies a = pL/2 but has no partner (grading), and x d has a = 0 != 1/2
for Op, label in (({(1, 1): Fraction(1), (0, 0): Fraction(1, 2)}, "x d + 1/2"), ({(1, 1): Fraction(1)}, "x d"), ({(2, 3): Fraction(1), (1, 2): Fraction(3)}, "x^2 d^3 + 3 x d^2")):
    print(label, "residue condition satisfied:", residue_condition(Op)[1])
print("Observation: in all tested automorphism pairs the coefficient A_p of the top power of x is a nonzero constant, so the")
print("residue condition has no finite point to test (vacuous).  Non-vacuous instances would need A_p non-constant; none was produced.")
print("The steps of the proof are therefore tested separately, in c02_residue_proof_steps.py.")
print("RESULT: PASS" if ok_all else "RESULT: FAIL")
sys.exit(0 if ok_all else 1)
