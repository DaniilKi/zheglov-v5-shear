"""02, extension of the residue lemma (item 17).  Claim (hand proof in the revised note): for P = f D^p + g D^(p-1) + ...
with polynomial coefficients and ANY differential operator C' = Q with polynomial coefficients (no commutation assumed),
   T_{t0}( [P,Q] B ) = 0 at every finite t0,  where B = d/ds (f^-s P^s D^-ps) at s=0.
Reason: [P,Q B] is a commutator, so T kills it; [P,QB] = [P,Q]B + Q[P,B]; Q[P,B] = Q V'_0 - Q U'_0 has T = 0.
If [P,Q]=1 this gives T(B)=0 (the lemma); and since [P,Q^j] = j Q^(j-1) it gives T(Q^i B)=0 for all i >= 0.
Here: exact test of the displayed claim for several polynomial Q (multiplication operators and one order-1 operator), P as in
c02_residue_proof_steps.py with poles of g/f etc. at t = 0 and -1.  Uses own PDO ring pdo.py (SymPy rationals)."""
import sys
import sympy as sp
from pdo import *
import pdo
pdo.TRUNC = 4
ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name, flush=True); ok = ok and bool(cond)
p = 2
f = t**2 + t; g = 3*t + 1; h = t**2 - 2
P = {p: f, p-1: g, p-2: h}
def R(s):
    return mul(mul({0: f**(-s)}, power(P, s)), Dpow(-p*s))
s_ = sp.symbols('s')
bj = {}
JMAX = 3
for j in range(1, JMAX + 1):
    pts = [(s, sp.cancel(R(s).get(-j, 0))) for s in range(0, 2*j + 3)]
    poly = sp.interpolate(pts, s_)
    bj[j] = sp.cancel(sp.diff(poly, s_).subs(s_, 0))
    print("b_%d'(0) computed" % j, flush=True)
B = {-j: bj[j] for j in bj}
Qs = {"Q = t^2": {0: t**2}, "Q = t^3 + 1": {0: t**3 + 1}, "Q = 1/1 * (t^2 D + t)": {1: t**2, 0: t},
      "Q = (t^2)^2 (square of a multiplication)": power({0: t**2}, 2)}
for name, Q in Qs.items():
    C = comm(P, Q)
    prod = mul(C, B)
    for t0 in (0, -1):
        res = T(prod, t0)
        check("T_{%d}([P,Q] B) = 0 for %s (order of [P,Q] = %d)" % (t0, name, max(C)), res == 0)
# control: with non-polynomial Q (poles) the residue is not always zero, so the test is not vacuous
resb = []
for Qbad in ({0: 1/t**2}, {0: 1/t**3}, {0: 1/(t + 1)**2}, {0: 1/t, 1: 1/t**2}):
    Cb = comm(P, Qbad)
    resb += [T(mul(Cb, B), t0) for t0 in (0, -1)]
print("control with Q having poles: residues", resb)
check("control: with non-polynomial Q the residue can be nonzero", any(r != 0 for r in resb))
print("RESULT: PASS" if ok else "RESULT: FAIL")
sys.exit(0 if ok else 1)
