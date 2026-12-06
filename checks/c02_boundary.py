"""02, Proposition 1: hypotheses p >= 1, L >= 1, N > L (referee finding 2, 6 Dec 2026).
Exact, own Weyl algebra (weyl.py).  Prints parameters; ends with PASS/FAIL.
 (a) the boundary case L=0, N=1, P=x^2+1: coefficient of d^0 in P(x+d,d) is 2, formula gives 1.
 (b) exhaustive small check: for 1<=p<=3, 1<=L<=3, N in L+1..L+3 and random integer coefficients on the
     rectangle [0,p]x[0,L] both formulas hold (coefficient of x d^((p-1)N+L) is p c_pL; of d^((p-1)N+L-1)
     is c_{p-1,L-1} + N C(p,2) c_pL).
 (c) N = L: formulas fail for some rectangle P, but ONLY when N = L = 1 (p >= 2); N = L >= 2 is fine
     (round 2: the exact range is in c02_boundary_exhaustive.py; N > L is sufficient, not sharp)."""
import random, sys
from math import comb
from fractions import Fraction
from weyl import mul, add, scal, power, apply_hom, X, D
def shear(P, N):
    return apply_hom(add(X, {(0, N): Fraction(1)}), D, P)
def formulas(P, p, L, N):
    S = shear(P, N)
    cpL = P.get((p, L), 0); cm = P.get((p-1, L-1), 0)
    ok1 = S.get((1, (p-1)*N+L), 0) == p*cpL
    ok0 = S.get((0, (p-1)*N+L-1), 0) == cm + N*comb(p, 2)*cpL
    return ok1, ok0
ok = True
# (a)
P = {(2, 0): Fraction(1), (0, 0): Fraction(1)}
S = shear(P, 1)
print("(a) shear of x^2+1 at N=1:", sorted(S.items()))
a_val = S.get((0, 0), 0); formula = 0 + 1*comb(2, 2)*1
print("    coefficient of d^0 =", a_val, "; formula c_{1,-1}+N C(2,2) c_{2,0} =", formula)
ok &= (a_val == 2 and formula == 1)
# (b)
random.seed(11)
cnt = 0
for p in range(1, 4):
    for L in range(1, 4):
        for N in range(L+1, L+4):
            for _ in range(15):
                Pp = {(i, j): Fraction(random.randint(-3, 3)) for i in range(p+1) for j in range(L+1)}
                Pp[(p, L)] = Fraction(random.choice([1, 2, -1, 3]))
                Pp = {k: v for k, v in Pp.items() if v != 0}
                a1, a0 = formulas(Pp, p, L, N)
                cnt += 1
                if not (a1 and a0):
                    ok = False; print("FAIL", p, L, N, Pp)
print("(b) random rectangle cases with p,L>=1, N>L:", cnt)
# (c)
fails = 0; tot = 0; failsL = {}
for p in range(2, 4):
    for L in range(1, 4):
        N = L
        for _ in range(30):
            Pp = {(i, j): Fraction(random.randint(-3, 3)) for i in range(p+1) for j in range(L+1)}
            Pp[(p, L)] = Fraction(1)
            Pp = {k: v for k, v in Pp.items() if v != 0}
            a1, a0 = formulas(Pp, p, L, N); tot += 1
            fails += (not (a1 and a0)); failsL[L] = failsL.get(L, 0) + (not (a1 and a0))
print("(c) N = L: formulas fail in", fails, "of", tot, "; failures by L:", failsL)
ok &= fails > 0 and all(v == 0 for k, v in failsL.items() if k >= 2)
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
