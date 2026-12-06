"""02, Proposition 1: EXHAUSTIVE boundary test (round 2, 6 Dec 2026).
For every p, L in 0..4 and N in 1..8, and EVERY monomial x^i d^j of the rectangle [0,p]x[0,L] (the shear is linear in P,
so this decides the two formulas for all coefficient arrays), compute the coefficients of x d^((p-1)N+L) and of d^((p-1)N+L-1)
in (x+d^N)^i d^j (own Weyl algebra weyl.py, exact) and compare with the prediction
   x d^((p-1)N+L):   p   if (i,j)=(p,L), else 0
   d^((p-1)N+L-1):   1 if (i,j)=(p-1,L-1);  N*C(p,2) if (i,j)=(p,L);  else 0.
Output: the set of (p,L,N) where the prediction holds for all monomials, versus the hypotheses of the paper (p>=1, L>=1, N>L)
and versus the predicted exact set  [L<=N and (N>=2 or p<=1)]  (derived by hand in NOTES.md R2.2).  Ends PASS/FAIL."""
import sys
from math import comb
from fractions import Fraction
from weyl import mul, power, add, X, D
def sh(i, j, N):
    base = add(X, {(0, N): Fraction(1)})
    return mul(power(base, i), power(D, j))
cache = {}
def S(i, j, N):
    if (i, j, N) not in cache: cache[(i, j, N)] = sh(i, j, N)
    return cache[(i, j, N)]
holds1 = {}; holds0 = {}
for p in range(1, 5):
    for L in range(0, 5):
        for N in range(1, 9):
            ok1 = ok0 = True
            for i in range(p+1):
                for j in range(L+1):
                    s = S(i, j, N)
                    c1 = s.get((1, (p-1)*N+L), 0)
                    c0 = s.get((0, (p-1)*N+L-1), 0)
                    e1 = p if (i, j) == (p, L) else 0
                    e0 = (1 if (i, j) == (p-1, L-1) else 0) + (N*comb(p, 2) if (i, j) == (p, L) else 0)
                    if c1 != e1: ok1 = False
                    if c0 != e0: ok0 = False
            holds1[(p, L, N)] = ok1; holds0[(p, L, N)] = ok0
bad = []
for k in holds1:
    p, L, N = k
    paper = (p >= 1 and L >= 1 and N > L)
    if paper and not (holds1[k] and holds0[k]): bad.append(("paper hypothesis but formula fails", k))
    pred_exact = (L <= N and (N >= 2 or p <= 1))
    if (holds1[k] and holds0[k]) != pred_exact and not (L == 0 and False):
        bad.append(("exact-set prediction mismatch", k, holds1[k], holds0[k]))
print("parameters: p in 1..4, L in 0..4, N in 1..8, all monomials of the rectangle")
print("first formula (x d^((p-1)N+L)) fails at:", sorted(k for k, v in holds1.items() if not v))
fails0 = sorted(k for k, v in holds0.items() if not v)
print("second formula fails at (p,L,N):", fails0)
print("mismatches:", bad)
print("RESULT: PASS" if not bad else "RESULT: FAIL")
sys.exit(0 if not bad else 1)
