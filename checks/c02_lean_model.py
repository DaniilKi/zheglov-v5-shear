"""02: validate the model used in lean/WeylShear.lean.  Re-implements Lm / M / shear exactly as in the Lean file
(coefficient functions f[m][e] of x^m d^e, left multiplication by x + d^N via the Leibniz rule) and compares
with the true action on polynomials (x = multiplication by t, d = d/dt) for many (N,i,j), and checks the two
theorems shear_x1 and shear_x0 numerically on random coefficient arrays.  Exact integer arithmetic."""
import random, sys
from math import comb, perm
from fractions import Fraction
def Lm(N, f):
    g = {}
    for (m, e), v in f.items():
        # x * x^m d^e = x^(m+1) d^e
        g[(m+1, e)] = g.get((m+1, e), 0) + v
        # d^N x^m d^e = sum_k C(N,k) m^(k falling) x^(m-k) d^(N-k+e)
        for k in range(0, min(N, m)+1):
            g[(m-k, e+N-k)] = g.get((m-k, e+N-k), 0) + v*comb(N, k)*perm(m, k)
    return {k: v for k, v in g.items() if v}
def M(N, j, i):
    f = {(0, j): 1}
    for _ in range(i): f = Lm(N, f)
    return f
def act_elt(f, n):                        # apply sum f[m,e] x^m d^e to t^n -> dict power->coeff
    out = {}
    for (m, e), v in f.items():
        if e <= n:
            out[n-e+m] = out.get(n-e+m, 0) + v*perm(n, e)
    return {k: v for k, v in out.items() if v}
def act_op(N, j, i, n):                   # (x+d^N)^i d^j applied to t^n using the true action
    poly = {n: 1}
    def d(p, r):
        for _ in range(r):
            q = {}
            for a, c in p.items():
                if a > 0: q[a-1] = q.get(a-1, 0) + c*a
            p = q
        return p
    poly = d(poly, j)
    for _ in range(i):
        new = {}
        for a, c in poly.items(): new[a+1] = new.get(a+1, 0) + c
        for a, c in d(poly, N).items(): new[a] = new.get(a, 0) + c
        poly = new
    return {k: v for k, v in poly.items() if v}
random.seed(1)
ok = True; cnt = 0
for N in range(1, 6):
    for i in range(0, 5):
        for j in range(0, 4):
            f = M(N, j, i)
            for n in range(0, 14):
                cnt += 1
                if act_elt(f, n) != act_op(N, j, i, n): ok = False; print("MISMATCH", N, i, j, n)
print("model vs true action:", cnt, "cases", "PASS" if ok else "FAIL")
# theorems shear_x1 / shear_x0 (hypotheses: N > L)
cnt2 = 0
for _ in range(200):
    L = random.randint(1, 4); p = random.randint(1, 5); N = random.randint(L+1, L+6)
    c = {(i, j): random.randint(-5, 5) for i in range(p+1) for j in range(L+1)}
    tot = {}
    for (i, j), cij in c.items():
        for k, v in M(N, j, i).items(): tot[k] = tot.get(k, 0) + cij*v
    x1 = tot.get((1, (p-1)*N+L), 0); x0 = tot.get((0, (p-1)*N+L-1), 0)
    e1 = p*c[(p, L)]; e0 = c[(p-1, L-1)] + N*comb(p, 2)*c[(p, L)]
    cnt2 += 1
    if x1 != e1 or x0 != e0: ok = False; print("FAIL theorem", N, p, L, x1, e1, x0, e0)
print("theorems shear_x1, shear_x0:", cnt2, "random cases", "PASS" if ok else "FAIL")
print("RESULT: PASS" if ok else "RESULT: FAIL"); sys.exit(0 if ok else 1)
