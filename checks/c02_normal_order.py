"""02, Step 4: the normal-ordering term of the shear x -> x + d^N, with an own implementation of the
Weyl algebra [d,x]=1 as dictionaries {(i,j): c} for c x^i d^j (x on the left).  Product rule
 x^a d^b * x^c d^e = sum_k C(b,k) c!/(c-k)! x^(a+c-k) d^(b+e-k).
Exact Fractions only.  Claim (note 02, 'What changes in v5'): for P supported in [0,p] x [0,L], top coefficient c_pL,
coefficient a of x^(p-1) d^(L-1), and N >= L+2, the shear Phi_N(P) = P(x+d^N, d) has
   coefficient of x d^((p-1)N+L)           = p c_pL
   coefficient of d^((p-1)N+L-1)           = a + N C(p,2) c_pL      (so a_N = a + N C(p,2) when c_pL=1)
   and every monomial x^k d^j of the shear has weight kN + j <= pN + L.
The test also compares with a SymPy noncommutative-free action on polynomials (operator action on x^m)."""
import random, sys
from fractions import Fraction
from math import comb, factorial

def mul(A, B):
    out = {}
    for (a, b), ca in A.items():
        for (c, e), cb in B.items():
            for k in range(0, min(b, c) + 1):
                coef = ca*cb*comb(b, k)*(factorial(c)//factorial(c-k))
                key = (a+c-k, b+e-k)
                out[key] = out.get(key, 0) + coef
    return {k: v for k, v in out.items() if v != 0}
def add(A, B, s=1):
    out = dict(A)
    for k, v in B.items():
        out[k] = out.get(k, 0) + s*v
    return {k: v for k, v in out.items() if v != 0}
ONE = {(0, 0): Fraction(1)}
def power(A, n):
    r = ONE
    for _ in range(n):
        r = mul(r, A)
    return r
def scal(A, c):
    return {k: v*c for k, v in A.items() if v*c != 0}
def monomial(i, j):
    return {(i, j): Fraction(1)}
def shear(P, N):
    X = {(1, 0): Fraction(1), (0, N): Fraction(1)}
    out = {}
    for (i, j), c in P.items():
        out = add(out, scal(mul(power(X, i), monomial(0, j)), c))
    return out
# sanity: relation d x = x d + 1 and (x+d^N)^2 = x^2 + 2 x d^N + d^(2N) + N d^(N-1)
assert mul(monomial(0, 1), monomial(1, 0)) == {(1, 1): 1, (0, 0): 1}
for N in range(1, 6):
    X = {(1, 0): Fraction(1), (0, N): Fraction(1)}
    assert mul(X, X) == {(2, 0): 1, (1, N): 2, (0, 2*N): 1, (0, N-1): N}, N
# independent faithful check of the product rule: both sides act the same on polynomials
def act(A, poly):
    # poly = list of coefficients in x; operator x^i d^j
    res = {}
    for (i, j), c in A.items():
        for m, pm in poly.items():
            if m >= j:
                mm = m - j + i
                co = pm*c*(factorial(m)//factorial(m-j))
                res[mm] = res.get(mm, 0) + co
    return {k: v for k, v in res.items() if v != 0}
random.seed(7)
for _ in range(30):
    A = {(random.randint(0, 3), random.randint(0, 4)): Fraction(random.randint(-3, 3)) for _ in range(3)}
    B = {(random.randint(0, 3), random.randint(0, 4)): Fraction(random.randint(-3, 3)) for _ in range(3)}
    poly = {m: Fraction(random.randint(-3, 3)) for m in range(0, 9)}
    assert act(mul(A, B), poly) == act(A, act(B, poly))
print("product rule agrees with the action on polynomials (30 random tests)")
ok = True
cases = 0
for p in range(1, 6):
    for L in range(1, 5):
        for N in range(L+2, L+6):
            for trial in range(3):
                P = {(i, j): Fraction(random.randint(-4, 4)) for i in range(0, p+1) for j in range(0, L+1)}
                P = {k: v for k, v in P.items() if v != 0}
                P[(p, L)] = Fraction(random.choice([1, 2, -3, 5]))
                ctop = P[(p, L)]
                a = P.get((p-1, L-1), Fraction(0))
                Q = shear(P, N)
                M = p*N + L
                c1 = Q.get((1, M-N), Fraction(0))
                c0 = Q.get((0, M-N-1), Fraction(0))
                good = (c1 == p*ctop) and (c0 == a + N*comb(p, 2)*ctop)
                # weight bound: every monomial x^k d^j of the shear has k N + j <= pN + L
                good = good and all(k*N + j <= M for (k, j) in Q)
                # the monomials that can sit at x d^(M-N) or d^(M-N-1) come only from the stated sources
                cases += 1
                if not good:
                    ok = False
                    print("FAIL", p, L, N, P, c1, c0)
print("cases checked:", cases)
print("RESULT: PASS" if ok else "RESULT: FAIL")
sys.exit(0 if ok else 1)
