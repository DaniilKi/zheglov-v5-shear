"""Own minimal ring of formal pseudodifferential operators sum_k a_k(t) D^k (coefficients on the left,
a_k in Q(t), D = d/dt), truncated below order -TRUNC.  Product: (a D^i)(b D^j) = sum_{m>=0} C(i,m) a b^(m) D^(i+j-m),
C(i,m) = i (i-1) ... (i-m+1)/m!  (generalised binomial, i any integer)."""
import sympy as sp
t = sp.symbols('t')
TRUNC = 6
def gbinom(i, m):
    r = sp.Integer(1)
    for k in range(m):
        r *= (i - k)
    return r / sp.factorial(m)
def clean(A):
    return {k: sp.cancel(v) for k, v in A.items() if k >= -TRUNC and sp.cancel(v) != 0}
def add(A, B, s=1):
    out = dict(A)
    for k, v in B.items():
        out[k] = out.get(k, 0) + s*v
    return clean(out)
def scal(A, c):
    return clean({k: c*v for k, v in A.items()})
def mul(A, B):
    out = {}
    for i, a in A.items():
        for j, b in B.items():
            bm = b
            m = 0
            while i + j - m >= -TRUNC:
                c = gbinom(i, m)
                if c != 0:
                    out[i+j-m] = out.get(i+j-m, 0) + c*a*bm
                m += 1
                bm = sp.diff(bm, t)
                if bm == 0 and not (i < 0):   # for i>=0 the binomial vanishes beyond i; for i<0 b^(m) may be 0 too
                    break
                if bm == 0:
                    break
    return clean(out)
def comm(A, B):
    return add(mul(A, B), mul(B, A), -1)
ONE = {0: sp.Integer(1)}
def power(A, n):
    r = ONE
    for _ in range(n):
        r = mul(r, A)
    return r
def Dpow(k):
    return {k: sp.Integer(1)}
def coeff_mult(h):
    return {0: h}
def T(A, t0):
    """residue at t = t0 of the coefficient of D^-1"""
    c = A.get(-1, 0)
    return sp.residue(c, t, t0) if c != 0 else sp.Integer(0)
