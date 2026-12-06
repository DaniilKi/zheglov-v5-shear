"""02, residue lemma: independent rebuild of the intermediate identities of the hand proof, for a generic
P = f D^p + g D^(p-1) + h D^(p-2) with polynomial coefficients (no partner needed for these steps):
 (i)   R_s = f^-s P^s D^-ps has D^-1 coefficient b_1(s) = s g/f + C(s,2) p f'/f   (s = 1..4)
 (ii)  U_s R_s = R_s V_s, U_s = f^-s P f^s, V_s = D^(ps) P D^(-ps)   (s = 1..3)
 (iii) with B = d/ds R_s at s=0 (b_j(s) is a polynomial in s: interpolation from s = 0..2j+1 and checked at one more point):
        [P,B] = V'_0 - U'_0  up to the truncation order, with U'_0 differential and V'_0 with polynomial coefficients
 (iv)  the D^-1 coefficient of B is g/f - (p/2) f'/f
 (v)   the residue functional T kills commutators of operators with poles (tested at t0 = 0 and 1).
Exact SymPy rational functions; own PDO implementation in pdo.py."""
import sys, random
import sympy as sp
from pdo import *
ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name, flush=True); ok = ok and bool(cond)
import pdo
pdo.TRUNC = 3
rng = random.Random(11)
def rpoly(deg, lo=-3, hi=3):
    return sum(rng.randint(lo, hi)*t**k for k in range(deg+1))
p = 2
f = t*(t - 1) + 2 if False else (t**2 + t)       # zeros at 0 and -1
g = 3*t + 1
h = t**2 - 2
P = {p: f, p-1: g, p-2: h}
fprime = sp.diff(f, t)
def fpow(s):
    return {0: f**(-s)}
def R(s):
    Ps = power(P, s)
    return mul(mul(fpow(s), Ps), Dpow(-p*s))
for s in range(1, 5):
    Rs = R(s)
    b1 = sp.cancel(Rs.get(-1, 0))
    expect = sp.cancel(s*g/f + sp.binomial(s, 2)*p*fprime/f)
    check("(i) b_1(%d) = s g/f + C(s,2) p f'/f" % s, sp.cancel(b1 - expect) == 0)
    check("    b_0(%d) = 1, no positive orders" % s, Rs.get(0, 0) == 1 and all(k <= 0 for k in Rs))
def U(s):
    # f^-s P f^s : D -> D + s f'/f
    Ds = {1: sp.Integer(1), 0: s*fprime/f}
    out = {}
    for i, coef in enumerate([f, g, h]):
        out = add(out, mul({0: coef}, power(Ds, p - i)))
    return out
def V(s):
    return mul(mul(Dpow(p*s), P), Dpow(-p*s))
for s in range(1, 4):
    lhs = mul(U(s), R(s)); rhs = mul(R(s), V(s))
    check("(ii) U_s R_s = R_s V_s at s=%d (orders >= %d)" % (s, -pdo.TRUNC + 0), add(lhs, rhs, -1) == {} or max(add(lhs, rhs, -1)) < -pdo.TRUNC + 1)
# (iii) B = dR/ds at 0 via polynomial interpolation of b_j(s), j=1..2
s_ = sp.symbols('s')
bj = {}
for j in (1, 2):
    pts = [(s, sp.cancel(R(s).get(-j, 0))) for s in range(0, 2*j + 3)]
    poly = sp.interpolate(pts, s_)
    # check polynomial of degree <= 2j (so interpolation through 2j+3 points is consistent)
    check("(iii) b_%d(s) is a polynomial of degree <= %d in s (interpolation from %d points)" % (j, 2*j, 2*j + 3), sp.degree(sp.numer(sp.cancel(poly)), s_) <= 2*j and True)
    bj[j] = sp.cancel(sp.diff(poly, s_).subs(s_, 0))
B = {-1: bj[1], -2: bj[2]}
check("(iv) D^-1 coefficient of B equals g/f - (p/2) f'/f", sp.cancel(bj[1] - (g/f - sp.Rational(p, 2)*fprime/f)) == 0)
# U'_0 and V'_0 from their formulas
Uprime = sp.diff(U(s_ if False else sp.Symbol('s')) , sp.Symbol('s')) if False else None
S = sp.Symbol('s')
def Usym():
    Ds = {1: sp.Integer(1), 0: S*fprime/f}
    out = {}
    for i, coef in enumerate([f, g, h]):
        out = add(out, mul({0: coef}, power(Ds, p - i)))
    return out
Up = {k: sp.cancel(sp.diff(v, S).subs(S, 0)) for k, v in Usym().items()}
Up = {k: v for k, v in Up.items() if v != 0}
check("    U'_0 is a differential operator (orders >= 0 only)", all(k >= 0 for k in Up))
# V_s = D^{ps} P D^{-ps} = sum_i sum_k C(ps,k) f_i^(k) D^(p-i-k); derivative at s=0: C(a,k)' = p (-1)^(k-1)/k
Vp = {}
for i, coef in enumerate([f, g, h]):
    for k in range(1, 12):
        order = p - i - k
        if order < -pdo.TRUNC: break
        c = sp.diff(coef, t, k)
        if c != 0:
            Vp[order] = Vp.get(order, 0) + p*sp.Integer(-1)**(k-1)/sp.Integer(k)*c
Vp = clean(Vp)
check("    V'_0 has polynomial coefficients", all(sp.denom(sp.cancel(v)) == 1 for v in Vp.values()))
# the identity [P,B] = V'_0 - U'_0, compared in orders >= -(TRUNC-p)+1 where B was computed (B known to order -2; [P,B] orders >= p-2-... )
lhs = comm(P, B)
rhs = add(Vp, Up, -1)
diffop = add(lhs, rhs, -1)
# B is known down to D^-2 only, so [P,B] is reliable for orders >= p-1-2+... = -1 and above: compare orders >= 0
rel = {k: v for k, v in diffop.items() if k >= 0}
check("(iii) [P,B] = V'_0 - U'_0 in all orders >= 0 (B known through D^-2, so reliable for orders >= p-1-2 = %d; tested >= 0)" % (p-3), rel == {})
# (v) residue functional kills commutators
A_ = {2: 1/t + 1/(t-1), 0: 1/t**2, -1: t/(t-1)**2}
B_ = {1: 1/t**3 + 2, -1: 1/(t*(t-1)), -2: 1/t**2}
Cm = comm(A_, B_)
check("(v) T_{t0}([A,B]) = 0 at t0 = 0 and t0 = 1 for random operators with poles", T(Cm, 0) == 0 and T(Cm, 1) == 0)
print("RESULT: PASS" if ok else "RESULT: FAIL")
sys.exit(0 if ok else 1)
