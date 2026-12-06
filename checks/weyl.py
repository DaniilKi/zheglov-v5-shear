"""Own minimal Weyl algebra A1 = Q<x,d>, [d,x]=1, elements {(i,j): Fraction} = sum c x^i d^j (x on the left)."""
from fractions import Fraction
from math import comb, factorial
def mul(A, B):
    out = {}
    for (a, b), ca in A.items():
        for (c, e), cb in B.items():
            for k in range(0, min(b, c) + 1):
                key = (a+c-k, b+e-k)
                out[key] = out.get(key, 0) + ca*cb*comb(b, k)*(factorial(c)//factorial(c-k))
    return {k: v for k, v in out.items() if v != 0}
def add(A, B, s=1):
    out = dict(A)
    for k, v in B.items():
        out[k] = out.get(k, 0) + s*v
    return {k: v for k, v in out.items() if v != 0}
def scal(A, c):
    return {k: v*c for k, v in A.items() if v*c != 0}
ONE = {(0, 0): Fraction(1)}
X = {(1, 0): Fraction(1)}
D = {(0, 1): Fraction(1)}
def power(A, n):
    r = ONE
    for _ in range(n):
        r = mul(r, A)
    return r
def comm(A, B):
    return add(mul(A, B), mul(B, A), -1)
def apply_hom(img_x, img_d, A):
    """algebra endomorphism x -> img_x, d -> img_d applied to A"""
    out = {}
    for (i, j), c in A.items():
        out = add(out, scal(mul(power(img_x, i), power(img_d, j)), c))
    return out
