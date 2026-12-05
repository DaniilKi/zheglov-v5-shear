"""Check the scalar calculation in the proposed correction to section 6.2."""
import sympy as sp


N, p, L, u, a, b = sp.symbols("N p L u a b")
H = p * N + L
delta = 1 - L / p
E = u * H / p + delta
sheared_a = a + N * p * (p - 1) / 2
sheared_b = b + N * u * (u - 1) / 2
scalar = (
    -p * E**2 / (2 * H)
    + (p / 2 - sheared_a / H) * E
    + sheared_b
    + (p - L) / (2 * H)
)
varying_term = delta * (p * L / 2 - a) / H
assert sp.cancel(sp.diff(scalar - varying_term, N)) == 0
assert sp.cancel(sp.diff(scalar.subs(a, p * L / 2), N)) == 0
print("Verified the varying term and its cancellation under the residue condition.")
