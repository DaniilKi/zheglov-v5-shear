"""02: compare the note's reading of Zheglov (v5, p.72, display (6.8)) with the paper's own A, B, C.
Zheglov's notation: p = d n, L = l n (so M = pN+L = n(dN+l)), u = Mt+1 with Mt = M~_{I-1}, a, b the unsheared scalars.
Paper (6.8), after S-bar conjugation, with gamma_2 = -d/(2(Nd+l)), gamma_1 = -a/(ln+Ndn) + dn/2:
   epsilon_I( -(d-l)/(dN+l) Gamma_1 + (sigma(u)-u) + A N^2/(Nd+l) + B N/(Nd+l) + C/(Nd+l) + b ),
   A = d u (dn-u)/2,  B = (1/2)(-2u(a + l Mt n)/n + d^2 n + d(2 Mt (ln-1) + ln - 2)),
   C = -(d + l Mt)(2a + n(d(-l)n + d + l Mt))/(2 d n).
Note's constant part before the shear correction:  -p E^2/(2H) + (p/2 - a/H) E + b,  E = uH/p + delta, delta = 1 - L/p.
Test 1: the note's expression equals the paper's A,B,C expression (identically in N, with a,b,d,l,n,Mt free)?
Test 2: the Gamma_1 coefficient 2 E gamma_2 + u equals -(d-l)/(dN+l) ... as in (6.8).
Exact rational-function algebra (SymPy)."""
import sympy as sp, sys
N, d, l, n, Mt, a, b = sp.symbols('N d l n Mt a b')
p = d*n; L = l*n; u = Mt + 1
H = p*N + L
delta = 1 - L/p
E = u*H/p + delta
note = -p*E**2/(2*H) + (p/2 - a/H)*E + b
A = d*u*(d*n - u)/2
B = sp.Rational(1, 2)*(-2*u*(a + l*Mt*n)/n + d**2*n + d*(2*Mt*(l*n - 1) + l*n - 2))
C = -(d + l*Mt)*(2*a + n*(d*(-l)*n + d + l*Mt))/(2*d*n)
paper = A*N**2/(N*d + l) + B*N/(N*d + l) + C/(N*d + l) + b
diff = sp.simplify(sp.together(note - paper))
print("note minus paper (6.8) scalar part =", diff)
ok = sp.simplify(sp.diff(diff, N)) == 0
print("N-derivative of the difference is zero:", ok)
# Gamma_1 coefficient
g2 = -d/(2*(N*d + l)); g1 = -a/(L + N*d*n) + d*n/2
E_ = N*u + Mt*l/d + 1            # = N(Mt+1) + Mt l2/d2 + 1 as in (6.8)
print("E equals N(Mt+1)+Mt*l/d+1:", sp.simplify(E - E_) == 0)
G = sp.simplify(2*E_*g2 + u)
print("Gamma_1 coefficient 2 E gamma_2 + (Mt+1) =", sp.factor(G), "; paper: -(d-l)/(dN+l)")
ok = ok and sp.simplify(G + (d - l)/(d*N + l)) == 0
print("RESULT: PASS" if ok else "RESULT: FAIL")
sys.exit(0 if ok else 1)
