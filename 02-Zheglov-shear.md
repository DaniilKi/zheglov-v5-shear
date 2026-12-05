# The first coefficient after Zheglov's shear

**Daniil Kiselev**

**Abstract.** We examine the comparison of sheared coefficients in §6.2 of Alexander Zheglov's *The Conjecture of Dixmier for the first Weyl algebra is true* (v5, 19 January 2026). Normal ordering adds a term to each scalar in Step 4. A residue identity for polynomial Weyl partners then removes the dependence on the shear parameter used in Step 7. The objection concerns that inference. We work in characteristic zero with \([\partial,x]=1\). [Version examined](https://arxiv.org/abs/2410.06959v5).

## What changes in v5

In §6.2, Step 4, immediately before (6.8), the two scalars in the sheared components are treated as independent of the integer \(N\). Step 7 uses the resulting \(N\)-dependence for its final contradiction. [Zheglov v5, §6.2](https://arxiv.org/html/2410.06959v5#S6.SS2)

Write \(p=dn,\ L=ln\) for the first corner. In normal order (all \(x\)'s on the left), let \(a\) be the coefficient at \((p-1,L-1)\) before shearing. Under \(x\mapsto x+\partial^N\), the one-\(x\) terms of \((x+\partial^N)^p\partial^L\) contribute \(p x\partial^{(p-1)N+L}\) and \(N\binom p2\partial^{(p-1)N+L-1}\). The second term counts how many \(\partial^N\) factors must pass the chosen \(x\). Already \((x+\partial^N)^2=x^2+2x\partial^N+\partial^{2N}+N\partial^{N-1}\). For fixed bounded support and sufficiently large \(N\), the other scalar contribution at this degree is the unsheared \(a\). Thus the scalar beside \(p\Gamma_1\) is \(a_N=a+N\binom p2\), with \(\Gamma_1=x\partial\).

For the second operator **in Step 4**, \(F_I(P_n,Q_n)\), divide by its leading scalar \(\epsilon_I\) and write \(u=\widetilde M_{I-1}+1\). The same calculation gives \(b_N=b+N\binom u2\). This \(b\) belongs to the derived operator, which need not be a unit-commutator partner.

Set \(H=pN+L,\ \delta=1-L/p,\ E=uH/p+\delta\). Keeping the paper's other displayed terms, the scalar in Step 7, divided by \(\epsilon_I\) and modulo constants independent of \(N\), becomes

\[
-pE^2/(2H)+(p/2-a_N/H)E+b_N+(p-L)/(2H)
= C+\delta(pL/2-a)/H .
\]

Here the first two terms are the quadratic and linear Schur corrections in Step 4. The last summand on the left comes from the Step 7 average. Direct symbolic differentiation of the difference gives zero. The following argument forces the numerator to vanish for a polynomial pair.

## A residue condition for any polynomial partner

Let \(D=d/dt\) and \(P=fD^p+gD^{p-1}+\cdots,\ Q\in K[t][D]\), where \(p>0,\ f\ne0\) and \([P,Q]=1\). At every finite point over an algebraic closure,
\[
\operatorname{res}\big((g/f-(p/2)f'/f)\,dt\big)=0 .
\]

**Proof.** Work with formal pseudodifferential operators over \(K(t)\), normal ordered with coefficients on the left. At a finite point let \(T\) take the ordinary residue of the coefficient of \(D^{-1}\). This kills commutators. Indeed, for \(hD^i,kD^j\) the contributing derivative order is \(m=i+j+1\ge0\). Integration by parts under the residue and \(\binom{i}{m}=(-1)^m\binom{j}{m}\) equate the two product traces. At a fixed order only finitely many terms contribute.

For integers \(s\ge0\) write \(R_s=f^{-s}P^sD^{-ps}=\sum_{j\ge0}b_j(s)D^{-j}\). Here \(b_0=1\) and each \(b_j\) is a polynomial in \(s\) over \(K(t)\). Indeed, writing \(P=\sum_i f_iD^{p-i}\), multiplication on the right by \(P\) gives
\[
b_j(s+1)=\sum_{h+i+k=j} b_h(s)\binom{ps-h}{k} f_i^{(k)}/f .
\]
Subtract \(b_j(s)\) and sum the lower-index polynomials, with \(b_j(0)=0\) for \(j>0\). In particular \(b_1(s)=s g/f+\binom{s}{2}p f'/f\).

Put \(U_s=f^{-s}P f^s,\ V_s=D^{ps}P D^{-ps}\). The exact intertwining identity \(U_sR_s=R_sV_s\) follows from \(PP^s=P^sP\). Its coefficients are polynomial identities in \(s\). The operator \(U_s\) replaces \(D\) in \(P\) by \(D+s f'/f\), so \(U'_0\) is differential. The binomial expansion of \(V_s\) uses only derivatives of the polynomial coefficients of \(P\), so \(V'_0\) has polynomial coefficients in \(t\), including at negative orders. Primes with subscript zero here mean differentiation in \(s\) at zero.

With \(B=R'_0\), differentiation gives \([P,B]=V'_0-U'_0\). Therefore
\[
0=T([P,QB])=T(B)+T(QV'_0)-T(QU'_0)=T(B).
\]
The middle product has polynomial coefficients and the last product is differential. The \(D^{-1}\) coefficient of \(B\) is \(b'_1(0)=g/f-(p/2)f'/f\), proving the assertion.

## Application to the original polynomial pair

Use \(t=\partial,\ D=-x\). For the normalized pure face \(P_n=x^pt^L+x^{p-1}A(t)+\cdots\), multiply by \((-1)^p\) and rescale the true Weyl partner to keep unit bracket. Moving \(D\) to the right gives \(f=t^L,\ g=pL t^{L-1}-A(t)\). The residue at zero is \(pL/2-a\), where \(a=[t^{L-1}]A\). Thus **every polynomial partner forces \(a=pL/2\)**. The same argument applies to the other original generator after reversing the bracket sign. In contrast, after inverting \(t\), the shift \(x\mapsto x+\lambda/t\) changes \(a\) by \(p\lambda\) while preserving the bracket. Polynomiality is essential to the trace argument.

Consequently the corrected Step 7 scalar is constant in \(N\) under the other displayed formulas. This identifies a gap in that final contradiction. The rank-one theorem, possible repairs at later coefficients, and priority for the residue criterion are separate questions.
