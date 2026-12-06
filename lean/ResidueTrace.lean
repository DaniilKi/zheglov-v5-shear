import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Paper 02, Section 4: the coefficient identity behind "the residue trace kills commutators"

In the residue lemma the functional `T` takes the residue of the coefficient of `D⁻¹` of a formal
pseudodifferential operator `Σ hᵢ Dⁱ` (coefficients on the left).  For the monomials `s^a Dⁱ` and `s^b Dʲ`
(`s` the local coordinate at a finite point, `a, b, i, j ∈ ℤ`) the product is
`s^a Dⁱ · s^b Dʲ = Σ_m C(i,m) · fall(b,m) · s^(a+b-m) D^(i+j-m)`, where `fall(n,m) = n(n-1)⋯(n-m+1)` and
`C(i,m) = fall(i,m)/m!`.  The coefficient of `D⁻¹` has `m = i+j+1`, and its residue is nonzero only if
`a+b-m = -1`, i.e. `a+b = i+j`.  Hence `T(s^a Dⁱ · s^b Dʲ) = fall(i,m) fall(b,m)/m!` and
`T(s^b Dʲ · s^a Dⁱ) = fall(j,m) fall(a,m)/m!` with the same `m = a+b+1 = i+j+1 ≥ 0`.
The paper's step "integration by parts under the residue and `C(i,m) = (-1)^m C(j,m)`" is exactly the identity

  `fall(i,m) · fall(b,m) = fall(j,m) · fall(a,m)`   (`trace_comm` below),

proved here from the reflection `fall(n,m) = (-1)^m fall(m-1-n, m)` (`fall_reflect`).

Modelled: this integer identity only (the combinatorial core of "T kills commutators" on pairs of monomials).
Not modelled: pseudodifferential operators, the product formula, the residue, bilinear extension to sums of
monomials, and the rest of the residue lemma (`B = R'₀`, the intertwining identity, ...), which remain hand
proofs checked by exact Python (`c02_residue_proof_steps.py`).
-/

namespace ResidueTrace

open Finset

/-- falling factorial `n (n-1) ⋯ (n-m+1)` of an integer `n`. -/
def fall (n : ℤ) (m : ℕ) : ℤ := ∏ r ∈ range m, (n - (r : ℤ))

/-- reflection: `fall(n,m) = (-1)^m fall(m-1-n, m)`. -/
theorem fall_reflect (n : ℤ) (m : ℕ) : fall n m = (-1) ^ m * fall ((m : ℤ) - 1 - n) m := by
  unfold fall
  have h1 : ∏ r ∈ range m, (n - (r : ℤ)) = ∏ r ∈ range m, (n - ((m - 1 - r : ℕ) : ℤ)) := by
    rw [← Finset.prod_range_reflect (fun r : ℕ => n - (r : ℤ)) m]
  have h2 : ∏ r ∈ range m, (n - ((m - 1 - r : ℕ) : ℤ)) =
      ∏ r ∈ range m, ((-1 : ℤ) * (((m : ℤ) - 1 - n) - (r : ℤ))) := by
    apply Finset.prod_congr rfl
    intro r hr
    have hr' : r < m := Finset.mem_range.mp hr
    have : ((m - 1 - r : ℕ) : ℤ) = (m : ℤ) - 1 - r := by omega
    rw [this]; ring
  rw [h1, h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- the identity behind `T([s^a Dⁱ, s^b Dʲ]) = 0`: with `m = a+b+1 = i+j+1 ≥ 0`. -/
theorem trace_comm (a b i j : ℤ) (hij : a + b = i + j) (m : ℕ) (hm : (m : ℤ) = a + b + 1) :
    fall i m * fall b m = fall j m * fall a m := by
  have e1 : fall i m = (-1) ^ m * fall j m := by
    rw [fall_reflect i m]; congr 2; omega
  have e2 : fall b m = (-1) ^ m * fall a m := by
    rw [fall_reflect b m]; congr 2; omega
  rw [e1, e2]
  have : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  calc (-1 : ℤ) ^ m * fall j m * ((-1) ^ m * fall a m)
      = ((-1 : ℤ) ^ m * (-1) ^ m) * (fall j m * fall a m) := by ring
    _ = fall j m * fall a m := by rw [this, one_mul]

end ResidueTrace

#print axioms ResidueTrace.fall_reflect
#print axioms ResidueTrace.trace_comm
