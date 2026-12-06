import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Paper 02, the Step 7 scalar after the normal-ordering correction

Trust boundary.  This file proves one identity between rational functions over a field of
characteristic zero.  It models exactly the displayed scalar of the note
("What changes in v5"), assembled from Zheglov's displayed formulas of Section 6.2
(Step 4, display (6.8), and the last line of Step 7, v5, pp. 72 and 75):

* `p = dn`, `L = ln` (the first corner), `H = pN + L`, `δ = 1 - L/p`, `u = M̃_{I-1}+1`,
  `E = uH/p + δ` (the exponent of the symbol of Q_{N,I}),
* `a`, `b` are the unsheared scalars; the normal-ordering correction restored in the note is
  `aN = a + N·C(p,2)` and `bN = b + N·C(u,2)`.

NOT modelled here: where the formulas come from (the Schur conjugation, Lemma 6.4, the
averaging in Step 7); they are taken as displayed.  The corrections `aN`, `bN` themselves are
proved in `WeylShear.lean`; the fact `a = pL/2` is the residue lemma (hand proof, not in Lean).
-/

namespace ShearScalar

variable {K : Type*} [Field K]

/-- The corrected Step 7 scalar, divided by `ε_I`, modulo the constants independent of `N`
that were dropped in the note. -/
def scalar (p L u a b N : K) : K :=
  let H := p * N + L
  let d := 1 - L / p
  let E := u * H / p + d
  let aN := a + N * (p * (p - 1) / 2)
  let bN := b + N * (u * (u - 1) / 2)
  (-p * E ^ 2 / (2 * H) + (p / 2 - aN / H) * E) + bN + (p - L) / (2 * H)

/-- The part independent of `N`. -/
def const (p L u a b : K) : K :=
  (L * p * u - L * u ^ 2 + 2 * L * u - L - 2 * a * u + 2 * b * p - 2 * p * u + p) / (2 * p)

/-- The note's identity: the corrected scalar is `C + δ (pL/2 - a)/H`. -/
theorem scalar_eq [CharZero K] (p L u a b N : K) (hp : p ≠ 0) (hH : p * N + L ≠ 0) :
    scalar p L u a b N = const p L u a b + (1 - L / p) * (p * L / 2 - a) / (p * N + L) := by
  unfold scalar const
  field_simp
  ring

/-- If `a = pL/2` (the residue condition) the scalar does not depend on `N`. -/
theorem scalar_const_of_residue [CharZero K] (p L u b N : K) (hp : p ≠ 0) (hH : p * N + L ≠ 0) :
    scalar p L u (p * L / 2) b N = const p L u (p * L / 2) b := by
  rw [scalar_eq p L u _ b N hp hH]
  ring

/-- Conversely, if `L ≠ p` and `a ≠ pL/2`, two shears `N ≠ N'` with `pN+L, pN'+L ≠ 0`
give different scalars, so the printed contradiction would exist. -/
theorem scalar_varies [CharZero K] (p L u a b N N' : K) (hp : p ≠ 0) (hL : L ≠ p)
    (ha : a ≠ p * L / 2) (hN : N ≠ N') (hH : p * N + L ≠ 0) (hH' : p * N' + L ≠ 0) :
    scalar p L u a b N ≠ scalar p L u a b N' := by
  rw [scalar_eq p L u a b N hp hH, scalar_eq p L u a b N' hp hH']
  intro h
  have h1 : (1 - L / p) * (p * L / 2 - a) / (p * N + L) =
      (1 - L / p) * (p * L / 2 - a) / (p * N' + L) := add_left_cancel h
  have hδ : (1 - L / p) ≠ 0 := by
    intro h0
    apply hL
    have h1' : L / p = 1 := by linear_combination -h0
    exact (div_eq_one_iff_eq hp).mp h1'
  have hnum : (1 - L / p) * (p * L / 2 - a) ≠ 0 :=
    mul_ne_zero hδ (fun h0 => ha (by linear_combination -h0))
  rw [div_eq_div_iff hH hH'] at h1
  have : (1 - L / p) * (p * L / 2 - a) * (p * N' + L - (p * N + L)) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp this with h2 | h2
  · exact hnum h2
  · apply hN
    have h3 : p * (N' - N) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hp
    · linear_combination -h4

end ShearScalar

#print axioms ShearScalar.scalar_eq
#print axioms ShearScalar.scalar_const_of_residue
#print axioms ShearScalar.scalar_varies
