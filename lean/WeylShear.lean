import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Paper 02: the coefficients of a sheared Weyl-algebra element

Paper statement (02, "What changes in v5"): let `P = Σ c_{ij} x^i ∂^j` have support in the
rectangle `[0,p] × [0,L]` and shear `x ↦ x + ∂^N` (with `[∂,x] = 1`).  For `N > L`:
* the coefficient of `x ∂^{(p-1)N+L}` in `P(x+∂^N, ∂)` is `p · c_{pL}`;
* the coefficient of `∂^{(p-1)N+L-1}` is `c_{p-1,L-1} + N · C(p,2) · c_{pL}`
  (the "normal-ordering correction" `a_N = a + N C(p,2)`).

Model.  An element of the Weyl algebra is recorded by its normally ordered coefficients:
`f m e` = coefficient of `x^m ∂^e` (the exponent `e` is an integer, `≥ 0` on the support).
`Lm N f` is the coefficient function of `(x + ∂^N) · (Σ f_{m,e} x^m ∂^e)`, computed from the
Leibniz rule `∂^N x^m = Σ_k C(N,k) m(m-1)...(m-k+1) x^{m-k} ∂^{N-k}`.  Then
`(x+∂^N)^i ∂^j` has coefficient function `M N j i = (Lm N)^i (δ_{(0,j)})`.

Trust boundary.  NOT proved here: that `Lm` is left multiplication in the Weyl algebra (the
Leibniz rule and uniqueness of the normal ordering, i.e. the PBW basis).  The Python script
`checks/c02_normal_order.py` checks the same product rule against the action on polynomials and
tests both coefficient formulas on 240 random operators.  Proved: everything after that, for all
`p, L, N, c` with `N > L`.
-/

namespace WeylShear

open Finset

/-- Normally ordered coefficient function: `f m e` is the coefficient of `x^m ∂^e`. -/
abbrev Elt := ℕ → ℤ → ℤ

/-- Multiplication by `x` on the left: `x · x^{m-1} ∂^e = x^m ∂^e`. -/
def shx (f : Elt) : Elt := fun m e => if m = 0 then 0 else f (m - 1) e

/-- Left multiplication by `x + ∂^N`. -/
def Lm (N : ℕ) (f : Elt) : Elt := fun m e =>
  shx f m e +
  ∑ k ∈ range (N + 1), ((N.choose k : ℕ) : ℤ) * (((m + k).descFactorial k : ℕ) : ℤ) *
    f (m + k) (e - N + k)

/-- Coefficient function of `(x+∂^N)^i ∂^j`. -/
def M (N j : ℕ) : ℕ → Elt
  | 0 => fun m e => if m = 0 ∧ e = (j : ℤ) then 1 else 0
  | i + 1 => Lm N (M N j i)

/-- The support (and a congruence) of the coefficients of `(x+∂^N)^i ∂^j`. -/
def InSupp (N j i m : ℕ) (e : ℤ) : Prop :=
  m ≤ i ∧ 0 ≤ (i : ℤ) * N + j - N * m - e ∧ ((N : ℤ) + 1) ∣ ((i : ℤ) * N + j - N * m - e)

theorem supp (N j : ℕ) : ∀ i m e, M N j i m e ≠ 0 → InSupp N j i m e := by
  intro i
  induction i with
  | zero =>
    intro m e h
    by_cases hc : m = 0 ∧ e = (j : ℤ)
    · obtain ⟨rfl, rfl⟩ := hc
      simp [InSupp]
    · simp [M, hc] at h
  | succ i ih =>
    intro m e h
    simp only [M, Lm] at h
    have h' : shx (M N j i) m e ≠ 0 ∨
        (∑ k ∈ range (N + 1), ((N.choose k : ℕ) : ℤ) * (((m + k).descFactorial k : ℕ) : ℤ) *
          M N j i (m + k) (e - N + k)) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact h (by rw [hcon.1, hcon.2]; ring)
    rcases h' with h1 | h2
    · by_cases hm0 : m = 0
      · exact absurd (by simp [shx, hm0]) h1
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have h1' : M N j i m' e ≠ 0 := by simpa [shx] using h1
        obtain ⟨hm, h0, hd⟩ := ih m' e h1'
        have eq : (((i + 1 : ℕ) : ℤ)) * N + j - N * ((m' + 1 : ℕ) : ℤ) - e
            = (i : ℤ) * N + j - N * m' - e := by push_cast; ring
        refine ⟨by omega, ?_, ?_⟩ <;> rw [eq] <;> assumption
    · obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have hf : M N j i (m + k) (e - N + k) ≠ 0 := right_ne_zero_of_mul hne
      obtain ⟨hm, h0, ⟨c, hc⟩⟩ := ih (m + k) (e - N + k) hf
      have eq : (((i + 1 : ℕ) : ℤ)) * N + j - N * (m : ℤ) - e
          = ((i : ℤ) * N + j - N * ((m + k : ℕ) : ℤ) - (e - N + k)) + ((N : ℤ) + 1) * k := by
        push_cast; ring
      refine ⟨by omega, ?_, ?_⟩
      · rw [eq]
        have : (0 : ℤ) ≤ ((N : ℤ) + 1) * k := by positivity
        linarith
      · rw [eq, hc]; exact ⟨c + k, by ring⟩

theorem M_eq_zero (N j i m : ℕ) (e : ℤ) (h : ¬ InSupp N j i m e) : M N j i m e = 0 := by
  by_contra hne
  exact h (supp N j i m e hne)

/-- Vanishing criterion: a monomial whose "defect" is negative does not occur. -/
theorem M_zero_of_neg (N j i m : ℕ) (e : ℤ) (h : (i : ℤ) * N + j - N * m - e < 0) :
    M N j i m e = 0 :=
  M_eq_zero N j i m e (fun hs => absurd hs.2.1 (not_le.mpr h))

/-- The sum in `Lm` collapses to the term `k = 0` when all others vanish. -/
theorem Lm_k0 (N : ℕ) (f : Elt) (m : ℕ) (e : ℤ)
    (hz : ∀ k ∈ range (N + 1), k ≠ 0 → f (m + k) (e - N + k) = 0) :
    Lm N f m e = shx f m e + f m (e - N) := by
  unfold Lm
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    rw [hz k hk hk0]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h

/-- The sum in `Lm` collapses to the terms `k = 0, 1` when all others vanish (`N ≥ 1`). -/
theorem Lm_k01 (N : ℕ) (hN : 1 ≤ N) (f : Elt) (m : ℕ) (e : ℤ)
    (hz : ∀ k ∈ range (N + 1), 2 ≤ k → f (m + k) (e - N + k) = 0) :
    Lm N f m e = shx f m e + f m (e - N)
      + (N : ℤ) * ((m + 1 : ℕ) : ℤ) * f (m + 1) (e - N + 1) := by
  unfold Lm
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (N + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hsub, Finset.sum_pair (by norm_num)]
  · simp [Nat.descFactorial_one]
    ring
  · intro k hk hk01
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk01
    rw [hz k hk (by omega)]; ring


/-- Initial data: `M N j 0` is the indicator of the monomial `∂^j`. -/
theorem M_zero_def (N j m : ℕ) (e : ℤ) :
    M N j 0 m e = if m = 0 ∧ e = (j : ℤ) then 1 else 0 := rfl

theorem M_succ_def (N j i : ℕ) : M N j (i + 1) = Lm N (M N j i) := rfl

/-- The pure-derivative term `∂^{iN+j}` has coefficient `1`. -/
theorem g_val (N j : ℕ) : ∀ i : ℕ, M N j i 0 ((i : ℤ) * N + j) = 1 := by
  intro i
  induction i with
  | zero => simp [M_zero_def]
  | succ i ih =>
    rw [M_succ_def, Lm_k0]
    · have h1 : (((i + 1 : ℕ) : ℤ) * N + j - N) = (i : ℤ) * N + j := by push_cast; ring
      simp only [shx, ite_true, zero_add]
      rw [h1, ih]
    · intro k hk hk0
      apply M_zero_of_neg
      have hk' : (1 : ℤ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℤ) ≤ N) (Nat.cast_nonneg k : (0 : ℤ) ≤ k)]

/-- Coefficient of `x ∂^{iN+j}` in `(x+∂^N)^{i+1} ∂^j` is `i+1`. -/
theorem b_val (N j : ℕ) : ∀ i : ℕ, M N j (i + 1) 1 ((i : ℤ) * N + j) = (i : ℤ) + 1 := by
  intro i
  induction i with
  | zero =>
    rw [M_succ_def, Lm_k0]
    · simp [shx, M_zero_def]
    · intro k hk hk0
      simp [M_zero_def]
  | succ i ih =>
    rw [M_succ_def, Lm_k0]
    · have h1 : (((i + 1 : ℕ) : ℤ) * N + j - N) = (i : ℤ) * N + j := by push_cast; ring
      have h2 := g_val N j (i + 1)
      simp only [shx, one_ne_zero, ite_false, Nat.add_one_sub_one]
      rw [h1, ih, h2]; push_cast; ring
    · intro k hk hk0
      apply M_zero_of_neg
      have hk' : (1 : ℤ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℤ) ≤ N) (Nat.cast_nonneg k : (0 : ℤ) ≤ k)]

/-- Coefficient of `∂^{iN+j-1}` in `(x+∂^N)^{i+1} ∂^j` is `N · C(i+1,2)` (`N ≥ 1`). -/
theorem a_val (N j : ℕ) (hN : 1 ≤ N) :
    ∀ i : ℕ, M N j (i + 1) 0 ((i : ℤ) * N + j - 1) = (N : ℤ) * ((i + 1).choose 2 : ℕ) := by
  intro i
  induction i with
  | zero =>
    rw [M_succ_def, Lm_k0]
    · simp [shx, M_zero_def]
      omega
    · intro k hk hk0
      simp [M_zero_def, hk0]
  | succ i ih =>
    rw [M_succ_def, Lm_k01 N hN]
    · have h1 : (((i + 1 : ℕ) : ℤ) * N + j - 1 - N) = (i : ℤ) * N + j - 1 := by push_cast; ring
      have h2 : (i : ℤ) * N + j - 1 + 1 = (i : ℤ) * N + j := by ring
      have h3 := b_val N j i
      simp only [shx, ite_true, zero_add]
      rw [h1, h2, ih, h3]
      have h4 : (i + 1 + 1).choose 2 = (i + 1).choose 2 + (i + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      rw [h4]; push_cast; ring
    · intro k hk hk2
      apply M_zero_of_neg
      have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk2
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℤ) ≤ N) (Nat.cast_nonneg k : (0 : ℤ) ≤ k)]

/-- The coefficient function of `P(x+∂^N, ∂) = Σ_{i ≤ p, j ≤ L} c i j (x+∂^N)^i ∂^j`. -/
def shear (N p L : ℕ) (c : ℕ → ℕ → ℤ) : Elt := fun m e =>
  ∑ i ∈ range (p + 1), ∑ j ∈ range (L + 1), c i j * M N j i m e

/-- Vanishing at the `x`-target. -/
theorem v1 (N p' L i j : ℕ) (hN : 1 ≤ N) (hi : i ≤ p' + 1) (hj : j ≤ L) (hne : ¬ (i = p' + 1 ∧ j = L)) :
    M N j i 1 ((p' : ℤ) * N + L) = 0 := by
  apply M_zero_of_neg
  by_cases h : i = p' + 1
  · subst h
    have : j < L := by omega
    have : (j : ℤ) < L := by exact_mod_cast this
    push_cast; nlinarith
  · have h' : (i : ℤ) ≤ p' := by exact_mod_cast (by omega : i ≤ p')
    have hj' : (j : ℤ) ≤ L := by exact_mod_cast hj
    have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℤ) ≤ N) (sub_nonneg.mpr h')]

/-- **Paper 02.** For `p = p'+1`, the coefficient of `x ∂^{(p-1)N+L}` in the shear is `p c_{pL}`. -/
theorem shear_x1 (N p' L : ℕ) (hN : 1 ≤ N) (c : ℕ → ℕ → ℤ) :
    shear N (p' + 1) L c 1 ((p' : ℤ) * N + L) = ((p' : ℤ) + 1) * c (p' + 1) L := by
  unfold shear
  rw [Finset.sum_eq_single (p' + 1)]
  · rw [Finset.sum_eq_single L]
    · rw [b_val N L p']; ring
    · intro j hj hjL
      rw [v1 N p' L (p' + 1) j hN le_rfl (by have := Finset.mem_range.mp hj; omega)
        (by omega)]; ring
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) h
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    rw [v1 N p' L i j hN (by have := Finset.mem_range.mp hi; omega)
      (by have := Finset.mem_range.mp hj; omega) (by omega)]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- Vanishing at the `x⁰`-target. -/
theorem v0 (N p' L' i j : ℕ) (hN : L' + 1 < N) (hi : i ≤ p' + 1) (hj : j ≤ L' + 1)
    (hne1 : ¬ (i = p' + 1 ∧ j = L' + 1)) (hne2 : ¬ (i = p' ∧ j = L')) :
    M N j i 0 ((p' : ℤ) * N + L') = 0 := by
  apply M_eq_zero
  rintro ⟨_, h0, c, hc⟩
  have hN' : (L' : ℤ) + 1 < N := by exact_mod_cast hN
  have hj' : (j : ℤ) ≤ L' + 1 := by exact_mod_cast hj
  have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
  simp only [Nat.cast_zero, mul_zero, sub_zero] at h0 hc
  rcases (by omega : i = p' + 1 ∨ i = p' ∨ i + 1 ≤ p') with h | h | h
  · subst h
    have hjl : j ≤ L' := by omega
    have hjl' : (j : ℤ) ≤ L' := by exact_mod_cast hjl
    push_cast at hc
    have e1 : ((N : ℤ) + 1) * c = N + j - L' := by linarith
    rcases le_or_gt c 0 with hc0 | hc0
    · nlinarith
    · nlinarith
  · subst h
    push_cast at hc h0
    have e1 : ((N : ℤ) + 1) * c = j - L' := by linarith
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · have : c ≤ -1 := by omega
      nlinarith
    · subst hc0
      have : j = L' := by
        have : (j : ℤ) = L' := by linarith
        exact_mod_cast this
      exact hne2 ⟨rfl, this⟩
    · have : 1 ≤ c := by omega
      nlinarith
  · have h' : (i : ℤ) + 1 ≤ p' := by exact_mod_cast h
    push_cast at h0
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℤ) ≤ N) (sub_nonneg.mpr h')]

/-- **Paper 02.**  For `p = p'+1`, `L = L'+1`, `N > L`: the coefficient of `∂^{(p-1)N+L-1}` in
the shear is `c_{p-1,L-1} + N C(p,2) c_{pL}`. -/
theorem shear_x0 (N p' L' : ℕ) (hN : L' + 1 < N) (c : ℕ → ℕ → ℤ) :
    shear N (p' + 1) (L' + 1) c 0 ((p' : ℤ) * N + L')
      = c p' L' + (N : ℤ) * ((p' + 1).choose 2 : ℕ) * c (p' + 1) (L' + 1) := by
  have hN1 : 1 ≤ N := by omega
  unfold shear
  have hinner1 : ∑ j ∈ range (L' + 1 + 1), c (p' + 1) j * M N j (p' + 1) 0 ((p' : ℤ) * N + L')
      = (N : ℤ) * ((p' + 1).choose 2 : ℕ) * c (p' + 1) (L' + 1) := by
    rw [Finset.sum_eq_single (L' + 1)]
    · have := a_val N (L' + 1) hN1 p'
      have e : ((p' : ℤ) * N + ((L' + 1 : ℕ) : ℤ) - 1) = (p' : ℤ) * N + L' := by push_cast; ring
      rw [e] at this
      rw [this]; ring
    · intro j hj hjL
      rw [v0 N p' L' (p' + 1) j hN le_rfl (by have := Finset.mem_range.mp hj; omega)
        (by omega) (by omega)]; ring
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have hinner2 : ∑ j ∈ range (L' + 1 + 1), c p' j * M N j p' 0 ((p' : ℤ) * N + L')
      = c p' L' := by
    rw [Finset.sum_eq_single L']
    · have := g_val N L' p'
      rw [this]; ring
    · intro j hj hjL
      rw [v0 N p' L' p' j hN (by omega) (by have := Finset.mem_range.mp hj; omega)
        (by omega) (by omega)]; ring
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [Finset.sum_eq_add p' (p' + 1) (by omega)]
  · rw [hinner1, hinner2]
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    rw [v0 N p' L' i j hN (by have := Finset.mem_range.mp hi; omega)
      (by have := Finset.mem_range.mp hj; omega) (by omega) (by omega)]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end WeylShear

#print axioms WeylShear.supp
#print axioms WeylShear.g_val
#print axioms WeylShear.b_val
#print axioms WeylShear.a_val
#print axioms WeylShear.shear_x1
#print axioms WeylShear.shear_x0
