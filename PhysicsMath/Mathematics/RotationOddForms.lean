module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Homogeneous polynomials in two variables that are odd under a rotation

A homogeneous polynomial `p(x, y)` of degree `m` with `p(R x) = -p(x)` for the rotation `R` by
`π/n` vanishes unless `n ≤ m` and `m - n` is even. For `m = n` these polynomials are the
combinations of `Re (x + iy)ⁿ` and `Im (x + iy)ⁿ`.

## Main definitions
- `binaryForm m c x y = ∑ⱼ cⱼ xʲ y^(m-j)`, `IsRotationOdd n p`

## Main results
- `le_and_even_of_isRotationOdd`
- `isRotationOdd_binaryForm_iff`: the degree `n`
- `exists_binaryForm_eq_re_im`: both `Re (x + iy)ⁿ` and `Im (x + iy)ⁿ` are forms of degree `n`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Polynomial Finset Real Complex
open scoped ComplexConjugate

variable {m n : ℕ} {c : ℕ → ℝ}

/-- The **homogeneous polynomial** of degree `m` in two variables with the coefficients `c`. -/
def binaryForm (m : ℕ) (c : ℕ → ℝ) (x y : ℝ) : ℝ := ∑ j ∈ range (m + 1), c j * x ^ j * y ^ (m - j)

/-- `p` changes its sign under the rotation of the plane by `π/n`. -/
def IsRotationOdd (n : ℕ) (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, p (Real.cos (π / n) * x - Real.sin (π / n) * y)
    (Real.sin (π / n) * x + Real.cos (π / n) * y) = -p x y

theorem binaryForm_mul (m : ℕ) (c : ℕ → ℝ) (r x y : ℝ) :
    binaryForm m c (r * x) (r * y) = r ^ m * binaryForm m c x y := by
  rw [binaryForm, binaryForm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have e : r ^ m = r ^ j * r ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [e, mul_pow, mul_pow]
  ring

/-- The polynomial `Q` with `p(cos θ, sin θ) e^{imθ} = Q(e^{2iθ})`. -/
private noncomputable def circlePoly (m : ℕ) (c : ℕ → ℝ) : ℂ[X] :=
  ∑ j ∈ range (m + 1), Polynomial.C ((c j : ℂ) * 2⁻¹ ^ j * (2 * I)⁻¹ ^ (m - j))
    * (X + 1) ^ j * (X - 1) ^ (m - j)

private theorem eval_circlePoly {z : ℂ} (hz : ‖z‖ = 1) :
    (circlePoly m c).eval (z ^ 2) = binaryForm m c z.re z.im * z ^ m := by
  have hc : z * conj z = 1 := by rw [mul_conj', hz, ofReal_one, one_pow]
  have hx : (z.re : ℂ) * z = 2⁻¹ * (z ^ 2 + 1) := by
    rw [re_eq_add_conj]
    linear_combination (2⁻¹ : ℂ) * hc
  have hy : (z.im : ℂ) * z = (2 * I)⁻¹ * (z ^ 2 - 1) := by
    rw [im_eq_sub_conj]
    linear_combination -(2 * I)⁻¹ * hc
  rw [circlePoly, eval_finsetSum, binaryForm, ofReal_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have e : z ^ m = z ^ j * z ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  have t : (c j : ℂ) * (z.re : ℂ) ^ j * (z.im : ℂ) ^ (m - j) * z ^ m
      = c j * ((z.re : ℂ) * z) ^ j * ((z.im : ℂ) * z) ^ (m - j) := by
    rw [e, mul_pow, mul_pow]
    ring
  push_cast
  rw [t, hx, hy]
  simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one, eval_C, mul_pow]
  ring

private theorem natDegree_circlePoly_le : (circlePoly m c).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have h1 : (Polynomial.C ((c j : ℂ) * 2⁻¹ ^ j * (2 * I)⁻¹ ^ (m - j))
      * (X + 1) ^ j : ℂ[X]).natDegree ≤ j := by
    have d : (X + 1 : ℂ[X]).natDegree ≤ 1 := by
      rw [← Polynomial.C_1, natDegree_X_add_C]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le j d).trans_eq (mul_one j))
  have h2 : ((X - 1 : ℂ[X]) ^ (m - j)).natDegree ≤ m - j := by
    have d : (X - 1 : ℂ[X]).natDegree ≤ 1 := by
      rw [← Polynomial.C_1, natDegree_X_sub_C]
    exact (natDegree_pow_le_of_le (m - j) d).trans_eq (mul_one _)
  refine (natDegree_mul_le_of_le h1 h2).trans_eq ?_
  exact Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))

/-- A homogeneous function on the circle determines the form. -/
private theorem eq_of_eq_on_circle {f g : ℝ → ℝ → ℝ}
    (hf : ∀ r x y, f (r * x) (r * y) = r ^ m * f x y)
    (hg : ∀ r x y, g (r * x) (r * y) = r ^ m * g x y)
    (h : ∀ z : ℂ, ‖z‖ = 1 → f z.re z.im = g z.re z.im) (x y : ℝ) : f x y = g x y := by
  set w : ℂ := ⟨x, y⟩ with hw
  obtain ⟨z, hz, e⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ (‖w‖ : ℂ) * z = w :=
    ⟨exp (arg w * I), norm_exp_ofReal_mul_I _, norm_mul_exp_arg_mul_I w⟩
  have ex : x = ‖w‖ * z.re := by simpa [hw] using (congrArg Complex.re e).symm
  have ey : y = ‖w‖ * z.im := by simpa [hw] using (congrArg Complex.im e).symm
  rw [ex, ey, hf, hg, h z hz]

private theorem infinite_circle : {w : ℂ | ‖w‖ = 1}.Infinite := by
  have inj : Set.InjOn (fun θ : ℝ => exp (θ * I)) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    have h := congrArg arg hab
    have mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∈ Set.Ioc (-π) π := fun t ht =>
      ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, Real.two_le_pi]⟩
    rwa [arg_exp_mul_I, arg_exp_mul_I, (toIocMod_eq_self _).2, (toIocMod_eq_self _).2] at h
    · rw [two_mul, neg_add_cancel_left]
      exact mem b hb
    · rw [two_mul, neg_add_cancel_left]
      exact mem a ha
  refine ((Set.Ioo_infinite zero_lt_one).image inj).mono ?_
  rintro _ ⟨θ, -, rfl⟩
  exact norm_exp_ofReal_mul_I θ

/-- The powers that occur in `Q`. -/
private theorem exists_of_coeff_ne_zero (hn : n ≠ 0) (h : IsRotationOdd n (binaryForm m c))
    {l : ℕ} (hl : (circlePoly m c).coeff l ≠ 0) :
    l ≤ m ∧ ∃ t : ℤ, 2 * (l : ℤ) - m = n * (2 * t + 1) := by
  refine ⟨(le_natDegree_of_ne_zero hl).trans natDegree_circlePoly_le, ?_⟩
  set ω : ℂ := exp ((π / n : ℝ) * I) with hω
  have hω1 : ‖ω‖ = 1 := norm_exp_ofReal_mul_I _
  have key : (circlePoly m c).comp (Polynomial.C (ω ^ 2) * X)
      = Polynomial.C (-ω ^ m) * circlePoly m c := by
    refine eq_of_infinite_eval_eq _ _ (infinite_circle.mono fun w hw => ?_)
    obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ 2 = w := by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
      refine ⟨z, ?_, hz⟩
      have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz]; exact hw
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 this
    have hωz : ‖ω * z‖ = 1 := by rw [norm_mul, hω1, hz, mul_one]
    have hre : (ω * z).re = Real.cos (π / n) * z.re - Real.sin (π / n) * z.im := by
      rw [mul_re, hω, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have him : (ω * z).im = Real.sin (π / n) * z.re + Real.cos (π / n) * z.im := by
      rw [mul_im, hω, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, add_comm]
    change eval (z ^ 2) _ = eval (z ^ 2) _
    rw [eval_comp, eval_mul, eval_mul, eval_C, eval_C, eval_X, ← mul_pow, eval_circlePoly hωz,
      eval_circlePoly hz, hre, him, h]
    push_cast
    ring
  have hc := congrArg (fun q : ℂ[X] => q.coeff l) key
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at hc
  have e : ω ^ (2 * l) = -ω ^ m :=
    mul_left_cancel₀ hl (by rw [pow_mul, hc, mul_comm])
  have e' : exp (((2 * l : ℕ) : ℂ) * ((π / n : ℝ) * I))
      = exp (π * I + (m : ℂ) * ((π / n : ℝ) * I)) := by
    rw [Complex.exp_add, exp_pi_mul_I, Complex.exp_natCast_mul, Complex.exp_natCast_mul, ← hω, e,
      neg_one_mul]
  obtain ⟨t, ht⟩ := exp_eq_exp_iff_exists_int.1 e'
  refine ⟨t, ?_⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 pi_ne_zero) I_ne_zero
  have : (2 * (l : ℂ) - m) = n * (2 * t + 1) := by
    refine mul_right_cancel₀ hpi ?_
    push_cast at ht
    field_simp at ht
    linear_combination (π * I) * ht
  exact_mod_cast this

/-- **A form that is odd under the rotation by `π/n` and not zero** has a degree `m ≥ n` with
`m - n` even. -/
theorem le_and_even_of_isRotationOdd (hn : n ≠ 0) (h : IsRotationOdd n (binaryForm m c))
    (h0 : ∃ x y, binaryForm m c x y ≠ 0) : n ≤ m ∧ Even (m - n) := by
  have hQ : circlePoly m c ≠ 0 := by
    intro hQ
    obtain ⟨x, y, hxy⟩ := h0
    refine hxy (eq_of_eq_on_circle (g := fun _ _ => 0) (binaryForm_mul m c)
      (fun _ _ _ => (mul_zero _).symm) (fun z hz => ?_) x y)
    have e := eval_circlePoly (m := m) (c := c) hz
    rw [hQ, eval_zero, eq_comm, mul_eq_zero, ofReal_eq_zero] at e
    refine e.resolve_right (pow_ne_zero _ (norm_ne_zero_iff.1 ?_))
    rw [hz]
    exact one_ne_zero
  obtain ⟨hl, t, ht⟩ := exists_of_coeff_ne_zero hn h
    (mt leadingCoeff_eq_zero.1 hQ : (circlePoly m c).coeff (circlePoly m c).natDegree ≠ 0)
  set l := (circlePoly m c).natDegree
  have hnm : n ≤ m := by
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    rcases le_or_gt 0 t with s | s
    · have : (n : ℤ) * 1 ≤ n * (2 * t + 1) := mul_le_mul_of_nonneg_left (by omega) hn0
      omega
    · have : (n : ℤ) * (2 * t + 1) ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn0
      omega
  refine ⟨hnm, ?_⟩
  have e : (m : ℤ) - n = 2 * (l - n * (t + 1)) := by linear_combination -ht
  rw [← Int.even_natCast, Nat.cast_sub hnm, e]
  exact even_two_mul _

private theorem re_im_pow_mul (n : ℕ) (α β r x y : ℝ) :
    α * ((⟨r * x, r * y⟩ : ℂ) ^ n).re + β * ((⟨r * x, r * y⟩ : ℂ) ^ n).im
      = r ^ n * (α * ((⟨x, y⟩ : ℂ) ^ n).re + β * ((⟨x, y⟩ : ℂ) ^ n).im) := by
  have e : (⟨r * x, r * y⟩ : ℂ) = r * ⟨x, y⟩ := by
    apply Complex.ext <;> simp
  rw [e, mul_pow, ← ofReal_pow, re_ofReal_mul, im_ofReal_mul]
  ring

/-- **The forms of degree `n` that are odd under the rotation by `π/n`** are the combinations of
`Re (x + iy)ⁿ` and `Im (x + iy)ⁿ`. -/
theorem isRotationOdd_binaryForm_iff (hn : n ≠ 0) :
    IsRotationOdd n (binaryForm n c) ↔ ∃ α β : ℝ, ∀ x y,
      binaryForm n c x y = α * ((⟨x, y⟩ : ℂ) ^ n).re + β * ((⟨x, y⟩ : ℂ) ^ n).im := by
  constructor
  · intro h
    set Q := circlePoly n c with hQ
    have only : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff n) * X ^ n := by
      ext l
      rw [coeff_add, coeff_C, coeff_C_mul_X_pow]
      by_cases h0 : l = 0
      · rw [ite_eq_left h0, ite_eq_right (h0 ▸ hn.symm), add_zero, h0]
      by_cases h1 : l = n
      · rw [ite_eq_right h0, ite_eq_left h1, zero_add, h1]
      rw [ite_eq_right h0, ite_eq_right h1, add_zero]
      by_contra hc
      obtain ⟨hl, t, ht⟩ := exists_of_coeff_ne_zero hn h hc
      have e : (l : ℤ) = n * (t + 1) := by
        have : 2 * (l : ℤ) = 2 * (n * (t + 1)) := by linear_combination ht
        omega
      have hnpos : (0 : ℤ) < n := by omega
      have lo : (0 : ℤ) < t + 1 :=
        pos_of_mul_pos_right (e ▸ (by omega : (0 : ℤ) < l)) hnpos.le
      have hi : t + 1 < 1 :=
        lt_of_mul_lt_mul_left (by rw [← e, mul_one]; omega) hnpos.le
      omega
    refine ⟨(Q.coeff 0).re + (Q.coeff n).re, (Q.coeff 0).im - (Q.coeff n).im, ?_⟩
    refine eq_of_eq_on_circle (binaryForm_mul n c)
      (re_im_pow_mul n _ _) fun z hz => ?_
    have hc : conj z * z = 1 := by rw [conj_mul', hz, ofReal_one, one_pow]
    have e := eval_circlePoly (m := n) (c := c) hz
    rw [← hQ, only] at e
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at e
    have hz0 : z ^ n ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
    have e' : (binaryForm n c z.re z.im : ℂ) = Q.coeff 0 * conj (z ^ n) + Q.coeff n * z ^ n := by
      have one : conj (z ^ n) * z ^ n = 1 := by rw [map_pow, ← mul_pow, hc, one_pow]
      refine mul_right_cancel₀ hz0 ?_
      linear_combination -e - Q.coeff 0 * one
    have r := congrArg Complex.re e'
    rw [ofReal_re, add_re, mul_re, mul_re, conj_re, conj_im] at r
    have w : (⟨z.re, z.im⟩ : ℂ) = z := rfl
    rw [r, w]
    ring
  · rintro ⟨α, β, h⟩ x y
    have e : (⟨Real.cos (π / n) * x - Real.sin (π / n) * y,
        Real.sin (π / n) * x + Real.cos (π / n) * y⟩ : ℂ)
        = exp ((π / n : ℝ) * I) * ⟨x, y⟩ := by
      apply Complex.ext
      · rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      · rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        exact add_comm _ _
    have hω : exp ((π / n : ℝ) * I) ^ n = -1 := by
      rw [← Complex.exp_natCast_mul, ← exp_pi_mul_I]
      congr 1
      push_cast
      field_simp
    rw [h, h, e, mul_pow, hω, neg_one_mul, neg_re, neg_im]
    ring

/-- `α Re (x + iy)ⁿ + β Im (x + iy)ⁿ` is a form of degree `n`. -/
theorem exists_binaryForm_eq_re_im (n : ℕ) (α β : ℝ) : ∃ c : ℕ → ℝ, ∀ x y,
    binaryForm n c x y = α * ((⟨x, y⟩ : ℂ) ^ n).re + β * ((⟨x, y⟩ : ℂ) ^ n).im := by
  refine ⟨fun j => (n.choose j) * (α * (I ^ (n - j)).re + β * (I ^ (n - j)).im), fun x y => ?_⟩
  have e : (⟨x, y⟩ : ℂ) ^ n
      = ∑ j ∈ range (n + 1), ((x ^ j * y ^ (n - j) * n.choose j : ℝ) : ℂ) * I ^ (n - j) := by
    have w : (⟨x, y⟩ : ℂ) = x + y * I := by apply Complex.ext <;> simp
    rw [w, add_pow]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [e, re_sum, im_sum, binaryForm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [re_ofReal_mul, im_ofReal_mul]
  ring

end PhysicsMath.Mathematics
