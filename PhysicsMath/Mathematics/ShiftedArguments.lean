module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The arguments of shifted numbers with a given product

Let `λ` have a positive imaginary part, `ν j > 0` and `∏ (λ + ν j) = ∏ ν j`. Write
`φ j = arg (λ + ν j)`, `Φ = ∑ φ j` and `ρ = -Re λ / Im λ`. Then the numbers
`cos φ j + ρ sin φ j = ν j / |λ + ν j|` have the product `1`. This bounds `∑ 1/ν j` from above, and
`ρ` from below. Pure mathematics; no physical assumption is used.

## Main results
- `cos_add_mul_sin_le_exp`: `cos δ + κ sin δ ≤ e^{κδ}` for `|δ| ≤ π`
- `im_mul_sum_inv_le`: `Im λ ∑ 1/ν j ≤ Φ e^{ρΦ}`
- `tan_le_of_prod_add_eq`: `tan (Φ / 2n) ≤ ρ` for `n` numbers
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.Mathematics

/-- `cos δ + κ sin δ ≤ e^{κδ}` for `|δ| ≤ π` and every real `κ`. -/
theorem cos_add_mul_sin_le_exp (κ : ℝ) {δ : ℝ} (hδ : |δ| ≤ Real.pi) :
    Real.cos δ + κ * Real.sin δ ≤ Real.exp (κ * δ) := by
  have hd : ∀ x, HasDerivAt (fun x => Real.exp (-(κ * x)) * (Real.cos x + κ * Real.sin x))
      (-((1 + κ ^ 2) * Real.exp (-(κ * x)) * Real.sin x)) x := fun x => by
    refine ((hasDerivAt_const_mul κ).fun_neg.exp.fun_mul ((Real.hasDerivAt_cos x).fun_add
      ((Real.hasDerivAt_sin x).const_mul κ))).congr_deriv ?_
    ring
  have hc : Continuous fun x => Real.exp (-(κ * x)) * (Real.cos x + κ * Real.sin x) := by fun_prop
  have hpos : ∀ x, 0 < (1 + κ ^ 2) * Real.exp (-(κ * x)) := fun x => by positivity
  have key : Real.exp (-(κ * δ)) * (Real.cos δ + κ * Real.sin δ) ≤ 1 := by
    have h0 : Real.exp (-(κ * 0)) * (Real.cos 0 + κ * Real.sin 0) = 1 := by simp
    rw [← h0]
    rcases le_total 0 δ with h | h
    · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi) hc.continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨h, (le_abs_self δ).trans hδ⟩ h
      rw [interior_Icc] at hx
      rw [(hd x).deriv, neg_nonpos]
      exact mul_nonneg (hpos x).le (Real.sin_pos_of_mem_Ioo hx).le
    · refine monotoneOn_of_deriv_nonneg (convex_Icc (-Real.pi) 0) hc.continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        ⟨by linarith [neg_abs_le δ], h⟩ ⟨neg_nonpos.2 Real.pi_pos.le, le_rfl⟩ h
      rw [interior_Icc] at hx
      rw [(hd x).deriv, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (hpos x).le
        (Real.sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1).le
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at key
  exact key

variable {ι : Type*} [Fintype ι] {lam : ℂ}

/-- The angle `φ = arg (λ + ν)` of one factor. -/
private theorem angle_facts (him : 0 < lam.im) (x : ℝ) :
    0 < ‖lam + x‖ ∧ 0 < arg (lam + x) ∧ arg (lam + x) < Real.pi ∧
      (Real.cos (arg (lam + x)) + -lam.re / lam.im * Real.sin (arg (lam + x))) * ‖lam + x‖ = x ∧
      Real.sin (arg (lam + x)) * ‖lam + x‖ = lam.im := by
  have h1 : (lam + x).im = lam.im := by rw [add_im, ofReal_im, add_zero]
  have h2 : (lam + x).re = lam.re + x := by rw [add_re, ofReal_re]
  have h3 : lam + x ≠ 0 := fun h => him.ne' (by rw [← h1, h, zero_im])
  have h4 := norm_pos_iff.2 h3
  have h5 := him.ne'
  have h6 := h4.ne'
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (arg_nonneg_iff.2 (by rw [h1]; exact him.le)) fun h => h5 ?_
    rw [← h1]
    exact (arg_eq_zero_iff.1 h.symm).2
  · exact lt_of_le_of_ne (arg_le_pi _) fun h => h5 (by rw [← h1]; exact (arg_eq_pi_iff.1 h).2)
  · rw [cos_arg h3, sin_arg, h1, h2]
    field_simp
    ring
  · rw [sin_arg, h1, div_mul_cancel₀ _ h6]

/-- The numbers `cos φ j + ρ sin φ j` have the product `1`. -/
private theorem prod_cos_add_eq {ν : ι → ℝ} (hν : ∀ j, 0 < ν j) (him : 0 < lam.im)
    (hF : ∏ j, (lam + ν j) = ∏ j, (ν j : ℂ)) :
    ∏ j, (Real.cos (arg (lam + ν j)) + -lam.re / lam.im * Real.sin (arg (lam + ν j))) = 1 := by
  have h1 := congrArg norm hF
  rw [norm_prod, norm_prod] at h1
  have h2 : ∏ j, ‖lam + ν j‖ ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => (angle_facts him (ν j)).1.ne'
  refine mul_right_cancel₀ h2 ?_
  rw [← prod_mul_distrib, one_mul, h1]
  refine prod_congr rfl fun j _ => ?_
  rw [(angle_facts him (ν j)).2.2.2.1, norm_real, Real.norm_of_nonneg (hν j).le]

/-- **An upper bound for `∑ 1/ν j`**: with `Φ = ∑ arg (λ + ν j)` and `ρ = -Re λ / Im λ ≥ 0`,
`Im λ ∑ 1/ν j ≤ Φ e^{ρΦ}`. -/
theorem im_mul_sum_inv_le {ν : ι → ℝ} (hν : ∀ j, 0 < ν j) (hre : lam.re ≤ 0) (him : 0 < lam.im)
    (hF : ∏ j, (lam + ν j) = ∏ j, (ν j : ℂ)) :
    lam.im * ∑ j, (ν j)⁻¹ ≤ (∑ j, arg (lam + ν j))
      * Real.exp (-lam.re / lam.im * ∑ j, arg (lam + ν j)) := by
  classical
  have hρ : 0 ≤ -lam.re / lam.im := div_nonneg (neg_nonneg.2 hre) him.le
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := angle_facts him (ν j)
  set f : ι → ℝ := fun k =>
    Real.cos (arg (lam + ν k)) + -lam.re / lam.im * Real.sin (arg (lam + ν k)) with hf
  have hfpos : ∀ k, 0 < f k := fun k => by
    obtain ⟨h1, -, -, h4, -⟩ := angle_facts him (ν k)
    exact pos_of_mul_pos_left (by rw [hf, h4]; exact hν k) h1.le
  have h6 : f j * ∏ k ∈ univ.erase j, f k = 1 := by
    rw [mul_prod_erase univ f (mem_univ j)]
    exact prod_cos_add_eq hν him hF
  have h7 : lam.im * (ν j)⁻¹ = Real.sin (arg (lam + ν j)) * ∏ k ∈ univ.erase j, f k := by
    have h8 : f j * ‖lam + ν j‖ = ν j := h4
    rw [← div_eq_mul_inv, div_eq_iff (hν j).ne']
    linear_combination (-(Real.sin (arg (lam + ν j)) * ‖lam + ν j‖)) * h6 - h5
      + Real.sin (arg (lam + ν j)) * (∏ k ∈ univ.erase j, f k) * h8
  have h8 : ∏ k ∈ univ.erase j, f k
      ≤ Real.exp (-lam.re / lam.im * ∑ k, arg (lam + ν k)) := by
    refine (prod_le_prod₀ (g := fun k => Real.exp (-lam.re / lam.im * arg (lam + ν k)))
      (fun k _ => (hfpos k).le) fun k _ => ?_).trans ?_
    · obtain ⟨-, h2, h3, -⟩ := angle_facts him (ν k)
      exact cos_add_mul_sin_le_exp _ (by rw [abs_of_pos h2]; exact h3.le)
    · rw [← Real.exp_sum, ← mul_sum]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hρ)
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ =>
        (angle_facts him (ν k)).2.1.le
  rw [h7]
  exact mul_le_mul (Real.sin_lt h2).le h8 (prod_nonneg fun k _ => (hfpos k).le) h2.le

/-- **A lower bound for the relaxation rate**: for `n` numbers `ν j` the mean `m = Φ/n` of the
angles satisfies `tan (m/2) ≤ ρ`. -/
theorem tan_le_of_prod_add_eq [Nonempty ι] {ν : ι → ℝ} (hν : ∀ j, 0 < ν j) (him : 0 < lam.im)
    (hF : ∏ j, (lam + ν j) = ∏ j, (ν j : ℂ)) :
    Real.tan ((∑ j, arg (lam + ν j)) / Fintype.card ι / 2) ≤ -lam.re / lam.im := by
  set ρ := -lam.re / lam.im with hρ
  set m := (∑ j, arg (lam + ν j)) / Fintype.card ι with hm
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hmn : ∑ _j : ι, m = ∑ j, arg (lam + ν j) := by
    rw [sum_const, card_univ, nsmul_eq_mul, hm, mul_div_cancel₀ _ hn.ne']
  obtain ⟨k, -, hk⟩ : ∃ k ∈ univ, m ≤ arg (lam + ν k) := by
    exact exists_le_of_sum_le univ_nonempty hmn.le
  obtain ⟨l, -, hl⟩ : ∃ k ∈ univ, arg (lam + ν k) ≤ m := by
    exact exists_le_of_sum_le univ_nonempty hmn.ge
  have hm0 : 0 < m := (angle_facts him (ν l)).2.1.trans_le hl
  have hmπ : m < Real.pi := hk.trans_lt (angle_facts him (ν k)).2.2.1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hm0 hmπ
  -- the function is positive at the mean
  have hpos : 0 < Real.cos m + ρ * Real.sin m := by
    obtain ⟨h1, h2, h3, h4, -⟩ := angle_facts him (ν k)
    have h5 : 0 < Real.cos (arg (lam + ν k)) + ρ * Real.sin (arg (lam + ν k)) :=
      pos_of_mul_pos_left (by rw [h4]; exact hν k) h1.le
    have h6 := Real.sin_pos_of_pos_of_lt_pi h2 h3
    have h7 : 0 ≤ Real.sin (arg (lam + ν k) - m) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hk) (by linarith)
    have h8 : (Real.cos m + ρ * Real.sin m) * Real.sin (arg (lam + ν k))
        = (Real.cos (arg (lam + ν k)) + ρ * Real.sin (arg (lam + ν k))) * Real.sin m
          + Real.sin (arg (lam + ν k) - m) := by
      rw [Real.sin_sub]
      ring
    exact pos_of_mul_pos_left (by rw [h8]; positivity) h6.le
  -- the tangent line of the logarithm at the mean
  set κ := (ρ * Real.cos m - Real.sin m) / (Real.cos m + ρ * Real.sin m)
  have h1 : ∀ j, Real.cos (arg (lam + ν j)) + ρ * Real.sin (arg (lam + ν j))
      ≤ (Real.cos m + ρ * Real.sin m) * Real.exp (κ * (arg (lam + ν j) - m)) := fun j => by
    obtain ⟨-, h2, h3, -⟩ := angle_facts him (ν j)
    have h4 := cos_add_mul_sin_le_exp κ (δ := arg (lam + ν j) - m)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 hpos.le)
    obtain ⟨δ, hδ⟩ : ∃ δ, arg (lam + ν j) = m + δ := ⟨_, (add_sub_cancel _ _).symm⟩
    have h5 : (Real.cos m + ρ * Real.sin m) * κ = ρ * Real.cos m - Real.sin m :=
      mul_div_cancel₀ _ hpos.ne'
    rw [hδ, add_sub_cancel_left, Real.cos_add, Real.sin_add]
    linear_combination (-Real.sin δ) * h5
  have h2 : 1 ≤ (Real.cos m + ρ * Real.sin m) ^ Fintype.card ι := by
    rw [← prod_cos_add_eq hν him hF]
    refine (prod_le_prod₀ (fun j _ => ?_) fun j _ => h1 j).trans (le_of_eq ?_)
    · obtain ⟨h1, -, -, h4, -⟩ := angle_facts him (ν j)
      exact (pos_of_mul_pos_left (by rw [h4]; exact hν j) h1.le).le
    · rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum, sum_sub_distrib,
        hmn, sub_self, mul_zero, Real.exp_zero, mul_one]
  have h3 : 1 ≤ Real.cos m + ρ * Real.sin m := by
    by_contra h
    exact h2.not_gt (pow_lt_one₀ hpos.le (not_le.1 h) Fintype.card_ne_zero)
  have h4 : 0 < Real.cos (m / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h5 : 0 < Real.sin (m / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e1 : Real.cos m = 1 - 2 * Real.sin (m / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, mul_div_cancel₀ _ two_ne_zero]
  have e2 : Real.sin m = 2 * Real.sin (m / 2) * Real.cos (m / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ h4]
  rw [e1, e2] at h3
  refine le_of_mul_le_mul_left ?_ h5
  linarith

end PhysicsMath.Mathematics
