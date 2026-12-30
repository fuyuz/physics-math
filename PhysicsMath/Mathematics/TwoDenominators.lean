module

public import PhysicsMath.Mathematics.ComplexDenominators

/-!
# Two complex denominators

Feynman's parameter for the product of two reciprocals, and the integrals over the line of
`(t² - s)⁻¹` and of a quadratic polynomial times `(t² - s)⁻²` with `s` in the lower half plane.
Pure mathematics; no physical assumption is used.

## Main results
- `integral_inv_sq_add_pow_one`, `integral_inv_sq_add_pow_two`: `π w^(-1/2)` and
  `(π/2) w^(-3/2)` for `w` off the nonpositive real axis
- `integral_quadratic_mul_inv_sq_sub_pow_two`:
  `∫ (c₀ + c₁ t + c₂ t²)/(t² - s)² = (πi/2) (c₀ s^(-3/2) - c₂ s^(-1/2))`
- `integral_inv_sq_combination`: `∫₀¹ (x a + (1-x) b)⁻² dx = (a b)⁻¹`

## References
- R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Phys. Rev. 76, 769 (1949)
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Filter Complex Set
open scoped Real Topology

private theorem sq_add_ne_zero_of_mem {w : ℂ} (hw : w ∈ slitPlane) (t : ℝ) :
    (t : ℂ) ^ 2 + w ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_sq_le_norm_sq_add hw
  exact norm_pos_iff.1 ((mul_pos hc (by positivity)).trans_le (h t))

/-- `t^k (t² + w)^(-n)` is integrable for `k + 2 ≤ 2 n`. -/
theorem integrable_pow_mul_inv_sq_add_pow {w : ℂ} (hw : w ∈ slitPlane) {k n : ℕ} (hn : 1 ≤ n)
    (hk : k + 2 ≤ 2 * n) :
    Integrable fun t : ℝ => (t : ℂ) ^ k * (((t : ℂ) ^ 2 + w)⁻¹) ^ n := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_sq_le_norm_sq_add hw
  have hcont : Continuous fun t : ℝ => (t : ℂ) ^ k * (((t : ℂ) ^ 2 + w)⁻¹) ^ n :=
    (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ k).mul
      ((Continuous.inv₀ (by fun_prop) (sq_add_ne_zero_of_mem hw)).pow n)
  refine (integrable_inv_one_add_sq.const_mul ((c⁻¹) ^ n)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : ‖((t : ℂ) ^ 2 + w)⁻¹‖ ≤ c⁻¹ * (1 + t ^ 2)⁻¹ := by
    rw [norm_inv, ← mul_inv]
    exact inv_anti₀ (mul_pos hc h1) (h t)
  have h3 : |t| ^ k ≤ (1 + t ^ 2) ^ (n - 1) := by
    have h4 : |t| ^ 2 ≤ 1 + t ^ 2 := by rw [sq_abs]; linarith
    have h5 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    rcases hj with rfl | rfl
    · rw [pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) h4 j).trans
        (pow_le_pow_right₀ (by nlinarith) (by omega))
    · rw [pow_succ, pow_mul]
      refine (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h4 j) h5 (abs_nonneg _)
        (pow_nonneg h1.le _)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by nlinarith) (by omega)
  rw [norm_mul, norm_pow, norm_pow, norm_real, Real.norm_eq_abs]
  calc |t| ^ k * ‖((t : ℂ) ^ 2 + w)⁻¹‖ ^ n
      ≤ (1 + t ^ 2) ^ (n - 1) * (c⁻¹ * (1 + t ^ 2)⁻¹) ^ n :=
        mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)
    _ = (c⁻¹) ^ n * (1 + t ^ 2)⁻¹ := by
        obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, mul_pow, inv_pow (1 + t ^ 2), pow_succ (1 + t ^ 2)]
        field_simp

/-- **`∫ dt/(t² + w)² = (π/2) w^(-3/2)`** for `w` outside the nonpositive real axis. -/
theorem integral_inv_sq_add_pow_two {w : ℂ} (hw : w ∈ slitPlane) :
    ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 2 = (π : ℂ) / 2 * w ^ (-(3 / 2) : ℂ) := by
  have h0 : w ≠ 0 := slitPlane_ne_zero hw
  have e : ∀ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 2
      = (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 + w * (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 := by
    intro t
    have := sq_add_ne_zero_of_mem hw t
    field_simp
  have e' : w ^ (-(3 / 2) : ℂ) = w * w ^ (-(5 / 2) : ℂ) := by
    nth_rewrite 2 [← cpow_one w]
    rw [← cpow_add _ _ h0]
    norm_num
  have h3 : Integrable fun t : ℝ => (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 := by
    simpa only [pow_zero, one_mul] using
      integrable_pow_mul_inv_sq_add_pow hw (k := 0) (n := 3) (by norm_num) (by norm_num)
  rw [integral_congr_ae (ae_of_all _ e), integral_add
      (integrable_pow_mul_inv_sq_add_pow hw (by norm_num) (by norm_num)) (h3.const_mul w),
    integral_const_mul, integral_sq_mul_inv_sq_add_pow_three hw, integral_inv_sq_add_pow_three hw,
    e']
  ring

/-- `∫ t² dt/(t² + w)² = (1/2) ∫ dt/(t² + w)`, from integration by parts. -/
private theorem integral_sq_mul_inv_sq_add_pow_two {w : ℂ} (hw : w ∈ slitPlane) :
    2 * ∫ t : ℝ, (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 2
      = ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 1 := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_sq_le_norm_sq_add hw
  have h1 : Integrable fun t : ℝ => (((t : ℂ) ^ 2 + w)⁻¹) ^ 1 := by
    simpa only [pow_zero, one_mul] using
      integrable_pow_mul_inv_sq_add_pow hw (k := 0) (n := 1) le_rfl (by norm_num)
  have h2 : Integrable fun t : ℝ => (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 2 :=
    integrable_pow_mul_inv_sq_add_pow hw (by norm_num) (by norm_num)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) * ((t : ℂ) ^ 2 + w)⁻¹)
      ((((t : ℂ) ^ 2 + w)⁻¹) ^ 1 - 2 * ((t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 2)) t := by
    intro t
    have h0 := sq_add_ne_zero_of_mem hw t
    have d1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    refine (d1.mul (((d1.pow 2).add_const w).inv h0)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      mul_one, one_mul]
    field_simp
    ring
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) * ((t : ℂ) ^ 2 + w)⁻¹) (cocompact ℝ) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => c⁻¹ * ‖t‖⁻¹) (cocompact ℝ) (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul c⁻¹
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with t ht
    have ht0 : 0 < |t| := abs_pos.2 ht
    have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h3 : ‖((t : ℂ) ^ 2 + w)⁻¹‖ ≤ c⁻¹ * (1 + t ^ 2)⁻¹ := by
      rw [norm_inv, ← mul_inv]
      exact inv_anti₀ (mul_pos hc h1) (h t)
    have h4 : |t| * (1 + t ^ 2)⁻¹ ≤ |t|⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ h1, inv_mul_eq_div, le_div_iff₀ ht0, ← sq, sq_abs]
      linarith
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc |t| * ‖((t : ℂ) ^ 2 + w)⁻¹‖ ≤ |t| * (c⁻¹ * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 ht0.le
      _ = c⁻¹ * (|t| * (1 + t ^ 2)⁻¹) := by ring
      _ ≤ c⁻¹ * |t|⁻¹ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have key := integral_of_hasDerivAt_of_tendsto hderiv (h1.sub (h2.const_mul 2))
    (hlim.mono_left atBot_le_cocompact) (hlim.mono_left atTop_le_cocompact)
  rw [sub_zero, integral_sub h1 (h2.const_mul 2), integral_const_mul] at key
  linear_combination -key

/-- **`∫ dt/(t² + w) = π w^(-1/2)`** for `w` outside the nonpositive real axis. -/
theorem integral_inv_sq_add_pow_one {w : ℂ} (hw : w ∈ slitPlane) :
    ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 1 = (π : ℂ) * w ^ (-(1 / 2) : ℂ) := by
  have h0 : w ≠ 0 := slitPlane_ne_zero hw
  have e : ∀ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 1
      = (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 2 + w * (((t : ℂ) ^ 2 + w)⁻¹) ^ 2 := by
    intro t
    have := sq_add_ne_zero_of_mem hw t
    field_simp
  have e' : w ^ (-(1 / 2) : ℂ) = w * w ^ (-(3 / 2) : ℂ) := by
    nth_rewrite 2 [← cpow_one w]
    rw [← cpow_add _ _ h0]
    norm_num
  have h2 : Integrable fun t : ℝ => (((t : ℂ) ^ 2 + w)⁻¹) ^ 2 := by
    simpa only [pow_zero, one_mul] using
      integrable_pow_mul_inv_sq_add_pow hw (k := 0) (n := 2) (by norm_num) (by norm_num)
  have hs : Integrable fun t : ℝ => (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 2 :=
    integrable_pow_mul_inv_sq_add_pow hw (by norm_num) (by norm_num)
  have hI := integral_sq_mul_inv_sq_add_pow_two hw
  have hsum : ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 1
      = (∫ t : ℝ, (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 2)
        + w * ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 2 := by
    rw [integral_congr_ae (ae_of_all _ e), integral_add hs (h2.const_mul w), integral_const_mul]
  rw [integral_inv_sq_add_pow_two hw] at hsum
  rw [e']
  linear_combination 2 * hsum + hI

private theorem exp_neg_pi_div_two : exp (π * I * (-(1 / 2))) = -I := by
  have h : (π : ℂ) * I * (-(1 / 2)) = -(π / 2 * I) := by ring
  rw [h, exp_neg, exp_pi_div_two_mul_I, inv_I]

private theorem exp_neg_three_pi_div_two : exp (π * I * (-(3 / 2))) = I := by
  have h : (π : ℂ) * I * (-(3 / 2)) = π / 2 * I + -(2 * π * I) := by ring
  rw [h, exp_add, exp_neg, exp_pi_div_two_mul_I, exp_two_pi_mul_I, inv_one, mul_one]

/-- **A quadratic polynomial over `(t² - s)²`**, for `s` in the lower half plane: the integral
converges absolutely and equals `(πi/2) (c₀ s^(-3/2) - c₂ s^(-1/2))`. -/
theorem integral_quadratic_mul_inv_sq_sub_pow_two {s : ℂ} (hs : s.im < 0) (c₀ c₁ c₂ : ℂ) :
    ∫ t : ℝ, (c₀ + c₁ * t + c₂ * t ^ 2) * (((t : ℂ) ^ 2 - s)⁻¹) ^ 2
      = π * I / 2 * (c₀ * s ^ (-(3 / 2) : ℂ) - c₂ * s ^ (-(1 / 2) : ℂ)) := by
  have hw : -s ∈ slitPlane := Or.inr (by rw [neg_im]; exact (neg_pos.2 hs).ne')
  have hint : ∀ k ≤ 2, Integrable fun t : ℝ => (t : ℂ) ^ k * (((t : ℂ) ^ 2 + -s)⁻¹) ^ 2 :=
    fun k hk => integrable_pow_mul_inv_sq_add_pow hw (by norm_num) (by omega)
  have h0 := (hint 0 (by norm_num)).const_mul c₀
  have h1 := (hint 1 (by norm_num)).const_mul c₁
  have h2 := (hint 2 le_rfl).const_mul c₂
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have hodd : ∫ t : ℝ, (t : ℂ) * (((t : ℂ) ^ 2 + -s)⁻¹) ^ 2 = 0 := by
    have h := integral_neg_eq_self (fun t : ℝ => (t : ℂ) * (((t : ℂ) ^ 2 + -s)⁻¹) ^ 2) volume
    simp only [ofReal_neg, neg_sq, neg_mul, integral_neg] at h
    exact CharZero.neg_eq_self_iff.1 h
  have he0 : ∫ t : ℝ, (((t : ℂ) ^ 2 + -s)⁻¹) ^ 2 = π * I / 2 * s ^ (-(3 / 2) : ℂ) := by
    rw [integral_inv_sq_add_pow_two hw, neg_cpow_of_im_neg hs, exp_neg_three_pi_div_two]
    ring
  have he2 : ∫ t : ℝ, (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + -s)⁻¹) ^ 2
      = -(π * I / 2 * s ^ (-(1 / 2) : ℂ)) := by
    have hI := integral_sq_mul_inv_sq_add_pow_two hw
    rw [integral_inv_sq_add_pow_one hw, neg_cpow_of_im_neg hs, exp_neg_pi_div_two] at hI
    linear_combination hI / 2
  have e : ∀ t : ℝ, (c₀ + c₁ * t + c₂ * t ^ 2) * (((t : ℂ) ^ 2 - s)⁻¹) ^ 2
      = c₀ * (((t : ℂ) ^ 2 + -s)⁻¹) ^ 2 + c₁ * ((t : ℂ) * (((t : ℂ) ^ 2 + -s)⁻¹) ^ 2)
        + c₂ * ((t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + -s)⁻¹) ^ 2) := fun t => by ring
  simp only [e]
  rw [integral_add (h0.fun_add h1) h2, integral_add h0 h1, integral_const_mul,
    integral_const_mul, integral_const_mul, hodd, he0, he2]
  ring

/-- **Feynman's parameter for two denominators**: `∫₀¹ (x a + (1-x) b)⁻² dx = (a b)⁻¹` if the
segment from `b` to `a` avoids zero. -/
theorem integral_inv_sq_combination {a b : ℂ} (hb : b ≠ 0)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) * a + (1 - x) * b ≠ 0) :
    ∫ x in (0 : ℝ)..1, (((x : ℂ) * a + (1 - x) * b)⁻¹) ^ 2 = (a * b)⁻¹ := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => (x : ℂ) * (((x : ℂ) * a + (1 - x) * b)⁻¹ * b⁻¹))
      ((((x : ℂ) * a + (1 - x) * b)⁻¹) ^ 2) x := by
    intro x hx
    have h0 := h x (hu ▸ hx)
    have d1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have d2 : HasDerivAt (fun x : ℝ => (x : ℂ) * a + (1 - x) * b) (1 * a + -1 * b) x :=
      (d1.mul_const a).add ((d1.const_sub 1).mul_const b)
    refine (d1.mul ((d2.inv h0).mul_const b⁻¹)).congr_deriv ?_
    simp only [Pi.inv_apply, one_mul]
    field_simp
    ring
  have hc : ContinuousOn (fun x : ℝ => (((x : ℂ) * a + (1 - x) * b)⁻¹) ^ 2) (uIcc 0 1) := by
    refine (ContinuousOn.inv₀ (by fun_prop) fun x hx => h x (hu ▸ hx)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
  simp [mul_comm]

end PhysicsMath.Mathematics
