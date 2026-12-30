module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import PhysicsMath.Mathematics.HorizontalLineIntegrals

/-!
# The function of Airy

The usual function of Airy, for complex arguments,

`Ai z = (1/2π) ∫_ℝ exp (i ((s + iη)³/3 + z (s + iη))) ds`.

The integral converges absolutely for every `η > 0` and does not depend on `η`. (For real `z` and
`η → 0` it becomes the oscillating integral `(1/π) ∫₀^∞ cos (t³/3 + z t) dt`.) No physical
assumption is used.

## Main definitions
- `airyIntegrand`, `airyMoment`
- `airyAi`, `airyAiDeriv`: the function of Airy and its derivative

## Main results
- `integrable_airy`, `integral_airy_line_eq`: absolute convergence and independence of the line
- `hasDerivAt_airyAi`, `hasDerivAt_airyAiDeriv`: **`Ai'' = z Ai`**
- `airyAi_ofReal_im`: `Ai` is real on the real line

## References
- H. Jeffreys, *On Certain Approximate Solutions of Linear Differential Equations of the Second
  Order*, Proc. Lond. Math. Soc. **s2-23**, 428 (1925)
-/

@[expose] public section

open MeasureTheory Complex Set Filter Topology
open scoped Real ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The integrand `exp (i (w³/3 + z w))`. -/
noncomputable def airyIntegrand (z w : ℂ) : ℂ := exp (I * (w ^ 3 / 3 + z * w))

/-- The integral of `(i w)ⁿ exp (i (w³/3 + z w))` along the line `Im w = η`. -/
noncomputable def airyMoment (n : ℕ) (η : ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ, (I * (s + η * I)) ^ n * airyIntegrand z (s + η * I)

/-- **The function of Airy**, `Ai z = (1/2π) ∫ exp (i ((s+i)³/3 + z (s+i))) ds`. -/
noncomputable def airyAi (z : ℂ) : ℂ := (2 * π : ℂ)⁻¹ * airyMoment 0 1 z

/-- The derivative of the function of Airy. -/
noncomputable def airyAiDeriv (z : ℂ) : ℂ := (2 * π : ℂ)⁻¹ * airyMoment 1 1 z

theorem norm_airyIntegrand (z : ℂ) (s η : ℝ) :
    ‖airyIntegrand z (s + η * I)‖
      = Real.exp (-(η * s ^ 2) - z.im * s + η ^ 3 / 3 - η * z.re) := by
  have e : I * ((s + η * I) ^ 3 / 3 + z * (s + η * I))
      = ((-(η * s ^ 2) - z.im * s + η ^ 3 / 3 - η * z.re : ℝ) : ℂ)
        + ((s ^ 3 / 3 - s * η ^ 2 + z.re * s - z.im * η : ℝ) : ℂ) * I := by
    conv_lhs => rw [← re_add_im z]
    push_cast
    linear_combination (η * s ^ 2 + z.im * s + z.re * η + z.im * η * I + (η : ℂ) ^ 3 * I ^ 2 / 3
      - η ^ 3 / 3 + s * η ^ 2 * I) * I_sq
  rw [airyIntegrand, e, norm_exp, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]

theorem continuous_airyIntegrand (n : ℕ) (z : ℂ) (η : ℝ) :
    Continuous fun s : ℝ => (I * (s + η * I)) ^ n * airyIntegrand z (s + η * I) := by
  unfold airyIntegrand
  fun_prop

/-- A Gaussian bound for the integrand, uniform for `z` and `η` in bounded sets. -/
theorem norm_airy_term_le (n : ℕ) {z : ℂ} {s η η₁ η₂ B : ℝ} (h₁ : 0 < η₁) (hη₁ : η₁ ≤ η)
    (hη₂ : η ≤ η₂) (hre : |z.re| ≤ B) (him : |z.im| ≤ B) :
    ‖(I * (s + η * I)) ^ n * airyIntegrand z (s + η * I)‖
      ≤ Real.exp ((n + B) ^ 2 / (2 * η₁) + n * η₂ + η₂ ^ 3 / 3 + η₂ * B)
        * Real.exp (-(η₁ / 2) * s ^ 2) := by
  have hη : 0 < η := h₁.trans_le hη₁
  have hB : 0 ≤ B := (abs_nonneg _).trans hre
  have hw : ‖I * (s + η * I)‖ ≤ Real.exp (|s| + η) := by
    rw [norm_mul, norm_I, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hη]
    linarith [Real.add_one_le_exp (|s| + η)]
  rw [norm_mul, norm_pow, norm_airyIntegrand]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw n)
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h2 : (n + B) * |s| ≤ η₁ / 2 * s ^ 2 + (n + B) ^ 2 / (2 * η₁) := by
    have h := mul_nonneg (inv_nonneg.2 (mul_pos two_pos h₁).le)
      (sq_nonneg (η₁ * |s| - (n + B)))
    have e : (2 * η₁)⁻¹ * (η₁ * |s| - (n + B)) ^ 2
        = η₁ / 2 * s ^ 2 + (n + B) ^ 2 / (2 * η₁) - (n + B) * |s| := by
      rw [← sq_abs s]
      field_simp
      ring
    linarith
  have h3 : -(z.im * s) ≤ B * |s| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right him (abs_nonneg _)
  have h4 : -(η * z.re) ≤ η₂ * B := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_mul hη₂ hre (abs_nonneg _) (hη.le.trans hη₂)
  have h5 : η ^ 3 ≤ η₂ ^ 3 := pow_le_pow_left₀ hη.le hη₂ 3
  have h6 : η₁ * s ^ 2 ≤ η * s ^ 2 := mul_le_mul_of_nonneg_right hη₁ (sq_nonneg _)
  have h7 : (n : ℝ) * η ≤ n * η₂ := mul_le_mul_of_nonneg_left hη₂ (Nat.cast_nonneg _)
  nlinarith

/-- **The integrals converge absolutely** on every line above the real axis. -/
theorem integrable_airy (n : ℕ) {η : ℝ} (hη : 0 < η) (z : ℂ) :
    Integrable fun s : ℝ => (I * (s + η * I)) ^ n * airyIntegrand z (s + η * I) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hη)).const_mul
    (Real.exp ((n + ‖z‖) ^ 2 / (2 * η) + n * η + η ^ 3 / 3 + η * ‖z‖))).mono'
    (continuous_airyIntegrand n z η).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  exact norm_airy_term_le n hη le_rfl le_rfl (abs_re_le_norm z) (abs_im_le_norm z)

/-- **The integrals do not depend on the line.** -/
theorem airyMoment_line_eq (n : ℕ) {η₁ η₂ : ℝ} (h₁ : 0 < η₁) (h₂ : 0 < η₂) (z : ℂ) :
    airyMoment n η₁ z = airyMoment n η₂ z := by
  refine integral_horizontal_eq_of_differentiableOn
    (f := fun w => (I * w) ^ n * airyIntegrand z w)
    (by unfold airyIntegrand; fun_prop) (integrable_airy n h₁ z) (integrable_airy n h₂ z) ?_ ?_
  all_goals
    have hlo : 0 < min η₁ η₂ := lt_min h₁ h₂
    set C := Real.exp ((n + ‖z‖) ^ 2 / (2 * min η₁ η₂) + n * max η₁ η₂ + max η₁ η₂ ^ 3 / 3
      + max η₁ η₂ * ‖z‖) with hC
    have lim : Tendsto (fun R : ℝ => C * Real.exp (-(min η₁ η₂ / 2) * R ^ 2) * |η₂ - η₁|)
        atTop (𝓝 0) := by
      have : Tendsto (fun R : ℝ => Real.exp (-(min η₁ η₂ / 2) * R ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 (half_pos hlo)))
      simpa using (this.const_mul C).mul_const |η₂ - η₁|
    refine squeeze_zero_norm (fun R => ?_) lim
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy' := uIoc_subset_uIcc hy
    rw [mem_uIcc] at hy'
    have hy₁ : min η₁ η₂ ≤ y := by
      rcases hy' with h | h
      · exact (min_le_left _ _).trans h.1
      · exact (min_le_right _ _).trans h.1
    have hy₂ : y ≤ max η₁ η₂ := by
      rcases hy' with h | h
      · exact h.2.trans (le_max_right _ _)
      · exact h.2.trans (le_max_left _ _)
  · exact norm_airy_term_le n hlo hy₁ hy₂ (abs_re_le_norm z) (abs_im_le_norm z)
  · have := norm_airy_term_le (s := -R) n hlo hy₁ hy₂ (abs_re_le_norm z) (abs_im_le_norm z)
    rwa [neg_sq] at this

/-- The function of Airy on any line `Im w = η > 0`. -/
theorem airyAi_eq_integral {η : ℝ} (hη : 0 < η) (z : ℂ) :
    airyAi z = (2 * π : ℂ)⁻¹ * ∫ s : ℝ, exp (I * ((s + η * I) ^ 3 / 3 + z * (s + η * I))) := by
  rw [airyAi, airyMoment_line_eq 0 one_pos hη]
  simp only [airyMoment, pow_zero, one_mul, airyIntegrand]

/-- The derivative of a moment with respect to `z` is the next moment. -/
theorem hasDerivAt_airyMoment (n : ℕ) (z₀ : ℂ) :
    HasDerivAt (airyMoment n 1) (airyMoment (n + 1) 1 z₀) z₀ := by
  set B := ‖z₀‖ + 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (s : ℝ) => (I * (s + (1 : ℝ) * I)) ^ n * airyIntegrand z (s + (1 : ℝ) * I))
    (F' := fun z (s : ℝ) => (I * (s + (1 : ℝ) * I)) ^ (n + 1)
      * airyIntegrand z (s + (1 : ℝ) * I))
    (bound := fun s : ℝ =>
      Real.exp (((n + 1 : ℕ) + B) ^ 2 / (2 * 1) + (n + 1 : ℕ) * 1 + 1 ^ 3 / 3 + 1 * B)
        * Real.exp (-(1 / 2) * s ^ 2))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (continuous_airyIntegrand n z 1).aestronglyMeasurable)
    (integrable_airy n one_pos z₀) (continuous_airyIntegrand (n + 1) z₀ 1).aestronglyMeasurable
    (Eventually.of_forall fun s z hz => ?_)
    ((integrable_exp_neg_mul_sq one_half_pos).const_mul _)
    (Eventually.of_forall fun s z _ => ?_)).2
  · have hz' : ‖z‖ ≤ B := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith [norm_le_norm_add_norm_sub' z z₀]
    exact norm_airy_term_le (n + 1) one_pos le_rfl le_rfl ((abs_re_le_norm z).trans hz')
      ((abs_im_le_norm z).trans hz')
  · unfold airyIntegrand
    refine ((((hasDerivAt_id z).mul_const (s + (1 : ℝ) * I)).const_add
      ((s + (1 : ℝ) * I) ^ 3 / 3)).const_mul I).cexp.const_mul _ |>.congr_deriv ?_
    simp only [id]
    ring

theorem hasDerivAt_airyAi (z : ℂ) : HasDerivAt airyAi (airyAiDeriv z) z :=
  (hasDerivAt_airyMoment 0 z).const_mul _

/-- The second moment is `z` times the zeroth: the integral of a total derivative vanishes. -/
theorem airyMoment_two (z : ℂ) : airyMoment 2 1 z = z * airyMoment 0 1 z := by
  have i0 := integrable_airy 0 one_pos z
  have i2 := integrable_airy 2 one_pos z
  set w : ℝ → ℂ := fun s => s + (1 : ℝ) * I
  have d : ∀ s : ℝ, HasDerivAt (fun s => airyIntegrand z (w s))
      (I * (w s ^ 2 + z) * airyIntegrand z (w s)) s := fun s => by
    have dw : HasDerivAt w 1 s := by
      simpa [w] using (hasDerivAt_id s).ofReal_comp.add_const (((1 : ℝ) : ℂ) * I)
    unfold airyIntegrand
    refine ((((dw.pow 3).div_const 3).add (dw.const_mul z)).const_mul I).cexp.congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    push_cast
    ring
  have e : ∀ s : ℝ, I * (w s ^ 2 + z) * airyIntegrand z (w s)
      = (-I) * ((I * w s) ^ 2 * airyIntegrand z (w s))
        + I * z * ((I * w s) ^ 0 * airyIntegrand z (w s)) := fun s => by
    linear_combination (I * w s ^ 2 * airyIntegrand z (w s)) * I_sq
  have int : Integrable fun s => I * (w s ^ 2 + z) * airyIntegrand z (w s) := by
    simp only [e]
    exact (i2.const_mul _).add (i0.const_mul _)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable d int
    (by simpa only [pow_zero, one_mul] using i0)
  simp only [e] at h
  rw [integral_add (i2.const_mul _) (i0.const_mul _), integral_const_mul,
    integral_const_mul] at h
  have h' : -I * airyMoment 2 1 z + I * z * airyMoment 0 1 z = 0 := h
  have : I * (airyMoment 2 1 z - z * airyMoment 0 1 z) = 0 := by
    linear_combination -h'
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left I_ne_zero)

/-- **The equation of Airy**, `Ai'' = z Ai`. -/
theorem hasDerivAt_airyAiDeriv (z : ℂ) : HasDerivAt airyAiDeriv (z * airyAi z) z := by
  refine ((hasDerivAt_airyMoment 1 z).const_mul (2 * π : ℂ)⁻¹).congr_deriv ?_
  rw [airyMoment_two, airyAi]
  ring

theorem differentiable_airyAi : Differentiable ℂ airyAi := fun z =>
  (hasDerivAt_airyAi z).differentiableAt

theorem differentiable_airyAiDeriv : Differentiable ℂ airyAiDeriv := fun z =>
  (hasDerivAt_airyAiDeriv z).differentiableAt

/-- On the real line all moments are real: the mirror `s ↦ -s` conjugates the integrand. -/
theorem conj_airyMoment_ofReal (n : ℕ) (η x : ℝ) :
    conj (airyMoment n η x) = airyMoment n η x := by
  rw [airyMoment, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have e1 : conj (I * (s + η * I)) = I * ((-s : ℝ) + η * I) := by
    simp only [map_mul, map_add, conj_I, conj_ofReal]
    push_cast
    linear_combination -(η : ℂ) * I_sq + (η : ℂ) * I_sq
  have e2 : conj (airyIntegrand x (s + η * I)) = airyIntegrand x ((-s : ℝ) + η * I) := by
    unfold airyIntegrand
    rw [← exp_conj]
    congr 1
    simp only [map_mul, map_add, map_div₀, map_pow, conj_I, conj_ofReal, map_ofNat]
    push_cast
    ring
  beta_reduce
  rw [map_mul, map_pow, e1, e2]

/-- **`Ai` is real on the real line.** -/
theorem airyAi_ofReal_im (x : ℝ) : (airyAi x).im = 0 := by
  have h : conj (airyAi x) = airyAi x := by
    rw [airyAi, map_mul, conj_airyMoment_ofReal, map_inv₀, map_mul, conj_ofReal, map_ofNat]
  exact conj_eq_iff_im.1 h

theorem airyAiDeriv_ofReal_im (x : ℝ) : (airyAiDeriv x).im = 0 := by
  have h : conj (airyAiDeriv x) = airyAiDeriv x := by
    rw [airyAiDeriv, map_mul, conj_airyMoment_ofReal, map_inv₀, map_mul, conj_ofReal, map_ofNat]
  exact conj_eq_iff_im.1 h

end PhysicsMath.Mathematics
