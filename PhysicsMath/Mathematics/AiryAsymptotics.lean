module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import PhysicsMath.Mathematics.AiryFunction

/-!
# The function of Airy far from the origin

For `Re r > 0` the line of integration through the saddle gives

`Ai (r²) = e^{-(2/3) r³} / (2π) · ∫ e^{-r t²} cos (t³/3) dt`,

and hence the behaviour on every ray `z = x e^{iφ}` with `|φ| < π`:

`x^{1/4} e^{(2/3) z^{3/2}} Ai z → e^{-iφ/4} / (2√π)`.

No physical assumption is used.

## Main results
- `airyAi_sq_eq`, `airyAiDeriv_sq_eq`: the representation through the saddle
- `tendsto_airyAi_saddle`, `tendsto_airyAiDeriv_saddle`: the limits, with `x = q⁴`
- `tendsto_airyAi_ray`: the limit on a ray

## References
- H. Jeffreys, *On Certain Approximate Solutions of Linear Differential Equations of the Second
  Order*, Proc. Lond. Math. Soc. **s2-23**, 428 (1925)
-/

@[expose] public section

open MeasureTheory Complex Set Filter Topology
open scoped Real

namespace PhysicsMath.Mathematics

private theorem norm_cos_ofReal_le (a : ℝ) : ‖Complex.cos a‖ ≤ 1 := by
  rw [← ofReal_cos, norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one a

private theorem norm_sin_ofReal_le (a : ℝ) : ‖Complex.sin a‖ ≤ 1 := by
  rw [← ofReal_sin, norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one a

private theorem norm_gauss (r : ℂ) (t : ℝ) :
    ‖exp (-r * t ^ 2)‖ = Real.exp (-r.re * t ^ 2) := by
  rw [norm_exp]
  congr 1
  rw [← ofReal_pow, re_mul_ofReal, neg_re]

private theorem integrable_abs_mul_gauss {b : ℝ} (hb : 0 < b) :
    Integrable fun t : ℝ => |t| * Real.exp (-b * t ^ 2) := by
  refine (integrable_mul_exp_neg_mul_sq hb).norm.congr (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]

/-- The integrals `∫ e^{-r t²} g` converge for a continuous `g` of at most linear growth. -/
private theorem integrable_gauss_mul {r : ℂ} (hr : 0 < r.re) {g : ℝ → ℂ} (hg : Continuous g)
    {a b : ℝ} (hb : ∀ t, ‖g t‖ ≤ a + b * |t|) :
    Integrable fun t : ℝ => exp (-r * t ^ 2) * g t := by
  refine (((integrable_exp_neg_mul_sq hr).const_mul a).add
    ((integrable_abs_mul_gauss hr).const_mul b)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_gauss, Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (hb t) (Real.exp_nonneg _)).trans_eq ?_
  ring

private theorem integral_eq_zero_of_odd {f : ℝ → ℂ} (h : ∀ t, f (-t) = -f t) :
    ∫ t, f t = 0 := by
  have := integral_neg_eq_self f volume
  simp only [h, integral_neg] at this
  have h2 : (2 : ℂ) * ∫ t, f t = 0 := by linear_combination -this
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The line `Im w = Re r` passes through the saddle `w = i r`. -/
private theorem airyMoment_saddle (n : ℕ) (r : ℂ) :
    airyMoment n r.re (r ^ 2) = exp (-(2 / 3) * r ^ 3)
      * ∫ t : ℝ, (-r + I * t) ^ n * (exp (-r * t ^ 2) * exp (I * ((t ^ 3 / 3 : ℝ) : ℂ))) := by
  rw [← integral_const_mul, airyMoment]
  conv_rhs => rw [← integral_add_right_eq_self _ r.im]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have e : (s : ℂ) + (r.re : ℂ) * I = ((s + r.im : ℝ) : ℂ) + I * r := by
    conv_rhs => arg 2; arg 2; rw [← re_add_im r]
    push_cast
    linear_combination -(r.im : ℂ) * I_sq
  set t : ℝ := s + r.im
  have e1 : I * ((t : ℂ) + I * r) = -r + I * t := by linear_combination r * I_sq
  have e2 : airyIntegrand (r ^ 2) ((t : ℂ) + I * r)
      = exp (-(2 / 3) * r ^ 3) * (exp (-r * t ^ 2) * exp (I * ((t ^ 3 / 3 : ℝ) : ℂ))) := by
    rw [airyIntegrand, ← exp_add, ← exp_add]
    congr 1
    push_cast
    linear_combination (r * (t : ℂ) ^ 2 + 2 * r ^ 3 / 3 + I * (t : ℂ) * r ^ 2
      + I ^ 2 * r ^ 3 / 3) * I_sq
  change (I * (s + r.re * I)) ^ n * airyIntegrand (r ^ 2) (s + r.re * I)
    = exp (-(2 / 3) * r ^ 3)
      * ((-r + I * t) ^ n * (exp (-r * t ^ 2) * exp (I * ((t ^ 3 / 3 : ℝ) : ℂ))))
  rw [e, e1, e2]
  ring

private theorem exp_I_mul_ofReal (a : ℝ) :
    exp (I * a) = Complex.cos a + Complex.sin a * I := by
  rw [mul_comm, exp_mul_I]

/-- **The function of Airy through the saddle**:
`Ai (r²) = e^{-(2/3) r³}/(2π) ∫ e^{-r t²} cos (t³/3) dt` for `Re r > 0`. -/
theorem airyAi_sq_eq {r : ℂ} (hr : 0 < r.re) :
    airyAi (r ^ 2) = exp (-(2 / 3) * r ^ 3) * (2 * π : ℂ)⁻¹
      * ∫ t : ℝ, exp (-r * t ^ 2) * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ) := by
  rw [airyAi, airyMoment_line_eq 0 one_pos hr, airyMoment_saddle]
  have ic : Integrable fun t : ℝ => exp (-r * t ^ 2) * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ) :=
    integrable_gauss_mul hr (by fun_prop) (a := 1) (b := 0) fun t => by
      rw [zero_mul, add_zero]
      exact norm_cos_ofReal_le _
  have is : Integrable fun t : ℝ => exp (-r * t ^ 2) * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ) :=
    integrable_gauss_mul hr (by fun_prop) (a := 1) (b := 0) fun t => by
      rw [zero_mul, add_zero]
      exact norm_sin_ofReal_le _
  have e : ∀ t : ℝ,
      (-r + I * t) ^ 0 * (exp (-r * t ^ 2) * exp (I * ((t ^ 3 / 3 : ℝ) : ℂ)))
        = exp (-r * t ^ 2) * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ)
          + I * (exp (-r * t ^ 2) * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ)) := fun t => by
    rw [exp_I_mul_ofReal]
    ring
  have odd : ∫ t : ℝ, exp (-r * t ^ 2) * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ) = 0 :=
    integral_eq_zero_of_odd fun t => by
      have h : ((-t) ^ 3 / 3 : ℝ) = -(t ^ 3 / 3) := by ring
      rw [h, ofReal_neg, ofReal_neg, Complex.sin_neg, neg_sq]
      ring
  simp only [e]
  rw [integral_add ic (is.const_mul I), integral_const_mul, odd, mul_zero, add_zero]
  ring

/-- The derivative through the saddle. -/
theorem airyAiDeriv_sq_eq {r : ℂ} (hr : 0 < r.re) :
    airyAiDeriv (r ^ 2) = exp (-(2 / 3) * r ^ 3) * (2 * π : ℂ)⁻¹
      * ∫ t : ℝ, exp (-r * t ^ 2)
        * (-r * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ) - t * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ)) := by
  rw [airyAiDeriv, airyMoment_line_eq 1 one_pos hr, airyMoment_saddle]
  have bound : ∀ (c d : ℂ), ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → ∀ (u v : ℂ),
      ‖u * c + v * d‖ ≤ ‖u‖ + ‖v‖ := fun c d hc hd u v => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_of_le_one_right (norm_nonneg _) hc
    · exact mul_le_of_le_one_right (norm_nonneg _) hd
  have nt : ∀ t : ℝ, ‖(t : ℂ)‖ = |t| := fun t => by rw [norm_real, Real.norm_eq_abs]
  have i1 : Integrable fun t : ℝ => exp (-r * t ^ 2)
      * (-r * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ) + (-t : ℂ) * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ)) :=
    integrable_gauss_mul hr (by fun_prop) (a := ‖r‖) (b := 1) fun t => by
      refine (bound _ _ (norm_cos_ofReal_le _) (norm_sin_ofReal_le _) _ _).trans_eq ?_
      rw [norm_neg, norm_neg, nt, one_mul]
  have i2 : Integrable fun t : ℝ => exp (-r * t ^ 2)
      * ((t : ℂ) * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ) + -r * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ)) :=
    integrable_gauss_mul hr (by fun_prop) (a := ‖r‖) (b := 1) fun t => by
      refine (bound _ _ (norm_cos_ofReal_le _) (norm_sin_ofReal_le _) _ _).trans_eq ?_
      rw [norm_neg, nt, one_mul, add_comm]
  have e : ∀ t : ℝ,
      (-r + I * t) ^ 1 * (exp (-r * t ^ 2) * exp (I * ((t ^ 3 / 3 : ℝ) : ℂ)))
        = exp (-r * t ^ 2) * (-r * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ)
            + (-t : ℂ) * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ))
          + I * (exp (-r * t ^ 2) * ((t : ℂ) * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ)
            + -r * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ))) := fun t => by
    rw [exp_I_mul_ofReal]
    linear_combination
      (t : ℂ) * exp (-r * t ^ 2) * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ) * I_sq
  have odd : ∫ t : ℝ, exp (-r * t ^ 2) * ((t : ℂ) * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ)
      + -r * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ)) = 0 :=
    integral_eq_zero_of_odd fun t => by
      have h : ((-t) ^ 3 / 3 : ℝ) = -(t ^ 3 / 3) := by ring
      rw [h, ofReal_neg, ofReal_neg, Complex.sin_neg, Complex.cos_neg, neg_sq]
      ring
  simp only [e]
  rw [integral_add i1 (i2.const_mul I), integral_const_mul, odd, mul_zero, add_zero]
  simp only [neg_mul, ← sub_eq_add_neg]
  ring

private theorem integral_gauss_scale (g : ℝ → ℂ) {q : ℝ} (hq : 0 < q) :
    ∫ t, g t = (q : ℂ)⁻¹ * ∫ u, g (q⁻¹ * u) := by
  rw [Measure.integral_comp_mul_left, inv_inv, abs_of_pos hq, real_smul, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.2 hq.ne'), one_mul]

private theorem tendsto_scaled (u : ℝ) :
    Tendsto (fun q : ℝ => (((q⁻¹ * u) ^ 3 / 3 : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun q : ℝ => (q⁻¹ * u) ^ 3 / 3) atTop (𝓝 ((0 * u) ^ 3 / 3)) :=
    ((tendsto_inv_atTop_zero.mul_const u).pow 3).div_const 3
  rw [zero_mul, zero_pow three_ne_zero, zero_div] at h
  have h' := (continuous_ofReal.tendsto (0 : ℝ)).comp h
  rwa [ofReal_zero] at h'

private theorem re_sq_mul {c : ℂ} (hc : 0 < c.re) {q : ℝ} (hq : 0 < q) :
    0 < ((q : ℂ) ^ 2 * c).re := by
  rw [← ofReal_pow, re_ofReal_mul]
  exact mul_pos (pow_pos hq 2) hc

private theorem exp_scaled (c : ℂ) {q : ℝ} (hq : q ≠ 0) (u : ℝ) :
    exp (-((q : ℂ) ^ 2 * c) * ((q⁻¹ * u : ℝ) : ℂ) ^ 2) = exp (-c * u ^ 2) := by
  congr 1
  have : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq
  push_cast
  field_simp

private theorem exp_mul_cancel (c : ℂ) (q : ℝ) :
    exp (2 / 3 * (q : ℂ) ^ 6 * c ^ 3) * exp (-(2 / 3) * ((q : ℂ) ^ 2 * c) ^ 3) = 1 := by
  rw [← exp_add]
  have e : 2 / 3 * (q : ℂ) ^ 6 * c ^ 3 + -(2 / 3) * ((q : ℂ) ^ 2 * c) ^ 3 = 0 := by ring
  rw [e, exp_zero]

/-- **The limit through the saddle**: `q e^{(2/3) q⁶c³} Ai (q⁴c²) → √(π/c)/(2π)` for
`q → ∞` and `Re c > 0`. -/
theorem tendsto_airyAi_saddle {c : ℂ} (hc : 0 < c.re) :
    Tendsto (fun q : ℝ => q * exp (2 / 3 * (q : ℂ) ^ 6 * c ^ 3) * airyAi ((q : ℂ) ^ 4 * c ^ 2))
      atTop (𝓝 ((2 * π : ℂ)⁻¹ * (π / c) ^ (1 / 2 : ℂ))) := by
  have lim : Tendsto (fun q : ℝ => ∫ u : ℝ, exp (-c * u ^ 2)
      * Complex.cos (((q⁻¹ * u) ^ 3 / 3 : ℝ) : ℂ)) atTop (𝓝 (∫ u : ℝ, exp (-c * u ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => Real.exp (-c.re * u ^ 2))
      (Eventually.of_forall fun q => Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun q => Eventually.of_forall fun u => ?_)
      (integrable_exp_neg_mul_sq hc) (Eventually.of_forall fun u => ?_)
    · rw [norm_mul, norm_gauss]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (norm_cos_ofReal_le _)
    · have := ((continuous_cos.tendsto 0).comp (tendsto_scaled u)).const_mul (exp (-c * u ^ 2))
      rwa [Complex.cos_zero, mul_one] at this
  rw [← integral_gaussian_complex hc]
  refine (lim.const_mul (2 * π : ℂ)⁻¹).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : (q : ℂ) ^ 4 * c ^ 2 = ((q : ℂ) ^ 2 * c) ^ 2 := by ring
  conv_rhs => rw [e, airyAi_sq_eq (re_sq_mul hc hq), integral_gauss_scale _ hq]
  simp only [exp_scaled c hq.ne']
  have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  set J := ∫ u : ℝ, exp (-c * u ^ 2) * Complex.cos (((q⁻¹ * u) ^ 3 / 3 : ℝ) : ℂ)
  set E₁ := exp (2 / 3 * (q : ℂ) ^ 6 * c ^ 3) with hE₁
  set E₂ := exp (-(2 / 3) * ((q : ℂ) ^ 2 * c) ^ 3) with hE₂
  have h : E₁ * E₂ = 1 := exp_mul_cancel c q
  have r : (q : ℂ) * E₁ * (E₂ * (2 * π : ℂ)⁻¹ * ((q : ℂ)⁻¹ * J))
      = ((q : ℂ) * (q : ℂ)⁻¹) * (E₁ * E₂) * ((2 * π : ℂ)⁻¹ * J) := by ring
  rw [r, mul_inv_cancel₀ hq', h, one_mul, one_mul]

/-- **The limit of the derivative**: `q⁻¹ e^{(2/3) q⁶c³} Ai' (q⁴c²) → -c √(π/c)/(2π)`. -/
theorem tendsto_airyAiDeriv_saddle {c : ℂ} (hc : 0 < c.re) :
    Tendsto (fun q : ℝ => (q : ℂ)⁻¹ * exp (2 / 3 * (q : ℂ) ^ 6 * c ^ 3)
        * airyAiDeriv ((q : ℂ) ^ 4 * c ^ 2))
      atTop (𝓝 (-c * ((2 * π : ℂ)⁻¹ * (π / c) ^ (1 / 2 : ℂ)))) := by
  set F : ℝ → ℝ → ℂ := fun q u => exp (-c * u ^ 2)
    * (-c * Complex.cos (((q⁻¹ * u) ^ 3 / 3 : ℝ) : ℂ)
      - ((q⁻¹ : ℝ) : ℂ) ^ 3 * u * Complex.sin (((q⁻¹ * u) ^ 3 / 3 : ℝ) : ℂ)) with hF
  have lim : Tendsto (fun q : ℝ => ∫ u, F q u) atTop
      (𝓝 (∫ u : ℝ, exp (-c * u ^ 2) * -c)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => ‖c‖ * Real.exp (-c.re * u ^ 2) + |u| * Real.exp (-c.re * u ^ 2))
      (Eventually.of_forall fun q => Continuous.aestronglyMeasurable (by fun_prop)) ?_
      (((integrable_exp_neg_mul_sq hc).const_mul _).add (integrable_abs_mul_gauss hc))
      (Eventually.of_forall fun u => ?_)
    · filter_upwards [eventually_ge_atTop 1] with q hq
      refine Eventually.of_forall fun u => ?_
      have hq0 : 0 < q := one_pos.trans_le hq
      have h1 : ‖((q⁻¹ : ℝ) : ℂ) ^ 3‖ ≤ 1 := by
        rw [norm_pow, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hq0.le)]
        exact pow_le_one₀ (inv_nonneg.2 hq0.le) (inv_le_one_of_one_le₀ hq)
      rw [hF, norm_mul, norm_gauss, ← add_mul, mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
        (Real.exp_nonneg _)
      · rw [norm_mul, norm_neg]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_cos_ofReal_le _)
      · rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs u]
        exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))
          (norm_sin_ofReal_le _)).trans (mul_le_of_le_one_left (abs_nonneg _) h1)
    · have h1 := (continuous_cos.tendsto 0).comp (tendsto_scaled u)
      have h2 := (continuous_sin.tendsto 0).comp (tendsto_scaled u)
      have h3 : Tendsto (fun q : ℝ => ((q⁻¹ : ℝ) : ℂ) ^ 3) atTop (𝓝 0) := by
        have := ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).pow 3
        simpa [Function.comp_def] using this
      have := ((h1.const_mul (-c)).sub ((h3.mul_const (u : ℂ)).mul h2)).const_mul
        (exp (-c * u ^ 2))
      rwa [Complex.cos_zero, Complex.sin_zero, mul_one, mul_zero, sub_zero] at this
  rw [integral_mul_const, integral_gaussian_complex hc] at lim
  have e0 : -c * ((2 * π : ℂ)⁻¹ * (π / c) ^ (1 / 2 : ℂ))
      = (2 * π : ℂ)⁻¹ * ((π / c) ^ (1 / 2 : ℂ) * -c) := by ring
  rw [e0]
  refine (lim.const_mul (2 * π : ℂ)⁻¹).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have e : (q : ℂ) ^ 4 * c ^ 2 = ((q : ℂ) ^ 2 * c) ^ 2 := by ring
  have hi : (∫ t : ℝ, exp (-((q : ℂ) ^ 2 * c) * t ^ 2)
      * (-((q : ℂ) ^ 2 * c) * Complex.cos ((t ^ 3 / 3 : ℝ) : ℂ)
        - t * Complex.sin ((t ^ 3 / 3 : ℝ) : ℂ))) = q * ∫ u, F q u := by
    rw [integral_gauss_scale _ hq, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [exp_scaled c hq.ne', hF]
    push_cast
    field_simp
  rw [e, airyAiDeriv_sq_eq (re_sq_mul hc hq), hi]
  set J := ∫ u, F q u
  set E₁ := exp (2 / 3 * (q : ℂ) ^ 6 * c ^ 3) with hE₁
  set E₂ := exp (-(2 / 3) * ((q : ℂ) ^ 2 * c) ^ 3) with hE₂
  have h : E₁ * E₂ = 1 := exp_mul_cancel c q
  have r : (q : ℂ)⁻¹ * E₁ * (E₂ * (2 * π : ℂ)⁻¹ * ((q : ℂ) * J))
      = ((q : ℂ)⁻¹ * (q : ℂ)) * (E₁ * E₂) * ((2 * π : ℂ)⁻¹ * J) := by ring
  rw [r, inv_mul_cancel₀ hq', h, one_mul, one_mul]

/-- **The function of Airy on a ray** `z = x e^{iφ}`, `|φ| < π`:
`x^{1/4} e^{(2/3) z^{3/2}} Ai z → e^{-iφ/4}/(2√π)`. -/
theorem tendsto_airyAi_ray {φ : ℝ} (h₁ : -π < φ) (h₂ : φ < π) :
    Tendsto (fun x : ℝ => ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ)
        * exp (2 / 3 * (x * exp (φ * I)) ^ (3 / 2 : ℂ)) * airyAi (x * exp (φ * I)))
      atTop (𝓝 (exp (-(φ / 4) * I) / (2 * √π))) := by
  set c : ℂ := exp ((φ / 2 : ℝ) * I) with hc
  have hcre : 0 < c.re := by
    rw [hc, exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hlim : (2 * π : ℂ)⁻¹ * (π / c) ^ (1 / 2 : ℂ) = exp (-(φ / 4) * I) / (2 * √π) := by
    have e : (π / c) = exp ((Real.log π : ℂ) + (-(φ / 2) : ℝ) * I) := by
      rw [exp_add, ← ofReal_exp, Real.exp_log Real.pi_pos, hc, div_eq_mul_inv, ← exp_neg]
      congr 2
      push_cast
      ring
    have hlog : log (π / c) = (Real.log π : ℂ) + (-(φ / 2) : ℝ) * I := by
      rw [e, log_exp] <;> simp <;> linarith [Real.pi_pos]
    have hs : exp ((Real.log π : ℂ) * (1 / 2)) = (√π : ℂ) := by
      have h : Real.exp (Real.log π * (1 / 2)) = √π := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
      rw [← h, ofReal_exp]
      push_cast
      rfl
    have h0 : π / c ≠ 0 := e ▸ exp_ne_zero _
    rw [cpow_def_of_ne_zero h0, hlog, add_mul, exp_add, hs]
    have e2 : ((-(φ / 2) : ℝ) : ℂ) * I * (1 / 2) = -(φ / 4) * I := by
      push_cast
      ring
    rw [e2]
    have hπ : (√π : ℂ) ^ 2 = π := by
      rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    have hs0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    rw [hπ]
  rw [← hlim]
  refine ((tendsto_airyAi_saddle hcre).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  set q : ℝ := x ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hx _
  have hq4 : q ^ 4 = x := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hc2 : c ^ 2 = exp (φ * I) := by
    rw [hc, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hz : (x : ℂ) * exp (φ * I) = (q : ℂ) ^ 4 * c ^ 2 := by
    rw [hc2, ← ofReal_pow, hq4]
  have h32 : ((x : ℂ) * exp (φ * I)) ^ (3 / 2 : ℂ) = (q : ℂ) ^ 6 * c ^ 3 := by
    have e : (x : ℂ) * exp (φ * I) = exp ((Real.log x : ℂ) + φ * I) := by
      rw [exp_add, ← ofReal_exp, Real.exp_log hx]
    have hlog : log (x * exp (φ * I)) = (Real.log x : ℂ) + φ * I := by
      rw [e, log_exp] <;> simp [h₁, h₂.le]
    have hq6 : exp ((Real.log x : ℂ) * (3 / 2)) = (q : ℂ) ^ 6 := by
      have h : Real.exp (Real.log x * (3 / 2)) = q ^ 6 := by
        rw [← hq4, Real.log_pow, ← Real.exp_log (pow_pos hq0 6), Real.log_pow]
        congr 1
        push_cast
        ring
      rw [← ofReal_pow, ← h, ofReal_exp]
      push_cast
      rfl
    have hc3 : exp ((φ : ℂ) * I * (3 / 2)) = c ^ 3 := by
      rw [hc, ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [cpow_def_of_ne_zero (e ▸ exp_ne_zero _), hlog, add_mul, exp_add, hq6, hc3]
  change (q : ℂ) * exp (2 / 3 * (q : ℂ) ^ 6 * c ^ 3) * airyAi ((q : ℂ) ^ 4 * c ^ 2)
    = (q : ℂ) * exp (2 / 3 * (x * exp (φ * I)) ^ (3 / 2 : ℂ)) * airyAi (x * exp (φ * I))
  rw [h32, hz, mul_assoc (2 / 3 : ℂ)]

end PhysicsMath.Mathematics
