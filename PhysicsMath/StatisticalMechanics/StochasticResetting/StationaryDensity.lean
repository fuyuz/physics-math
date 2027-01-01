module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The stationary density of diffusion with resetting

A particle that diffuses on the line with the coefficient `D` and is put back to `x₀` at the rate
`r` has the stationary density `p x = (α/2) e^{-α|x - x₀|}` with `α = √(r/D)`. It is normalized and
solves `D p'' - r p + r δ(x - x₀) = 0` against test functions. It is not an equilibrium: the
diffusive current `-D p'` points away from `x₀` everywhere. Without resetting no stationary density
exists.

## Physical assumptions
The Fokker–Planck equation of diffusion with resetting, `∂ₜp = D p'' - r p + r δ(x - x₀)`, is the
input; its stationary weak form is what the results speak about.

## Main definitions
- `resetDensity`

## Main results
- `integral_resetDensity`: it is normalized
- `integral_resetDensity_mul_generator`: it is stationary
- `current_resetDensity_pos`: it carries a current
- `not_exists_stationary_density_of_diffusion`

## Not covered
Uniqueness of the stationary density for `r > 0`, and the relaxation to it.

## References
- M. R. Evans, S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. **106**,
  160601 (2011)
- M. R. Evans, S. N. Majumdar, G. Schehr, *Stochastic resetting and applications*, J. Phys. A
  **53**, 193001 (2020)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticResetting

variable {α x₀ : ℝ}

/-- The density `(α/2) e^{-α|x - x₀|}`. -/
noncomputable def resetDensity (α x₀ x : ℝ) : ℝ := α / 2 * exp (-(α * |x - x₀|))

/-- **The density is normalized.** -/
theorem integral_resetDensity (hα : 0 < α) : ∫ x, resetDensity α x₀ x = 1 := by
  unfold resetDensity
  rw [integral_sub_right_eq_self (fun y => α / 2 * exp (-(α * |y|))) x₀, integral_const_mul,
    integral_comp_abs (f := fun y => exp (-(α * y)))]
  simp only [← neg_mul]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hα), mul_zero, exp_zero, neg_div_neg_eq]
  field_simp

private theorem continuous_resetDensity : Continuous (resetDensity α x₀) := by
  unfold resetDensity
  fun_prop

/-- The half line: `∫₀^∞ e^{-αy} (ψ'' - α² ψ) = -ψ'(0) - α ψ(0)` for `ψ` of compact support. -/
private theorem integral_Ioi_exp_mul_sub (α : ℝ) {ψ ψ' ψ'' : ℝ → ℝ}
    (hd1 : ∀ y, HasDerivAt ψ (ψ' y) y) (hd2 : ∀ y, HasDerivAt ψ' (ψ'' y) y)
    (hcψ'' : Continuous ψ'') (hsψ : HasCompactSupport ψ) (hsψ' : HasCompactSupport ψ')
    (hsψ'' : HasCompactSupport ψ'') :
    ∫ y in Ioi 0, exp (-α * y) * (ψ'' y - α ^ 2 * ψ y) = -ψ' 0 - α * ψ 0 := by
  have hcψ : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hd1 y).continuousAt
  set G : ℝ → ℝ := fun y => exp (-α * y) * (ψ' y + α * ψ y) with hG
  have hGd : ∀ y, HasDerivAt G (exp (-α * y) * (ψ'' y - α ^ 2 * ψ y)) y := fun y => by
    refine (((hasDerivAt_id y).const_mul (-α)).exp.mul
      ((hd2 y).add ((hd1 y).const_mul α))).congr_deriv ?_
    simp only [Pi.add_apply, id_eq]
    ring
  have hGs : HasCompactSupport G :=
    (hsψ'.add (hsψ.mul_left (f := fun _ => α))).mul_left
  have hGi : IntegrableOn (fun y => exp (-α * y) * (ψ'' y - α ^ 2 * ψ y)) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hsψ''.sub (hsψ.mul_left (f := fun _ => α ^ 2))).mul_left).integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hGd y) hGi
    (hGs.is_zero_at_infty.mono_left atTop_le_cocompact)]
  simp only [hG, mul_zero, exp_zero, one_mul]
  ring

/-- **The density is stationary**: for every test function `φ`,
`∫ p (D φ'' - r φ) + r φ(x₀) = 0` with `r = D α²`. This is the weak form of
`D p'' - r p + r δ(x - x₀) = 0`. -/
theorem integral_resetDensity_mul_generator (α D : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    (∫ x, resetDensity α x₀ x * (D * deriv (deriv φ) x - D * α ^ 2 * φ x))
      + D * α ^ 2 * φ x₀ = 0 := by
  -- Shift the resetting point to the origin.
  set ψ : ℝ → ℝ := fun y => φ (y + x₀) with hψ
  set ψ' : ℝ → ℝ := fun y => deriv φ (y + x₀) with hψ'
  set ψ'' : ℝ → ℝ := fun y => deriv (deriv φ) (y + x₀) with hψ''
  have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.1 hφ).2.2
  have hd1 : ∀ y, HasDerivAt ψ (ψ' y) y := fun y =>
    ((hφ.differentiable two_ne_zero).differentiableAt.hasDerivAt).comp_add_const y x₀
  have hd2 : ∀ y, HasDerivAt ψ' (ψ'' y) y := fun y =>
    ((h1.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp_add_const y x₀
  have hsψ : HasCompactSupport ψ := hsupp.comp_homeomorph (Homeomorph.addRight x₀)
  have hsψ' : HasCompactSupport ψ' := hsupp.deriv.comp_homeomorph (Homeomorph.addRight x₀)
  have hsψ'' : HasCompactSupport ψ'' := hsupp.deriv.deriv.comp_homeomorph (Homeomorph.addRight x₀)
  have hcψ : Continuous ψ := hφ.continuous.comp (continuous_add_const x₀)
  have hcψ' : Continuous ψ' := h1.continuous.comp (continuous_add_const x₀)
  have hcψ'' : Continuous ψ'' :=
    (h1.continuous_deriv le_rfl).comp (continuous_add_const x₀)
  set F : ℝ → ℝ := fun y => ψ'' y - α ^ 2 * ψ y with hF
  have hint : ∀ c : ℝ, Integrable fun y => exp (c * |y|) * F y := fun c => by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hsψ''.sub (hsψ.mul_left (f := fun _ => α ^ 2))).mul_left
  -- The two half lines.
  have hright : ∫ y in Ioi 0, exp (-α * y) * F y = -ψ' 0 - α * ψ 0 :=
    integral_Ioi_exp_mul_sub α hd1 hd2 hcψ'' hsψ hsψ' hsψ''
  have hleft : ∫ y in Iic 0, exp (α * y) * F y = ψ' 0 - α * ψ 0 := by
    have h := integral_Ioi_exp_mul_sub α (ψ := fun y => ψ (-y)) (ψ' := fun y => -ψ' (-y))
      (ψ'' := fun y => ψ'' (-y))
      (fun y => ((hd1 (-y)).comp y (hasDerivAt_neg y)).congr_deriv (mul_neg_one _))
      (fun y => (((hd2 (-y)).comp y (hasDerivAt_neg y)).fun_neg).congr_deriv (by ring))
      (hcψ''.comp continuous_neg)
      (hsψ.comp_homeomorph (Homeomorph.neg ℝ)) (hsψ'.comp_homeomorph (Homeomorph.neg ℝ)).neg
      (hsψ''.comp_homeomorph (Homeomorph.neg ℝ))
    rw [neg_zero, neg_neg] at h
    rw [← h, ← neg_zero, ← integral_comp_neg_Iic]
    simp only [neg_neg, neg_mul_neg, hF, neg_zero]
  have hwhole : ∫ y, exp (-α * |y|) * F y = -(2 * α * ψ 0) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (hint (-α)).integrableOn
      (hint (-α)).integrableOn]
    have e1 : ∫ y in Iic 0, exp (-α * |y|) * F y = ∫ y in Iic 0, exp (α * y) * F y :=
      setIntegral_congr_fun measurableSet_Iic fun y hy => by
        rw [mem_Iic] at hy
        simp only [abs_of_nonpos hy, neg_mul_neg]
    have e2 : ∫ y in Ioi 0, exp (-α * |y|) * F y = ∫ y in Ioi 0, exp (-α * y) * F y :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => by
        rw [mem_Ioi] at hy
        simp only [abs_of_pos hy]
    rw [e1, e2, hleft, hright]
    ring
  have hshift : ∫ x, resetDensity α x₀ x * (D * deriv (deriv φ) x - D * α ^ 2 * φ x)
      = α / 2 * D * ∫ y, exp (-α * |y|) * F y := by
    rw [← integral_add_right_eq_self
      (fun x => resetDensity α x₀ x * (D * deriv (deriv φ) x - D * α ^ 2 * φ x)) x₀,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [resetDensity, add_sub_cancel_right, hF, hψ, hψ'', neg_mul]
    ring
  have h0 : ψ 0 = φ x₀ := by simp only [hψ, zero_add]
  rw [hshift, hwhole, h0]
  ring

/-- **Not an equilibrium**: for `D > 0` the current `-D p'` points away from the resetting point
everywhere. -/
theorem current_resetDensity_pos (hα : 0 < α) {D x : ℝ} (hD : 0 < D) (hx : x ≠ x₀) :
    ∃ p', HasDerivAt (resetDensity α x₀) p' x ∧ 0 < (x - x₀) * (-D * p') := by
  have habs : HasDerivAt (fun y => |y - x₀|) (SignType.sign (x - x₀) : ℝ) x :=
    (hasDerivAt_abs (sub_ne_zero.2 hx)).comp_sub_const x x₀
  have h : HasDerivAt (resetDensity α x₀)
      (α / 2 * (exp (-(α * |x - x₀|)) * -(α * SignType.sign (x - x₀)))) x :=
    ((habs.const_mul α).neg.exp).const_mul (α / 2)
  refine ⟨_, h, ?_⟩
  have e : (x - x₀) * (-D * (α / 2 * (exp (-(α * |x - x₀|))
      * -(α * SignType.sign (x - x₀)))))
      = D * (α / 2) * exp (-(α * |x - x₀|)) * α
        * ((x - x₀) * SignType.sign (x - x₀)) := by ring
  rw [e, self_mul_sign]
  exact mul_pos (mul_pos (mul_pos (mul_pos hD (half_pos hα)) (exp_pos _)) hα)
    (abs_pos.2 (sub_ne_zero.2 hx))

/-- **Without resetting there is no stationary density**: a solution of `p'' = 0` on the line is
affine, and cannot have the integral `1`. -/
theorem not_exists_stationary_density_of_diffusion :
    ¬ ∃ p p' : ℝ → ℝ, (∀ x, HasDerivAt p (p' x) x) ∧ (∀ x, HasDerivAt p' 0 x)
      ∧ ∫ x, p x = 1 := by
  rintro ⟨p, p', h1, h2, hint⟩
  have hp : Integrable p := Integrable.of_integral_ne_zero (by rw [hint]; exact one_ne_zero)
  have hp' : ∀ x, p' x = p' 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (h2 y).differentiableAt) (fun y => (h2 y).deriv) x 0
  have haff : ∀ x, p x = p 0 + p' 0 * x := fun x => by
    have h : ∀ y, HasDerivAt (fun y => p y - p' 0 * y) 0 y := fun y => by
      refine ((h1 y).sub ((hasDerivAt_id y).const_mul (p' 0))).congr_deriv ?_
      rw [hp', mul_one, sub_self]
    have := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0
    simp only [mul_zero, sub_zero] at this
    linarith
  -- A difference of shifts is integrable, so the slope vanishes, and then so does the constant.
  have hslope : p' 0 = 0 := by
    have h := (hp.comp_add_right 1).sub hp
    have e : ((fun x => p (x + 1)) - p) = fun _ => p' 0 := by
      funext x
      rw [Pi.sub_apply, haff (x + 1), haff x]
      ring
    rw [e, integrable_const_iff] at h
    exact h.resolve_right fun hfin => by
      have := hfin.measure_univ_lt_top
      simp at this
  have hconst : p = fun _ => p 0 := funext fun x => by rw [haff, hslope, zero_mul, add_zero]
  rw [hconst, integral_const, Measure.real, Real.volume_univ, ENNReal.toReal_top,
    zero_smul] at hint
  exact zero_ne_one hint

end PhysicsMath.StatisticalMechanics.StochasticResetting
