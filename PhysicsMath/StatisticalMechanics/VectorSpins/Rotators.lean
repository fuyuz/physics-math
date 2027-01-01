module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.PeriodicContourShift
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Density

/-!
# Plane rotators: the bound of McBryan and Spencer

Angles `θ_x` on the sites of a finite graph, with the energy
`-∑_b J_b cos (θ_{s b} - θ_{t b} + δ_b)` and `J_b ≥ 0`. The integrand of the canonical state is
entire and periodic in every angle, so the contour of each angle may be shifted by `i a_x` for
**any** real function `a` on the sites. This gives

`|⟨cos (θ_x - θ_y + γ)⟩| ≤ exp (-(a_x - a_y) + β ∑_b J_b (cosh (a_{s b} - a_{t b}) - 1))`.

A good choice of `a` shows the decay of the correlations (`LowDimensions.lean`). The offsets `δ_b`
are needed for the reduction of spins with more components (`NComponents.lean`).

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`): the state is the canonical
  density `exp (-β H) / Z`.

The energy of the rotators is an input that describes the system.

## Main definitions
- `rotatorEnergy s t J δ θ`, `rotatorMean s t J δ β f`

## Main results
- `abs_rotatorMean_cos_le`: **the bound of McBryan and Spencer**

## References
- O. A. McBryan, T. Spencer, *On the decay of correlations in SO(n)-symmetric ferromagnets*, Commun.
  Math. Phys. **53**, 299 (1977)
-/

@[expose] public section

open MeasureTheory Real Finset

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.StatisticalMechanics.GrandCanonical PhysicsMath.Mathematics

variable {V B : Type*} [Fintype V] [Fintype B]

/-- The energy `-∑_b J_b cos (θ_{s b} - θ_{t b} + δ_b)` of plane rotators. -/
noncomputable def rotatorEnergy (s t : B → V) (J δ : B → ℝ) (θ : V → ℝ) : ℝ :=
  -∑ b, J b * cos (θ (s b) - θ (t b) + δ b)

/-- The expectation value of `f` in the canonical state of plane rotators, every angle running
over `(0, 2π]`. -/
noncomputable def rotatorMean (s t : B → V) (J δ : B → ℝ) (β : ℝ) (f : (V → ℝ) → ℝ) : ℝ :=
  expectation (Measure.pi fun _ : V => periodVolume)
    (gibbsDensity (Measure.pi fun _ : V => periodVolume) (rotatorEnergy s t J δ) β) f

variable {s t : B → V} {J δ : B → ℝ}

omit [Fintype V] in
theorem continuous_rotatorEnergy : Continuous (rotatorEnergy s t J δ) := by
  unfold rotatorEnergy
  fun_prop

/-! ### The integrand in complex angles -/

/-- The integrand `exp (i (z_x - z_y + γ) + ∑_b J_b cos (z_{s b} - z_{t b} + δ_b))`, an entire
function of the angles. -/
private noncomputable def rotatorIntegrand (s t : B → V) (J δ : B → ℝ) (x y : V) (γ : ℝ)
    (z : V → ℂ) : ℂ :=
  Complex.exp (Complex.I * (z x - z y + γ) + ∑ b, (J b : ℂ) * Complex.cos (z (s b) - z (t b) + δ b))

private theorem differentiable_rotatorIntegrand (x y : V) (γ : ℝ) :
    Differentiable ℂ (rotatorIntegrand s t J δ x y γ) := by
  unfold rotatorIntegrand
  fun_prop

omit [Fintype V] in
/-- The integrand has the period `2π` in every angle. -/
private theorem rotatorIntegrand_add_int_mul (x y : V) (γ : ℝ) (z : V → ℂ) (n : V → ℤ) :
    rotatorIntegrand s t J δ x y γ (fun u => z u + n u * (2 * π))
      = rotatorIntegrand s t J δ x y γ z := by
  have hcos : ∀ b, Complex.cos (z (s b) + n (s b) * (2 * π)
        - (z (t b) + n (t b) * (2 * π)) + δ b) = Complex.cos (z (s b) - z (t b) + δ b) := by
    intro b
    rw [← Complex.cos_add_int_mul_two_pi (z (s b) - z (t b) + δ b) (n (s b) - n (t b))]
    congr 1
    push_cast
    ring
  have e : Complex.I * (z x + n x * (2 * π) - (z y + n y * (2 * π)) + γ)
      = Complex.I * (z x - z y + γ) + (n x - n y : ℤ) * (2 * π * Complex.I) := by
    push_cast
    ring
  unfold rotatorIntegrand
  simp only [hcos, e]
  rw [add_right_comm, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [Fintype V] in
/-- On the real angles the real part of the integrand is the observable times the Boltzmann
factor. -/
private theorem re_rotatorIntegrand_ofReal (x y : V) (γ : ℝ) (θ : V → ℝ) :
    (rotatorIntegrand s t J δ x y γ fun v => θ v).re
      = cos (θ x - θ y + γ) * exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b)) := by
  have e : (rotatorIntegrand s t J δ x y γ fun v => θ v)
      = exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b))
        * Complex.exp ((θ x - θ y + γ : ℝ) * Complex.I) := by
    rw [rotatorIntegrand, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]

private theorem re_cos_add_mul_I (u α : ℝ) :
    (Complex.cos (u + α * Complex.I)).re = cos u * cosh α := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, sub_self]

private theorem cos_mul_cosh_le (u α : ℝ) : cos u * cosh α ≤ cos u + (cosh α - 1) := by
  linear_combination mul_nonneg (sub_nonneg.2 (cos_le_one u)) (sub_nonneg.2 (one_le_cosh α))

omit [Fintype V] in
/-- The modulus of the integrand on the contour shifted by `i a`. -/
private theorem norm_rotatorIntegrand_shift_le (hJ : ∀ b, 0 ≤ J b) (a : V → ℝ) (x y : V) (γ : ℝ)
    (θ : V → ℝ) :
    ‖rotatorIntegrand s t J δ x y γ (fun v => θ v + a v * Complex.I)‖
      ≤ exp (-(a x - a y) + ∑ b, J b * (cosh (a (s b) - a (t b)) - 1))
        * exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b)) := by
  have hre : (Complex.I * ((θ x + a x * Complex.I) - (θ y + a y * Complex.I) + γ)
        + ∑ b, (J b : ℂ) * Complex.cos ((θ (s b) + a (s b) * Complex.I)
          - (θ (t b) + a (t b) * Complex.I) + δ b)).re
      = -(a x - a y) + ∑ b, J b * (cos (θ (s b) - θ (t b) + δ b)
        * cosh (a (s b) - a (t b))) := by
    rw [Complex.add_re, Complex.re_sum]
    congr 1
    · simp
    · refine sum_congr rfl fun b _ => ?_
      have e : (θ (s b) + a (s b) * Complex.I) - (θ (t b) + a (t b) * Complex.I) + δ b
          = ((θ (s b) - θ (t b) + δ b : ℝ) : ℂ)
            + ((a (s b) - a (t b) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e, Complex.re_ofReal_mul, re_cos_add_mul_I]
  rw [rotatorIntegrand, Complex.norm_exp, hre, ← exp_add, exp_le_exp, add_assoc,
    ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  rw [← mul_add, add_comm (cosh _ - 1)]
  exact mul_le_mul_of_nonneg_left (cos_mul_cosh_le _ _) (hJ b)

/-! ### The bound -/

/-- **The shifted contour**: the Boltzmann integral of `cos (θ_x - θ_y + γ)` is bounded by the
Boltzmann integral of `1` times the factor of McBryan and Spencer. -/
theorem abs_integral_cos_mul_rotator_le (hJ : ∀ b, 0 ≤ J b) (a : V → ℝ) (x y : V) (γ : ℝ) :
    |∫ θ, cos (θ x - θ y + γ) * exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b))
        ∂Measure.pi (fun _ : V => periodVolume)|
      ≤ exp (-(a x - a y) + ∑ b, J b * (cosh (a (s b) - a (t b)) - 1))
        * ∫ θ, exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b))
          ∂Measure.pi (fun _ : V => periodVolume) := by
  classical
  set F := rotatorIntegrand s t J δ x y γ with hF
  have hFd : Differentiable ℂ F := differentiable_rotatorIntegrand x y γ
  have hd : ∀ (v : V) (z : V → ℂ), Differentiable ℂ fun w => F (Function.update z v w) :=
    fun v z => hFd.comp fun w => (hasFDerivAt_update z w).differentiableAt
  have hp : ∀ (v : V) (z : V → ℂ),
      Function.Periodic (fun w => F (Function.update z v w)) (2 * π) := by
    intro v z w
    have h : Function.update z v (w + 2 * π)
        = fun u => Function.update z v w u + (Pi.single v 1 : V → ℤ) u * (2 * π) := by
      funext u
      rcases eq_or_ne u v with rfl | h
      · simp
      · simp [h]
    simp only [h, hF, rotatorIntegrand_add_int_mul]
  have hint : Integrable (fun θ : V → ℝ => F fun v => θ v)
      (Measure.pi fun _ : V => periodVolume) :=
    integrable_pi_periodVolume (hFd.continuous.comp
      (continuous_pi fun v => Complex.continuous_ofReal.comp (continuous_apply v)))
  have hreal : (∫ θ, F (fun v => θ v) ∂Measure.pi (fun _ : V => periodVolume)).re
      = ∫ θ, cos (θ x - θ y + γ) * exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b))
        ∂Measure.pi (fun _ : V => periodVolume) := by
    rw [← RCLike.re_to_complex, ← integral_re hint]
    exact integral_congr_ae (.of_forall fun θ => re_rotatorIntegrand_ofReal x y γ θ)
  rw [← hreal, ← integral_pi_periodic_shift hFd.continuous hd hp a, ← integral_const_mul]
  refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le
    (integrable_pi_periodVolume (by fun_prop))
    (.of_forall fun θ => norm_rotatorIntegrand_shift_le hJ a x y γ θ))

/-- **McBryan and Spencer**: for every real function `a` on the sites
`|⟨cos (θ_x - θ_y + γ)⟩| ≤ exp (-(a_x - a_y) + β ∑_b J_b (cosh (a_{s b} - a_{t b}) - 1))`. -/
theorem abs_rotatorMean_cos_le (hJ : ∀ b, 0 ≤ J b) {β : ℝ} (hβ : 0 ≤ β) (a : V → ℝ) (x y : V)
    (γ : ℝ) :
    |rotatorMean s t J δ β (fun θ => cos (θ x - θ y + γ))|
      ≤ exp (-(a x - a y) + β * ∑ b, J b * (cosh (a (s b) - a (t b)) - 1)) := by
  have hW : ∀ θ, exp (-β * rotatorEnergy s t J δ θ)
      = exp (∑ b, β * J b * cos (θ (s b) - θ (t b) + δ b)) := fun θ => by
    rw [rotatorEnergy, neg_mul_neg, mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have hZ : 0 < ∫ θ, exp (∑ b, β * J b * cos (θ (s b) - θ (t b) + δ b))
      ∂Measure.pi (fun _ : V => periodVolume) :=
    integral_exp_pos (integrable_pi_periodVolume (by fun_prop))
  have hmean : rotatorMean s t J δ β (fun θ => cos (θ x - θ y + γ))
      = (∫ θ, cos (θ x - θ y + γ) * exp (∑ b, β * J b * cos (θ (s b) - θ (t b) + δ b))
          ∂Measure.pi (fun _ : V => periodVolume))
        / ∫ θ, exp (∑ b, β * J b * cos (θ (s b) - θ (t b) + δ b))
          ∂Measure.pi (fun _ : V => periodVolume) := by
    simp only [rotatorMean, expectation, gibbsDensity, statePartitionFunction, hW,
      div_mul_eq_mul_div, mul_comm (exp _)]
    exact integral_div _ _
  have h := abs_integral_cos_mul_rotator_le (s := s) (t := t) (J := fun b => β * J b) (δ := δ)
    (fun b => mul_nonneg hβ (hJ b)) a x y γ
  simp only [mul_assoc β, ← mul_sum] at h
  simp only [mul_assoc β, ← mul_sum] at hZ hmean
  rw [hmean, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact h

end PhysicsMath.StatisticalMechanics.VectorSpins
