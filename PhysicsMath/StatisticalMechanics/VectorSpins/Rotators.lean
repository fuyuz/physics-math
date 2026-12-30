module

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
- O. A. McBryan, T. Spencer, Commun. Math. Phys. **53**, 299 (1977)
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

/-- **The shifted contour**: the Boltzmann integral of `cos (θ_x - θ_y + γ)` is bounded by the
Boltzmann integral of `1` times the factor of McBryan and Spencer. -/
theorem abs_integral_cos_mul_rotator_le (hJ : ∀ b, 0 ≤ J b) (a : V → ℝ) (x y : V) (γ : ℝ) :
    |∫ θ, cos (θ x - θ y + γ) * exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b))
        ∂Measure.pi (fun _ : V => periodVolume)|
      ≤ exp (-(a x - a y) + ∑ b, J b * (cosh (a (s b) - a (t b)) - 1))
        * ∫ θ, exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b))
          ∂Measure.pi (fun _ : V => periodVolume) := by
  classical
  set F : (V → ℂ) → ℂ := fun z => Complex.exp (Complex.I * (z x - z y + γ)
    + ∑ b, (J b : ℂ) * Complex.cos (z (s b) - z (t b) + δ b)) with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hupd : ∀ (v u : V) (z : V → ℂ),
      Differentiable ℂ (fun w => Function.update z v w u) := by
    intro v u z
    rcases eq_or_ne u v with rfl | h
    · simp only [Function.update_self]
      exact differentiable_id
    · simp only [Function.update_of_ne h]
      exact differentiable_const _
  have hd : ∀ (v : V) (z : V → ℂ), Differentiable ℂ fun w => F (Function.update z v w) := by
    intro v z
    have h := fun u => hupd v u z
    rw [hF]
    refine Complex.differentiable_exp.comp (Differentiable.add ?_ ?_)
    · exact ((((h x).sub (h y)).add_const _).const_mul _)
    · exact Differentiable.fun_sum fun b _ =>
        (Complex.differentiable_cos.comp (((h (s b)).sub (h (t b))).add_const _)).const_mul _
  have hp : ∀ (v : V) (z : V → ℂ),
      Function.Periodic (fun w => F (Function.update z v w)) (2 * π) := by
    intro v z w
    have h : ∀ u, ∃ n : ℤ, Function.update z v (w + 2 * π) u
        = Function.update z v w u + n * (2 * π) := by
      intro u
      rcases eq_or_ne u v with rfl | h
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Function.update_of_ne h]⟩
    choose n hn using h
    have hexp : ∀ (m : ℤ), Complex.exp (Complex.I * (m * (2 * π))) = 1 := fun m => by
      rw [← Complex.exp_int_mul_two_pi_mul_I m]
      congr 1
      ring
    have hcos : ∀ b, Complex.cos (Function.update z v (w + 2 * π) (s b)
          - Function.update z v (w + 2 * π) (t b) + δ b)
        = Complex.cos (Function.update z v w (s b) - Function.update z v w (t b) + δ b) := by
      intro b
      rw [hn, hn, ← Complex.cos_add_int_mul_two_pi
        (Function.update z v w (s b) - Function.update z v w (t b) + δ b) (n (s b) - n (t b))]
      congr 1
      push_cast
      ring
    simp only [hF, hcos]
    rw [hn x, hn y, Complex.exp_add, Complex.exp_add]
    congr 1
    have e : Complex.I * (Function.update z v w x + n x * (2 * π)
          - (Function.update z v w y + n y * (2 * π)) + γ)
        = Complex.I * (Function.update z v w x - Function.update z v w y + γ)
          + Complex.I * (((n x - n y : ℤ) : ℂ) * (2 * π)) := by
      push_cast
      ring
    rw [e, Complex.exp_add, hexp, mul_one]
  have hshift := integral_pi_periodic_shift hFc hd hp a
  set π₀ := Measure.pi fun _ : V => periodVolume with hπ
  set W : (V → ℝ) → ℝ := fun θ => exp (∑ b, J b * cos (θ (s b) - θ (t b) + δ b)) with hW
  set C := exp (-(a x - a y) + ∑ b, J b * (cosh (a (s b) - a (t b)) - 1)) with hC
  have hWc : Continuous W := by
    rw [hW]
    fun_prop
  -- the real part of the unshifted integral is the integral with the cosine
  have hreal : (∫ θ, F (fun v => θ v) ∂π₀).re = ∫ θ, cos (θ x - θ y + γ) * W θ ∂π₀ := by
    have hint : Integrable (fun θ : V → ℝ => F fun v => θ v) π₀ :=
      integrable_pi_periodVolume (hFc.comp
        (continuous_pi fun v => Complex.continuous_ofReal.comp (continuous_apply v)))
    rw [← RCLike.re_to_complex, ← integral_re hint]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    have e : F (fun v => θ v) = Complex.exp ((W θ |> log : ℝ) + (θ x - θ y + γ : ℝ) * Complex.I)
        := by
      rw [hF, hW]
      dsimp only
      rw [log_exp]
      congr 1
      push_cast
      ring
    dsimp only
    rw [e, RCLike.re_to_complex, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self,
      add_zero, zero_add]
    rw [exp_log (by rw [hW]; exact exp_pos _), mul_comm]
  -- the modulus of the shifted integrand
  have hbound : ∀ θ : V → ℝ, ‖F (fun v => θ v + a v * Complex.I)‖ ≤ C * W θ := by
    intro θ
    have hcosre : ∀ u α : ℝ, (Complex.cos (u + α * Complex.I)).re = cos u * cosh α := by
      intro u α
      rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
        mul_one, add_zero, sub_self]
    have hre : (Complex.I * ((θ x + a x * Complex.I) - (θ y + a y * Complex.I) + γ)
          + ∑ b, (J b : ℂ) * Complex.cos ((θ (s b) + a (s b) * Complex.I)
            - (θ (t b) + a (t b) * Complex.I) + δ b)).re
        = -(a x - a y) + ∑ b, J b * (cos (θ (s b) - θ (t b) + δ b)
          * cosh (a (s b) - a (t b))) := by
      rw [Complex.add_re, Complex.re_sum]
      congr 1
      · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_re,
          Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
          zero_mul, one_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_sub]
      · refine sum_congr rfl fun b _ => ?_
        have e : (θ (s b) + a (s b) * Complex.I) - (θ (t b) + a (t b) * Complex.I) + δ b
            = ((θ (s b) - θ (t b) + δ b : ℝ) : ℂ)
              + ((a (s b) - a (t b) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [e, Complex.re_ofReal_mul, hcosre]
    rw [hF]
    dsimp only
    rw [Complex.norm_exp, hre, hC, hW]
    dsimp only
    rw [← exp_add, exp_le_exp, add_assoc, ← sum_add_distrib]
    refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hJ b)
    have h1 := cos_le_one (θ (s b) - θ (t b) + δ b)
    have h2 := one_le_cosh (a (s b) - a (t b))
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h2)]
  rw [← hreal, ← hshift, ← integral_const_mul]
  refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le
    (integrable_pi_periodVolume (continuous_const.mul hWc)) (.of_forall hbound))

/-- **McBryan and Spencer**: for every real function `a` on the sites
`|⟨cos (θ_x - θ_y + γ)⟩| ≤ exp (-(a_x - a_y) + β ∑_b J_b (cosh (a_{s b} - a_{t b}) - 1))`. -/
theorem abs_rotatorMean_cos_le (hJ : ∀ b, 0 ≤ J b) {β : ℝ} (hβ : 0 ≤ β) (a : V → ℝ) (x y : V)
    (γ : ℝ) :
    |rotatorMean s t J δ β (fun θ => cos (θ x - θ y + γ))|
      ≤ exp (-(a x - a y) + β * ∑ b, J b * (cosh (a (s b) - a (t b)) - 1)) := by
  set π₀ := Measure.pi fun _ : V => periodVolume with hπ
  have hW : ∀ θ, exp (-β * rotatorEnergy s t J δ θ)
      = exp (∑ b, β * J b * cos (θ (s b) - θ (t b) + δ b)) := fun θ => by
    rw [rotatorEnergy, neg_mul_neg, mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have hZ : 0 < statePartitionFunction π₀ (rotatorEnergy s t J δ) β := by
    have : NeZero π₀ := ⟨fun h => by
      have h' := congrArg (fun m : Measure (V → ℝ) => m Set.univ) h
      have hp : periodVolume Set.univ ≠ 0 := by
        rw [periodVolume, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, Ne,
          ENNReal.ofReal_eq_zero, not_le]
        positivity
      simp [hπ, Measure.pi_univ, hp] at h'⟩
    exact integral_exp_pos (integrable_pi_periodVolume (continuous_exp.comp
      (continuous_const.mul continuous_rotatorEnergy)))
  have h := abs_integral_cos_mul_rotator_le (s := s) (t := t) (J := fun b => β * J b) (δ := δ)
    (fun b => mul_nonneg hβ (hJ b)) a x y γ
  have hsum : ∑ b, β * J b * (cosh (a (s b) - a (t b)) - 1)
      = β * ∑ b, J b * (cosh (a (s b) - a (t b)) - 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hsum, ← hπ] at h
  have hmean : rotatorMean s t J δ β (fun θ => cos (θ x - θ y + γ))
      = (∫ θ, cos (θ x - θ y + γ) * exp (∑ b, β * J b * cos (θ (s b) - θ (t b) + δ b)) ∂π₀)
        / statePartitionFunction π₀ (rotatorEnergy s t J δ) β := by
    rw [rotatorMean, expectation, ← hπ, ← integral_div]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    dsimp only
    rw [gibbsDensity, hW, div_mul_eq_mul_div, mul_comm]
  have hZ' : ∫ θ, exp (∑ b, β * J b * cos (θ (s b) - θ (t b) + δ b)) ∂π₀
      = statePartitionFunction π₀ (rotatorEnergy s t J δ) β :=
    integral_congr_ae (.of_forall fun θ => (hW θ).symm)
  rw [hZ'] at h
  rw [hmean, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact h

end PhysicsMath.StatisticalMechanics.VectorSpins
