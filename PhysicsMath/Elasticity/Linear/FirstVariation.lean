module

public import PhysicsMath.Elasticity.Linear.Hooke
public import PhysicsMath.Elasticity.Linear.Postulates
public import PhysicsMath.Mathematics.IntegrationByParts

/-!
# The first variation of the action

Differentiates `∫ (ℒ(u + ε η) - ℒ(u)) d⁴x` with respect to `ε` for the energy of an isotropic body.
No physical assumption is used. Since `ℒ` is quadratic in `u`, the change of the action is a
polynomial of degree two in `ε`, so no differentiation under the integral sign is needed.

## Main results
- `hasDerivAt_actionChange`: the derivative at `ε = 0` is
  `∫ (ρ ∂_t u_i ∂_t η_i - σ_ij ∂_j η_i + ρ b_i η_i) d⁴x`

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §2, §22
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff Matrix

namespace PhysicsMath.Elasticity.Linear

variable {u η b : VectorField} {ρ lam mu : ℝ}

theorem contDiff_component (hu : ContDiff ℝ 2 u) (i : Fin 3) : ContDiff ℝ 2 fun x => u x i :=
  contDiff_pi.1 hu i

theorem contDiff_velocity_component {n : ℕ∞ω} (hu : ContDiff ℝ (n + 1) u) (i : Fin 3) :
    ContDiff ℝ n fun x => velocity u x i :=
  contDiff_partialDeriv (contDiff_pi.1 hu i)

theorem contDiff_gradient_apply {n : ℕ∞ω} (hu : ContDiff ℝ (n + 1) u) (i j : Fin 3) :
    ContDiff ℝ n fun x => gradient u x i j :=
  contDiff_partialDeriv (contDiff_pi.1 hu i)

theorem contDiff_stress {n : ℕ∞ω} (hu : ContDiff ℝ (n + 1) u) (i j : Fin 3) :
    ContDiff ℝ n fun x => stress lam mu u x i j := by
  have h := contDiff_gradient_apply hu
  simp only [stress, isotropicStress, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.trace_fin_three, smul_eq_mul]
  exact ((contDiff_const.mul (((h 0 0).add (h 1 1)).add (h 2 2))).mul contDiff_const).add
    (contDiff_const.mul ((h i j).add (h j i)))

/-- The velocity and the gradient are linear in the displacement. -/
theorem velocity_add_smul (hu : Differentiable ℝ u) (hη : Differentiable ℝ η) (ε : ℝ)
    (x : Event) (i : Fin 3) :
    velocity (u + ε • η) x i = velocity u x i + ε * velocity η x i := by
  have hui : DifferentiableAt ℝ (fun y => u y i) x := differentiableAt_pi.1 (hu x) i
  have hηi : DifferentiableAt ℝ (fun y => η y i) x := differentiableAt_pi.1 (hη x) i
  simp only [velocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [partialDeriv_add hui (hηi.const_mul ε), partialDeriv_const_mul ε hηi]

theorem gradient_add_smul (hu : Differentiable ℝ u) (hη : Differentiable ℝ η) (ε : ℝ)
    (x : Event) : gradient (u + ε • η) x = gradient u x + ε • gradient η x := by
  ext i j
  have hui : DifferentiableAt ℝ (fun y => u y i) x := differentiableAt_pi.1 (hu x) i
  have hηi : DifferentiableAt ℝ (fun y => η y i) x := differentiableAt_pi.1 (hη x) i
  simp only [gradient, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [partialDeriv_add hui (hηi.const_mul ε), partialDeriv_const_mul ε hηi]

/-- The coefficient of `ε` in `ℒ(u + ε η) - ℒ(u)`. -/
noncomputable def linearVariation (ρ lam mu : ℝ) (b u η : VectorField) (x : Event) : ℝ :=
  ∑ i, (ρ * (velocity u x i * velocity η x i)
    - ∑ j, stress lam mu u x i j * gradient η x i j + ρ * (b x i * η x i))

/-- The coefficient of `ε²` in `ℒ(u + ε η) - ℒ(u)`. -/
noncomputable def quadraticVariation (ρ lam mu : ℝ) (η : VectorField) (x : Event) : ℝ :=
  1 / 2 * ρ * (∑ i, velocity η x i ^ 2) - hookeEnergy lam mu (gradient η x)

theorem lagrangianDensity_add_smul_sub (hu : Differentiable ℝ u) (hη : Differentiable ℝ η)
    (ε : ℝ) (x : Event) :
    lagrangianDensity ρ (hookeEnergy lam mu) b (u + ε • η) x
        - lagrangianDensity ρ (hookeEnergy lam mu) b u x
      = ε * linearVariation ρ lam mu b u η x + ε ^ 2 * quadraticVariation ρ lam mu η x := by
  simp only [lagrangianDensity, linearVariation, quadraticVariation, stress,
    velocity_add_smul hu hη, gradient_add_smul hu hη, hookeEnergy_add_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

theorem hasCompactSupport_component (hη : HasCompactSupport η) (i : Fin 3) :
    HasCompactSupport fun x => η x i :=
  hη.comp_left (g := fun v : Fin 3 → ℝ => v i) rfl

theorem integrable_linearVariation (hu : ContDiff ℝ 2 u) (hb : Continuous b)
    (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) :
    Integrable (linearVariation ρ lam mu b u η) := by
  have hηi : ∀ i, ContDiff ℝ 1 fun x => η x i := fun i => contDiff_pi.1 hη i
  refine integrable_finsetSum _ fun i _ => ((Integrable.const_mul ?_ ρ).sub
    (integrable_finsetSum _ fun j _ => ?_)).add (Integrable.const_mul ?_ ρ)
  · exact integrable_mul_of_hasCompactSupport
      (contDiff_velocity_component (n := 1) hu i).continuous
      (continuous_partialDeriv (hηi i))
      (hasCompactSupport_partialDeriv (hasCompactSupport_component hηs i))
  · exact integrable_mul_of_hasCompactSupport (contDiff_stress (n := 1) hu i j).continuous
      (continuous_partialDeriv (hηi i))
      (hasCompactSupport_partialDeriv (hasCompactSupport_component hηs i))
  · exact integrable_mul_of_hasCompactSupport ((continuous_apply i).comp hb) (hηi i).continuous
      (hasCompactSupport_component hηs i)

theorem integrable_quadraticVariation (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) :
    Integrable (quadraticVariation ρ lam mu η) := by
  have hηi : ∀ i, ContDiff ℝ 1 fun x => η x i := fun i => contDiff_pi.1 hη i
  have hv : ∀ i, Continuous fun x => velocity η x i := fun i => continuous_partialDeriv (hηi i)
  have hg : ∀ i j, Continuous fun x => gradient η x i j := fun i j =>
    continuous_partialDeriv (hηi i)
  have hvs : ∀ i, HasCompactSupport fun x => velocity η x i := fun i =>
    hasCompactSupport_partialDeriv (hasCompactSupport_component hηs i)
  have hgs : ∀ i j, HasCompactSupport fun x => gradient η x i j := fun i j =>
    hasCompactSupport_partialDeriv (hasCompactSupport_component hηs i)
  -- `W (∇η) = ½ ∑ σ_ij (∇η) ∂_j η_i`
  have hW : ∀ x, hookeEnergy lam mu (gradient η x)
      = 1 / 2 * ∑ i, ∑ j, stress lam mu η x i j * gradient η x i j := by
    intro x
    have h := hookeEnergy_add_smul lam mu (gradient η x) (gradient η x) 1
    have h2 : hookeEnergy lam mu (gradient η x + (1 : ℝ) • gradient η x)
        = 4 * hookeEnergy lam mu (gradient η x) := by
      simp only [hookeEnergy, strain, one_smul, Matrix.trace_fin_three, Matrix.mul_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
        Fin.sum_univ_three]
      ring
    rw [h2] at h
    simp only [stress]
    linear_combination (1 / 2 : ℝ) * h
  unfold quadraticVariation
  simp only [hW]
  refine ((integrable_finsetSum _ fun i _ => ?_).const_mul _).sub
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).const_mul _)
  · simp only [sq]
    exact integrable_mul_of_hasCompactSupport (hv i) (hv i) (hvs i)
  · exact integrable_mul_of_hasCompactSupport (contDiff_stress (n := 0) hη i j).continuous
      (hg i j) (hgs i j)

/-- **First variation of the action**: the derivative of `ε ↦ ∫ (ℒ(u + ε η) - ℒ(u))` at `ε = 0`
is the integral of the term of `ℒ(u + ε η) - ℒ(u)` that is linear in `ε`. -/
theorem hasDerivAt_actionChange (hu : ContDiff ℝ 2 u) (hb : Continuous b) (hη : ContDiff ℝ 1 η)
    (hηs : HasCompactSupport η) :
    HasDerivAt (fun ε : ℝ => ∫ x, (lagrangianDensity ρ (hookeEnergy lam mu) b (u + ε • η) x
        - lagrangianDensity ρ (hookeEnergy lam mu) b u x))
      (∫ x, linearVariation ρ lam mu b u η x) 0 := by
  have h1 := integrable_linearVariation (ρ := ρ) (lam := lam) (mu := mu) hu hb hη hηs
  have h2 := integrable_quadraticVariation (ρ := ρ) (lam := lam) (mu := mu) hη hηs
  have hfun : (fun ε : ℝ => ∫ x, (lagrangianDensity ρ (hookeEnergy lam mu) b (u + ε • η) x
        - lagrangianDensity ρ (hookeEnergy lam mu) b u x))
      = fun ε => ε * (∫ x, linearVariation ρ lam mu b u η x)
        + ε ^ 2 * ∫ x, quadraticVariation ρ lam mu η x := by
    funext ε
    simp only [lagrangianDensity_add_smul_sub (hu.differentiable two_ne_zero)
      (hη.differentiable one_ne_zero)]
    rw [integral_add (h1.const_mul ε) (h2.const_mul (ε ^ 2)), integral_const_mul,
      integral_const_mul]
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, linearVariation ρ lam mu b u η x)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, quadraticVariation ρ lam mu η x))

end PhysicsMath.Elasticity.Linear
