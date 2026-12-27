module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.ContinuumMechanics.FromParticles.Postulates
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.Radius

/-!
# Two particles joined by a spring

Two unit masses at `±cos t e₁`, joined by a spring with the potential `|r|²/4`, satisfy Newton's
laws with a central force from a pair potential. So the assumptions of the balance laws can be
satisfied with a nonzero interaction.

## Physical assumptions
- None.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §23
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.ContinuumMechanics.FromParticles

/-- The trajectories `±cos t e₁`. -/
noncomputable def springPosition (k : Fin 2) (t : ℝ) : Fin 3 → ℝ :=
  Real.cos t • (![1, -1] k • Pi.single 0 1)

/-- The force `-(x_k - x_l)/2` of the spring. -/
noncomputable def springForce (k l : Fin 2) (t : ℝ) : Fin 3 → ℝ :=
  -(1 / 2 : ℝ) • (springPosition k t - springPosition l t)

theorem contDiff_springPosition {n : ℕ∞} (k : Fin 2) : ContDiff ℝ n (springPosition k) :=
  Real.contDiff_cos.smul contDiff_const

theorem deriv_deriv_springPosition (k : Fin 2) (t : ℝ) :
    deriv (deriv (springPosition k)) t = -springPosition k t := by
  have h1 : deriv (springPosition k)
      = fun s => -Real.sin s • (![1, -1] k • (Pi.single 0 1 : Fin 3 → ℝ)) :=
    funext fun s => ((Real.hasDerivAt_cos s).smul_const _).deriv
  have h2 := ((Real.hasDerivAt_sin t).neg.smul_const
    (![1, -1] k • (Pi.single 0 1 : Fin 3 → ℝ))).deriv
  rw [neg_smul] at h2
  rw [h1]
  exact h2

/-- The motion satisfies Newton's laws without an external force. -/
theorem isParticleMotion_spring :
    IsParticleMotion (fun _ => 1) springPosition springForce 0 where
  mass_pos _ := one_pos
  contDiff_position k := contDiff_springPosition (n := 2) k
  contDiff_force k l :=
    ((contDiff_springPosition (n := 1) k).sub (contDiff_springPosition (n := 1) l)).const_smul _
  continuous_bodyForce := continuous_const
  third_law k l t := by
    simp only [springForce]
    module
  second_law k t := by
    rw [deriv_deriv_springPosition]
    funext i
    fin_cases k <;> fin_cases i <;>
      simp [springForce, springPosition, Fin.sum_univ_two] <;> ring

/-- The force of the spring is central. -/
theorem isCentral_spring : IsCentral springPosition springForce :=
  fun _ _ _ => ⟨-(1 / 2), rfl⟩

/-- The force of the spring comes from the pair potential `|r|²/4`. -/
theorem isPairPotential_spring :
    IsPairPotential springPosition springForce fun _ _ r => radiusSq r / 4 where
  contDiff _ _ := contDiff_radiusSq.div_const 4
  symm _ _ r := by simp [radiusSq]
  force_eq k l t i := by
    set r := springPosition k t - springPosition l t with hr
    have h : partialDeriv i (fun y => radiusSq y / 4) r = r i / 2 := by
      have hd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y j) r := fun j =>
        differentiableAt_apply j r
      have e : (fun y : Fin 3 → ℝ => radiusSq y / 4) = fun y => 1 / 4 * ∑ j, y j * y j := by
        funext y
        simp only [radiusSq, pow_two]
        ring
      rw [e, partialDeriv_const_mul _ (DifferentiableAt.fun_sum fun j _ => (hd j).fun_mul (hd j)),
        partialDeriv_sum fun j _ => (hd j).fun_mul (hd j)]
      simp only [partialDeriv_mul (hd _) (hd _), partialDeriv_coord, Pi.single_apply, ite_mul,
        mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    rw [h, springForce, ← hr, Pi.smul_apply, smul_eq_mul]
    ring

end PhysicsMath.ContinuumMechanics.FromParticles
