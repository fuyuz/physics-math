module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.ParticlePhysics.Electroweak.Proca

/-!
# A massive vector boson at rest

The field `A_1 = cos (m t)`, all other components zero, makes the action stationary: a homogeneous
oscillation with the frequency `m`. So the postulate is satisfiable by a field that is not zero.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.1
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski PhysicsMath.Electromagnetism.Maxwell
open scoped ContDiff

namespace PhysicsMath.ParticlePhysics.Electroweak.Examples

/-- The oscillating field `A_μ = (0, cos (m t), 0, 0)`. -/
noncomputable def atRest (m : ℝ) : Potential := fun x => Pi.single 1 (Real.cos (m * x 0))

private theorem partialDeriv_comp_time {f : ℝ → ℝ} {f' : ℝ} {x : FourVector}
    (hf : HasDerivAt f f' (x 0)) (μ : Fin 4) :
    partialDeriv μ (fun y : FourVector => f (y 0)) x = if μ = 0 then f' else 0 := by
  have h : HasFDerivAt (fun y : FourVector => f (y 0))
      (f' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    hf.comp_hasFDerivAt x (hasFDerivAt_apply 0 x)
  rw [partialDeriv, h.fderiv]
  by_cases hμ : μ = 0
  · subst hμ
    simp
  · simp [hμ, Ne.symm hμ]

theorem atRest_isProcaStationary (m : ℝ) : IsProcaStationary m (atRest m) := by
  have hC : ContDiff ℝ 2 (atRest m) := by
    refine contDiff_pi.2 fun ν => ?_
    by_cases hν : ν = 1
    · subst hν
      simp only [atRest, Pi.single_eq_same]
      exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_pi.1 contDiff_id 0))
    · simp only [atRest, Pi.single_eq_of_ne hν]
      exact contDiff_const
  rw [isProcaStationary_iff_solvesMaxwell]
  refine ⟨hC, fun x ν => ?_⟩
  have hcos : ∀ t : ℝ, HasDerivAt (fun s => Real.cos (m * s)) (-(m * Real.sin (m * t))) t := by
    intro t
    refine ((Real.hasDerivAt_cos (m * t)).comp t ((hasDerivAt_id t).const_mul m)).congr_deriv ?_
    ring
  have hsin : ∀ t : ℝ, HasDerivAt (fun s => m * Real.sin (m * s))
      (m ^ 2 * Real.cos (m * t)) t := by
    intro t
    refine (((Real.hasDerivAt_sin (m * t)).comp t
      ((hasDerivAt_id t).const_mul m)).const_mul m).congr_deriv ?_
    ring
  have hA : ∀ (y : FourVector) (α β : Fin 4), partialDeriv α (fun z => atRest m z β) y
      = if α = 0 ∧ β = 1 then -(m * Real.sin (m * y 0)) else 0 := by
    intro y α β
    by_cases hβ : β = 1
    · subst hβ
      simp only [atRest, Pi.single_eq_same, and_true]
      exact partialDeriv_comp_time (hcos (y 0)) α
    · simp only [atRest, Pi.single_eq_of_ne hβ, partialDeriv_const, hβ, and_false, ite_false]
  have hF : ∀ μ : Fin 4, (fun y => fieldStrengthUp (atRest m) y μ ν)
      = fun y => if μ = 0 ∧ ν = 1 then m * Real.sin (m * y 0)
          else if μ = 1 ∧ ν = 0 then -(m * Real.sin (m * y 0)) else 0 := by
    intro μ
    funext y
    rw [fieldStrengthUp, fieldStrength, hA, hA]
    fin_cases μ <;> fin_cases ν <;> simp [metricSign]
  have hdiv : ∀ μ : Fin 4, partialDeriv μ (fun y => fieldStrengthUp (atRest m) y μ ν) x
      = if μ = 0 ∧ ν = 1 then m ^ 2 * Real.cos (m * x 0) else 0 := by
    intro μ
    rw [hF]
    by_cases h0 : μ = 0 ∧ ν = 1
    · simp only [h0, and_self, ite_true]
      rw [partialDeriv_comp_time (hsin (x 0)), ite_eq_left rfl]
    by_cases h1 : μ = 1 ∧ ν = 0
    · obtain ⟨rfl, rfl⟩ := h1
      have hz := partialDeriv_comp_time (x := x) (hsin (x 0)).fun_neg 1
      simpa using hz
    · simp only [h0, h1, ite_false, partialDeriv_const]
  simp only [hdiv, procaCurrent, atRest, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hν : ν = 1
  · subst hν
    simp [metricSign]
  · rw [ite_eq_right hν, Pi.single_eq_of_ne hν, mul_zero, mul_zero, neg_zero]

end PhysicsMath.ParticlePhysics.Electroweak.Examples
