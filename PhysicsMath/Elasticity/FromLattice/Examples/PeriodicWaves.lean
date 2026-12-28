module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Elasticity.FromLattice.Chain
public import PhysicsMath.Elasticity.FromLattice.Cubic
public import PhysicsMath.Elasticity.Linear.Waves

/-!
# Periodic waves to which the convergence theorems apply

The standing wave `sin (2π x) cos (2π c t)` with `c² = E/ρ` for the ring, and the longitudinal plane
wave with `c² = 3κ/ρ` for the cubic lattice. So the assumptions of the convergence theorems can be
satisfied by nonzero fields.

## Physical assumptions
- None.

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §22
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.Elasticity.Linear
open scoped ContDiff

namespace PhysicsMath.Elasticity.FromLattice

/-- The standing wave is a periodic solution of the wave equation. -/
theorem isPeriodicWave_standing {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) :
    IsPeriodicWave ρ E fun t x =>
      Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * √(E / ρ) * t) where
  contDiff := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
  periodic t x := by
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  eq t x := by
    have hsin : ∀ k : ℝ, iteratedDeriv 2 (fun y => Real.sin (k * y)) x
        = -k ^ 2 * Real.sin (k * x) := by
      intro k
      rw [iteratedDeriv_comp_const_mul Real.contDiff_sin k]
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
    have hcos : ∀ k : ℝ, iteratedDeriv 2 (fun s => Real.cos (k * s)) t
        = -k ^ 2 * Real.cos (k * t) := by
      intro k
      rw [iteratedDeriv_comp_const_mul Real.contDiff_cos k]
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field, hsin, hcos]
    have hc : ρ * √(E / ρ) ^ 2 = E := by
      rw [Real.sq_sqrt (div_nonneg hE hρ.le), mul_div_cancel₀ _ hρ.ne']
    linear_combination (-(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x)
      * Real.cos (2 * Real.pi * √(E / ρ) * t))) * hc

/-- The longitudinal wave `sin (2π (x₁ - c t)) e₁`. -/
noncomputable def longitudinalWave (c : ℝ) : VectorField :=
  planeWave (fun s => Real.sin (2 * Real.pi * s)) (Pi.single 0 1) c (Pi.single 0 1)

/-- With `c² = 3κ/ρ` it is a periodic `C⁴` solution of the Navier–Cauchy equation with
`lam = mu = κ`, so the cubic lattice converges to it. -/
theorem isContinuumSolution_longitudinalWave {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ) :
    IsContinuumSolution (cubicSprings κ κ) ρ
      fun t y => longitudinalWave (√(3 * κ / ρ)) (event t y) := by
  have hf : ContDiff ℝ 4 fun s => Real.sin (2 * Real.pi * s) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hf'' : ∃ s, deriv (deriv fun s => Real.sin (2 * Real.pi * s)) s ≠ 0 := by
    refine ⟨1 / 4, ?_⟩
    have h : iteratedDeriv 2 (fun s => Real.sin (2 * Real.pi * s)) (1 / 4)
        = -(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * (1 / 4)) := by
      rw [iteratedDeriv_comp_const_mul Real.contDiff_sin]
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    rw [h, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    exact neg_ne_zero.2 (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have hk : (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by
    simp
  have hsol : SolvesNavierCauchy ρ κ κ 0 (longitudinalWave (√(3 * κ / ρ))) := by
    refine (solvesNavierCauchy_planeWave_iff (hf.of_le (by norm_num)) hf'' hk).2 ?_
    have hc : ρ * √(3 * κ / ρ) ^ 2 = 3 * κ := by
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hρ.ne']
    rw [hc, hk, mul_one, ← add_smul]
    congr 1
    ring
  have hsmooth : ContDiff ℝ 4 (longitudinalWave (√(3 * κ / ρ))) :=
    contDiff_pi.2 fun _ => (hf.comp contDiff_wavePhase).mul contDiff_const
  refine isContinuumSolution_of_solvesNavierCauchy hsol hsmooth fun t y k => ?_
  funext i
  have hphase : ∀ z : Fin 3 → ℝ, wavePhase (Pi.single 0 1) (√(3 * κ / ρ)) (event t z)
      = -√(3 * κ / ρ) * t + z 0 := by
    intro z
    rw [wavePhase_apply, Fin.sum_univ_three]
    simp only [event_zero, event_succ, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), one_mul, zero_mul, add_zero]
    ring
  simp only [longitudinalWave, planeWave, hphase, Pi.add_apply]
  congr 1
  rw [← add_assoc, mul_add, mul_comm (2 * Real.pi) (k 0 : ℝ), Real.sin_add_int_mul_two_pi]

end PhysicsMath.Elasticity.FromLattice
