module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.ContinuumMechanics.Thermodynamics.Balance

/-!
# The heat equation

For a medium at rest with constant density `ρ₀`, internal energy `e = c T` and constant conductivity
`k`, the balance of energy is the heat equation `ρ₀ c ∂_t T = k ΔT + ρ₀ r`. With the entropy
`s = c log T` such a temperature field has the entropy production `k |∇T|² / T²` (for `r = 0`), so
the sign of `k` distinguishes the future from the past.

## Physical assumptions
- Balance of energy (`IsEnergyBalanced`), Fourier's law, and the constitutive functions `e = c T`
  and `s = c log T`.

## Main results
- `isEnergyBalanced_at_rest_iff`: the balance of energy is the heat equation
- `entropy_rate_at_rest`: `∂_t (ρ₀ s) + ∂_j (q_j / T) = k |∇T|² / T²` for a solution with `r = 0`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §50
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.ContinuumMechanics.Thermodynamics

namespace PhysicsMath.FluidDynamics.HeatConducting

variable {T r : ScalarField} {b : VectorField} {σ : TensorField} {ρ₀ c k : ℝ}

/-- The divergence of the heat flux `-k ∇T` with a constant `k` is `-k ΔT`. -/
theorem divergence_const_heatFlux (k : ℝ) (hT : ContDiff ℝ 2 T) (x : Event) :
    spatialDiv (fun y => -(k • spatialGradient T y)) x = -(k * spatialLaplacian T x) := by
  have h : ∀ j : Fin 3, partialDeriv j.succ (fun y => (-(k • spatialGradient T y)) j) x
      = -(k * partialDeriv j.succ (partialDeriv j.succ T) x) := by
    intro j
    have hd : DifferentiableAt ℝ (partialDeriv j.succ T) x :=
      (contDiff_partialDeriv (n := 1) hT).differentiable one_ne_zero x
    change partialDeriv j.succ (fun y => -(k * partialDeriv j.succ T y)) x = _
    rw [partialDeriv_neg (f := fun y => k * partialDeriv j.succ T y),
      partialDeriv_const_mul k hd]
  simp only [spatialDiv, h, spatialLaplacian, Finset.sum_neg_distrib, Finset.mul_sum]

theorem contDiff_const_heatFlux (k : ℝ) (hT : ContDiff ℝ 2 T) :
    ContDiff ℝ 1 fun y => -(k • spatialGradient T y) := by
  have h : ContDiff ℝ 1 (spatialGradient T) :=
    contDiff_pi.2 fun _ => contDiff_partialDeriv (n := 1) hT
  exact (h.const_smul k).neg

/-- **The heat equation**: for a medium at rest with constant density `ρ₀`, `e = c T` and constant
`k`, the balance of energy in every box is `ρ₀ c ∂_t T = k ΔT + ρ₀ r`. -/
theorem isEnergyBalanced_at_rest_iff (hT : ContDiff ℝ 2 T) (hr : Continuous r) :
    IsEnergyBalanced (fun _ => ρ₀) (fun x => c * T x) 0 σ (fun x => -(k • spatialGradient T x)) b r
      ↔ ∀ x, ρ₀ * c * partialDeriv 0 T x = k * spatialLaplacian T x + ρ₀ * r x := by
  have hT1 : ContDiff ℝ 1 T := hT.of_le one_le_two
  have h : IsEnergyBalanced (fun _ => ρ₀) (fun x => c * T x) 0 σ
        (fun x => -(k • spatialGradient T x)) b r
      ↔ IsBalanced (fun x => ρ₀ * c * T x) (fun x => -(k • spatialGradient T x))
        (fun x => ρ₀ * r x) := by
    simp [IsEnergyBalanced, mul_assoc]
    rfl
  rw [h, isBalanced_iff (s := fun x => ρ₀ * r x) (contDiff_const.mul hT1)
    (contDiff_const_heatFlux k hT) (continuous_const.mul hr)]
  refine forall_congr' fun x => ?_
  rw [partialDeriv_const_mul _ (hT1.differentiable one_ne_zero x), divergence_const_heatFlux k hT]
  constructor <;> intro h <;> linarith

/-- For a solution of the heat equation without supply, at an event where `T > 0`:
`∂_t (ρ₀ c log T) + ∂_j (q_j / T) = k |∇T|² / T²` with `q = -k ∇T`. -/
theorem entropy_rate_at_rest (hT : ContDiff ℝ 2 T) (x : Event) (hT0 : 0 < T x)
    (heat : ρ₀ * c * partialDeriv 0 T x = k * spatialLaplacian T x) :
    partialDeriv 0 (fun y => ρ₀ * (c * Real.log (T y))) x
        + spatialDiv (fun y j => (-(k • spatialGradient T y)) j / T y) x
      = k * (∑ j, spatialGradient T x j ^ 2) / T x ^ 2 := by
  have hT1 : ContDiff ℝ 1 T := hT.of_le one_le_two
  have ht : partialDeriv 0 (fun y => ρ₀ * (c * Real.log (T y))) x
      = ρ₀ * c * partialDeriv 0 T x / T x := by
    have h := (((hT1.differentiable one_ne_zero x).hasFDerivAt.log hT0.ne').const_mul
      c).const_mul ρ₀
    unfold partialDeriv
    rw [h.fderiv]
    simp
    ring
  have hflux : ∑ j, (-(k • spatialGradient T x)) j * spatialGradient T x j
      = -(k * ∑ j, spatialGradient T x j ^ 2) := by
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [ht, divergence_div (contDiff_const_heatFlux k hT) hT1 x hT0.ne',
    divergence_const_heatFlux k hT, hflux, heat]
  ring

end PhysicsMath.FluidDynamics.HeatConducting
