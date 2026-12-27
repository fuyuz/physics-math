module

public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Relativity.General.EinsteinEquation
public import PhysicsMath.Relativity.General.FreeFall
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Minkowski spacetime

The flat metric satisfies both postulates: it solves the vacuum equation, and freely falling bodies
move along straight lines with constant velocity. This shows that the postulates are consistent.

## Main results
- `riemann_minkowskiMetric`: no curvature
- `satisfiesEinsteinEquation_minkowskiMetric`: it solves the vacuum equation with `Λ = 0`
- `isFreeFall_minkowskiMetric_iff`: free fall is uniform motion

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §82, §87
-/

@[expose] public section

open scoped Matrix ContDiff
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.SpaceTime.Minkowski

namespace PhysicsMath.Relativity.General

/-- The Minkowski metric `diag(1, -1, -1, -1)` on all of `ℝ⁴`. -/
noncomputable def minkowskiMetric : ChartMetric 4 :=
  ChartMetric.ofDiagonal Set.univ isOpen_univ (fun a _ => metricSign a)
    (fun _ => contDiffOn_const)
    (fun _ _ a => by fin_cases a <;> norm_num [metricSign])

/-- `g_μν u^μ v^ν` is the Minkowski inner product. -/
theorem dotProduct_minkowskiMetric (x u v : FourVector) :
    u ⬝ᵥ (minkowskiMetric.toFun x *ᵥ v) = minkowski u v := by
  rw [minkowski_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change u a * (Matrix.diagonal metricSign *ᵥ v) a = _
  rw [Matrix.mulVec_diagonal]
  ring

theorem christoffel_minkowskiMetric (x : FourVector) (c : Fin 4) :
    minkowskiMetric.christoffel x c = 0 := by
  ext a b
  rw [minkowskiMetric, ChartMetric.christoffel_ofDiagonal (Set.mem_univ x)]
  simp

/-- Minkowski spacetime is flat. -/
theorem riemann_minkowskiMetric (x : FourVector) (c d : Fin 4) :
    minkowskiMetric.riemann x c d = 0 := by
  simp [ChartMetric.riemann, christoffel_minkowskiMetric]

/-- The Minkowski metric solves the vacuum Einstein equation. -/
theorem satisfiesEinsteinEquation_minkowskiMetric (κ : ℝ) :
    SatisfiesEinsteinEquation minkowskiMetric 0 κ (fun _ => 0) := by
  rw [satisfiesEinsteinEquation_vacuum_iff]
  intro x _
  ext b d
  simp [ChartMetric.ricci, riemann_minkowskiMetric]

/-- **In Minkowski spacetime free fall is uniform motion**: `x(λ) = x₀ + λ u`. -/
theorem isFreeFall_minkowskiMetric_iff {x : ℝ → FourVector} :
    IsFreeFall minkowskiMetric x ↔ ∃ x₀ u : FourVector, x = fun l => x₀ + l • u := by
  have h0 : ∀ y v, geodesicTerm minkowskiMetric y v = 0 := fun y v => by
    simp [geodesicTerm, christoffel_minkowskiMetric]
  rw [isFreeFall_iff_isGeodesic]
  constructor
  · intro h
    have hacc : ∀ l, HasDerivAt (deriv x) 0 l := fun l => by
      simpa [h0] using h.equation l
    have hv : ∀ l, deriv x l = deriv x 0 := fun l =>
      is_const_of_deriv_eq_zero (fun s => (hacc s).differentiableAt) (fun s => (hacc s).deriv) l 0
    refine ⟨x 0, deriv x 0, funext fun l => ?_⟩
    have hd : ∀ s, HasDerivAt (fun s => x s - s • deriv x 0) 0 s := fun s => by
      have := ((h.contDiff.differentiable two_ne_zero s).hasDerivAt).sub
        ((hasDerivAt_id s).smul_const (deriv x 0))
      rwa [one_smul, hv s, sub_self] at this
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) l 0
    rw [zero_smul, sub_zero] at this
    exact sub_eq_iff_eq_add.1 this
  · rintro ⟨x₀, u, rfl⟩
    have hderiv : deriv (fun l : ℝ => x₀ + l • u) = fun _ => u := funext fun l => by
      simpa using (((hasDerivAt_id l).smul_const u).const_add x₀).deriv
    refine ⟨contDiff_const.add (contDiff_id.smul contDiff_const), fun _ => Set.mem_univ _,
      fun l => ?_⟩
    rw [hderiv, h0, neg_zero]
    exact hasDerivAt_const l u

end PhysicsMath.Relativity.General
