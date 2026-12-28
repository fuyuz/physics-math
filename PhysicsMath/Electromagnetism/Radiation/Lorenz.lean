module

public import PhysicsMath.Electromagnetism.Maxwell.Wave

/-!
# The field equations in the Lorenz gauge

For a potential with `∂_μ A^μ = 0` near an event, the left side of the field equations is the wave
operator applied to the potential: `∂_μ F^μν = □ A^ν`. The statement is local, so it also applies
to potentials with a singularity somewhere else, such as the potential of a point dipole.

## Physical assumptions
None: this is an identity for `C²` potentials.

## Main definitions
- `lorenzDivergence A x`: `∂_μ A^μ`

## Main results
- `sum_partialDeriv_fieldStrengthUp_of_lorenz`: `∂_μ F^μν = η^νν □ A_ν` in the Lorenz gauge

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.3
-/

@[expose] public section

open Filter PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell
open scoped Topology ContDiff

namespace PhysicsMath.Electromagnetism.Radiation

/-- The divergence `∂_μ A^μ = ∑ η^μμ ∂_μ A_μ` of the potential; the Lorenz gauge condition is
that it vanishes. -/
noncomputable def lorenzDivergence (A : Potential) (x : FourVector) : ℝ :=
  ∑ μ, metricSign μ * partialDeriv μ (fun y => A y μ) x

theorem differentiableAt_partialDeriv_of_contDiffAt {f : FourVector → ℝ} {x : FourVector}
    (hf : ContDiffAt ℝ 2 f x) (μ : Fin 4) : DifferentiableAt ℝ (partialDeriv μ f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

/-- Partial derivatives commute at a point near which the function is `C²`. -/
theorem partialDeriv_comm_of_contDiffAt {f : FourVector → ℝ} {x : FourVector}
    (hf : ContDiffAt ℝ 2 f x) (μ ν : Fin 4) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h : ∀ α β : Fin 4, partialDeriv α (partialDeriv β f) x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
    intro α β
    have : partialDeriv β f = fun y => fderiv ℝ f y (Pi.single β 1) := rfl
    rw [partialDeriv, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- In the Lorenz gauge the field equations are wave equations: `∂_μ F^μν = η^νν □ A_ν`. -/
theorem sum_partialDeriv_fieldStrengthUp_of_lorenz {A : Potential} {x : FourVector}
    (hA : ContDiffAt ℝ 2 A x) (hL : ∀ᶠ y in 𝓝 x, lorenzDivergence A y = 0) (ν : Fin 4) :
    ∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x
      = metricSign ν * dalembertian (fun y => A y ν) x := by
  have hc : ∀ μ, ContDiffAt ℝ 2 (fun y => A y μ) x := contDiffAt_pi.1 hA
  have hd : ∀ μ κ, DifferentiableAt ℝ (partialDeriv κ fun y => A y μ) x := fun μ κ =>
    differentiableAt_partialDeriv_of_contDiffAt (hc μ) κ
  have h1 : ∀ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x
      = metricSign ν * (metricSign μ * partialDeriv μ (partialDeriv μ fun y => A y ν) x)
        - metricSign ν * (metricSign μ * partialDeriv ν (partialDeriv μ fun y => A y μ) x) := by
    intro μ
    have h : (fun y => fieldStrengthUp A y μ ν) = fun y => metricSign μ * metricSign ν
        * (partialDeriv μ (fun w => A w ν) y - partialDeriv ν (fun w => A w μ) y) := rfl
    rw [h, partialDeriv_const_mul _ ((hd ν μ).fun_sub (hd μ ν)),
      partialDeriv_sub (hd ν μ) (hd μ ν), partialDeriv_comm_of_contDiffAt (hc μ) μ ν]
    ring
  have h0 : ∑ μ, metricSign μ * partialDeriv ν (partialDeriv μ fun y => A y μ) x = 0 := by
    have h2 : partialDeriv ν (lorenzDivergence A) x = 0 := by
      have he : lorenzDivergence A =ᶠ[𝓝 x] fun _ => 0 := hL
      rw [partialDeriv, he.fderiv_eq]
      simp
    have h3 : lorenzDivergence A = fun y => ∑ μ, metricSign μ * partialDeriv μ (fun w => A w μ) y :=
      rfl
    rw [h3, partialDeriv_sum fun μ _ => (hd μ μ).const_mul _] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun μ _ => (partialDeriv_const_mul _ (hd μ μ)).symm
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero, dalembertian]

end PhysicsMath.Electromagnetism.Radiation
