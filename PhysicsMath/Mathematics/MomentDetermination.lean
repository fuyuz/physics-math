module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import PhysicsMath.Mathematics.MomentConvergence

/-!
# Measures on `[0, 1]` and their moments

A finite measure on the unit interval is determined by its moments `∫ x^m`. This follows from
the convergence theorem of `MomentConvergence.lean`, that is from Weierstrass' theorem. Pure
analysis; nothing is assumed about nature.

## Main results
- `integral_polynomial_eval`: the integral of a polynomial in terms of the moments
- `measure_eq_of_moments_eq`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Polynomial
open scoped Topology

variable {μ ν : Measure ℝ} {f g : ℝ → ℝ}

/-- Functions that differ by at most `C` on `[0, 1]` have integrals that differ by at most
`C` times the total mass. -/
theorem abs_integral_sub_integral_le [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {C : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ C) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ C * μ.real univ := by
  rw [← integral_sub (integrable_of_continuousOn_of_ae_mem_Icc hμ hf)
    (integrable_of_continuousOn_of_ae_mem_Icc hμ hg), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [hμ] with x hx
  exact h x hx

/-- The integral of a polynomial is the combination of the moments. -/
theorem integral_polynomial_eval [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (p : ℝ[X]) :
    ∫ x, p.eval x ∂μ = ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * ∫ x, x ^ m ∂μ := by
  simp only [eval_eq_sum_range]
  have h : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) μ := fun m =>
    integrable_of_continuousOn_of_ae_mem_Icc hμ (by fun_prop)
  rw [integral_finsetSum _ fun m _ => (h m).const_mul _]
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

/-- **The moments determine a finite measure on `[0, 1]`.** -/
theorem measure_eq_of_moments_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ m : ℕ, ∫ x, x ^ m ∂μ = ∫ x, x ^ m ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h := tendsto_integral_of_tendsto_moments (ν := fun _ : Unit => μ) (ν₀ := ν) (l := ⊤)
    (Eventually.of_forall fun _ => ⟨inferInstance, hμ⟩) hν
    (fun m => by rw [hm m]; exact tendsto_const_nhds) f.continuous.continuousOn
  exact tendsto_nhds_unique tendsto_const_nhds h

end PhysicsMath.Mathematics
