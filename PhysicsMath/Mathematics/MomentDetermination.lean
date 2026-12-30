module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Measures on `[0, 1]` and their moments

A finite measure on the unit interval is determined by its moments `∫ x^m`, and if the moments of
a family of measures of bounded mass converge to those of a measure, then so do the integrals of
all continuous functions. Both follow from Weierstrass' theorem. Pure analysis; nothing is assumed
about nature.

## Main results
- `integrable_of_continuousOn_unit`: continuous functions are integrable
- `tendsto_integral_of_tendsto_moments`
- `measure_eq_of_moments_eq`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Polynomial
open scoped Topology

variable {μ ν : Measure ℝ} {f g : ℝ → ℝ}

/-- A function that is continuous on `[0, 1]` is integrable for a finite measure on `[0, 1]`. -/
theorem integrable_of_continuousOn_unit [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (Icc 0 1)) : Integrable f μ := by
  have h := hf.integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- Functions that differ by at most `C` on `[0, 1]` have integrals that differ by at most
`C` times the total mass. -/
theorem abs_integral_sub_integral_le [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {C : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ C) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ C * μ.real univ := by
  rw [← integral_sub (integrable_of_continuousOn_unit hμ hf)
    (integrable_of_continuousOn_unit hμ hg), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [hμ] with x hx
  exact h x hx

/-- The integral of a polynomial is the combination of the moments. -/
theorem integral_polynomial_eval [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (p : ℝ[X]) :
    ∫ x, p.eval x ∂μ = ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * ∫ x, x ^ m ∂μ := by
  simp only [eval_eq_sum_range]
  have h : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) μ := fun m =>
    integrable_of_continuousOn_unit hμ (by fun_prop)
  rw [integral_finsetSum _ fun m _ => (h m).const_mul _]
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

/-- **Convergence of the moments**: for finite measures on `[0, 1]` of bounded mass whose moments
converge to those of `ν`, the integral of every continuous function converges. -/
theorem tendsto_integral_of_tendsto_moments {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (hμ : ∀ᶠ i in l, ∀ᵐ x ∂μ i, x ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1) {C : ℝ}
    (hC : ∀ᶠ i in l, (μ i).real univ ≤ C)
    (hm : ∀ m : ℕ, Tendsto (fun i => ∫ x, x ^ m ∂μ i) l (𝓝 (∫ x, x ^ m ∂ν)))
    (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D : ℝ := |C| + ν.real univ + 1 with hD
  have hD0 : 0 < D := by
    have : 0 ≤ ν.real univ := measureReal_nonneg
    positivity
  have hδ : 0 < ε / (3 * D) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf _ hδ
  have hpf : ∀ x ∈ Icc (0 : ℝ) 1, |f x - p.eval x| ≤ ε / (3 * D) := fun x hx => by
    rw [abs_sub_comm]
    exact (hp x hx).le
  have hpc : ContinuousOn (fun x => p.eval x) (Icc (0 : ℝ) 1) := p.continuousOn
  have hsmall : ∀ M : ℝ, 0 ≤ M → M ≤ D → ε / (3 * D) * M ≤ ε / 3 := fun M _ hM => by
    calc ε / (3 * D) * M ≤ ε / (3 * D) * D := by gcongr
      _ = ε / 3 := by field_simp
  have hpoly : ∀ᶠ i in l, dist (∫ x, p.eval x ∂μ i) (∫ x, p.eval x ∂ν) < ε / 3 := by
    have ht : Tendsto (fun i => ∑ m ∈ Finset.range (p.natDegree + 1),
        p.coeff m * ∫ x, x ^ m ∂μ i) l (𝓝 (∫ x, p.eval x ∂ν)) := by
      rw [integral_polynomial_eval hν]
      exact tendsto_finsetSum _ fun m _ => (hm m).const_mul _
    have h := Metric.tendsto_nhds.1 ht (ε / 3) (by positivity)
    filter_upwards [h, hμ] with i hi hiμ
    rwa [integral_polynomial_eval hiμ]
  filter_upwards [hpoly, hμ, hC] with i hi hiμ hiC
  have h1 : |(∫ x, f x ∂μ i) - ∫ x, p.eval x ∂μ i| ≤ ε / 3 :=
    (abs_integral_sub_integral_le hiμ hf hpc hpf).trans <| hsmall _ measureReal_nonneg <| by
      have : (0 : ℝ) ≤ ν.real univ := measureReal_nonneg
      linarith [le_abs_self C]
  have h2 : |(∫ x, f x ∂ν) - ∫ x, p.eval x ∂ν| ≤ ε / 3 :=
    (abs_integral_sub_integral_le hν hf hpc hpf).trans <| hsmall _ measureReal_nonneg <| by
      linarith [abs_nonneg C]
  rw [Real.dist_eq] at hi ⊢
  rw [abs_le] at h1 h2
  rw [abs_lt] at hi ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hi.1, hi.2]

/-- **The moments determine a finite measure on `[0, 1]`.** -/
theorem measure_eq_of_moments_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ m : ℕ, ∫ x, x ^ m ∂μ = ∫ x, x ^ m ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h := tendsto_integral_of_tendsto_moments (μ := fun _ : Unit => μ) (ν := ν) (l := ⊤)
    (C := μ.real univ) (Eventually.of_forall fun _ => hμ) hν
    (Eventually.of_forall fun _ => le_rfl)
    (fun m => by rw [hm m]; exact tendsto_const_nhds) f.continuous.continuousOn
  exact tendsto_nhds_unique tendsto_const_nhds h

end PhysicsMath.Mathematics
