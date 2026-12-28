module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.RiemannSum

/-!
# Midpoint sums on a symmetric interval

The mean of a continuous function over the midpoints of `n` equal parts of `[-ω, ω]` tends to its
mean over the interval. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_midpoint_sum`
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

variable {ω : ℝ}

/-- The midpoints `-ω + (j + 1/2) 2ω/n`, `j < n`, of `n` equal parts of `[-ω, ω]`. -/
noncomputable def midpoints (ω : ℝ) (n : ℕ) : Fin n → ℝ :=
  fun j => -ω + 2 * ω * ((j : ℝ) + 1 / 2) / n

/-- The midpoint Riemann sums of a continuous function on `[-ω, ω]`. -/
theorem tendsto_midpoint_sum {f : ℝ → ℝ} (hf : Continuous f) (hω : ω ≠ 0) :
    Tendsto (fun n : ℕ => (∑ j, f (midpoints ω n j)) / n) atTop
      (𝓝 ((∫ ξ in -ω..ω, f ξ) / (2 * ω))) := by
  set Φ : ℝ × (Fin 1 → ℝ) → ℝ := fun p => f (-ω + 2 * ω * (p.2 0 + p.1 / 2)) with hΦ
  have hc : Continuous Φ := hf.comp (by fun_prop)
  have h := tendsto_cubeRiemannSum_family hc
  have hint : ∫ y in Icc (0 : Fin 1 → ℝ) 1, Φ (0, y) = (∫ ξ in -ω..ω, f ξ) / (2 * ω) := by
    have h1 : ∫ y in Icc (0 : Fin 1 → ℝ) 1, Φ (0, y)
        = ∫ t in Icc (0 : ℝ) 1, f (-ω + 2 * ω * t) := by
      have hmp := volume_preserving_funUnique (Fin 1) ℝ
      have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc (0 : ℝ) 1
          = Icc (0 : Fin 1 → ℝ) 1 := by
        ext y
        simp [Pi.le_def, Fin.forall_fin_one]
      rw [← hpre]
      simp only [hΦ, zero_div, add_zero]
      exact hmp.setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
        (fun t => f (-ω + 2 * ω * t)) (Icc 0 1)
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_mul _ (mul_ne_zero two_ne_zero hω), smul_eq_mul,
      inv_mul_eq_div]
    congr 2 <;> ring
  rw [hint] at h
  refine h.congr fun n => ?_
  rw [pow_one]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun x => ?_
  simp only [hΦ, Equiv.funUnique_apply, midpoints, Fin.default_eq_zero]
  congr 1
  ring

end PhysicsMath.Mathematics
