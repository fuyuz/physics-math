module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.RiemannSum

/-!
# Midpoint sums

The mean of a continuous function over the midpoints of `n` equal parts of `[0, 1]`, or of the
symmetric interval `[-ω, ω]`, tends to its mean over the interval. Pure analysis; no physical
assumption is used.

## Main results
- `tendsto_equidistantSum`: the points `(k + c) / N` of `[0, 1]`
- `tendsto_midpointSum`: the interval `[0, 1]`
- `tendsto_sum_midpoints`: the interval `[-ω, ω]`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **Sums over equidistant points**: the mean of a continuous function over the points
`(k + c) / N`, `k < N`, tends to its integral over `[0, 1]`, whatever the shift `c`. -/
theorem tendsto_equidistantSum {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, f ((k + c) / N)) / N) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  have h := tendsto_cubeRiemannSum_family (d := 1)
    (Φ := fun p => f (p.2 0 + c * p.1)) (by fun_prop)
  have hint : ∫ y in Icc (0 : Fin 1 → ℝ) 1, f (y 0 + c * 0) = ∫ x in (0 : ℝ)..1, f x := by
    have hmp := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1
        = Icc (0 : Fin 1 → ℝ) 1 := by
      ext y
      simp [Pi.le_def, Fin.forall_fin_one]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), hpre]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, mul_zero, add_zero]
  rw [hint] at h
  refine h.congr fun N => ?_
  rw [pow_one, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun x => ?_
  rw [Equiv.funUnique_apply, Fin.default_eq_zero, add_div, mul_one_div]

/-- The midpoint sums of a continuous function tend to its integral. -/
theorem tendsto_midpointSum {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun N : ℕ => (∑ k : Fin N, f ((2 * k + 1) / (2 * N))) / N) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  refine (tendsto_equidistantSum hf (1 / 2)).congr fun N => ?_
  rw [← Fin.sum_univ_eq_sum_range fun k => f ((k + 1 / 2) / N)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

variable {ω : ℝ}

/-- The midpoints `-ω + (j + 1/2) 2ω/n`, `j < n`, of `n` equal parts of `[-ω, ω]`. -/
noncomputable def midpoints (ω : ℝ) (n : ℕ) : Fin n → ℝ :=
  fun j => -ω + 2 * ω * ((j : ℝ) + 1 / 2) / n

/-- The midpoint sums of a continuous function on `[-ω, ω]`. -/
theorem tendsto_sum_midpoints {f : ℝ → ℝ} (hf : Continuous f) (hω : ω ≠ 0) :
    Tendsto (fun n : ℕ => (∑ j, f (midpoints ω n j)) / n) atTop
      (𝓝 ((∫ ξ in -ω..ω, f ξ) / (2 * ω))) := by
  have h := tendsto_midpointSum (f := fun x => f (-ω + 2 * ω * x)) (by fun_prop)
  rw [intervalIntegral.integral_comp_add_mul _ (mul_ne_zero two_ne_zero hω), smul_eq_mul,
    inv_mul_eq_div, show -ω + 2 * ω * 0 = -ω by ring, show -ω + 2 * ω * 1 = ω by ring] at h
  refine h.congr fun n => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [midpoints]
  congr 1
  ring

end PhysicsMath.Mathematics
