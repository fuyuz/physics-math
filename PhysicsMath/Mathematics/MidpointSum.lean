module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.RiemannSum

/-!
# Midpoint sums

The mean of a continuous function over the midpoints `(2k+1)/(2N)` tends to its integral over
`[0, 1]`. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_midpointSum`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter
open scoped Topology

/-- The midpoint sums of a continuous function tend to its integral. -/
theorem tendsto_midpointSum {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun N : ℕ => (∑ k : Fin N, f ((2 * k + 1) / (2 * N))) / N) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  have h := tendsto_cubeRiemannSum_family (d := 1)
    (Φ := fun p => f (p.2 0 + p.1 / 2)) (by fun_prop)
  have hint : ∫ y in Icc (0 : Fin 1 → ℝ) 1, f (y 0 + 0 / 2) = ∫ x in (0 : ℝ)..1, f x := by
    have hmp := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1
        = Icc (0 : Fin 1 → ℝ) 1 := by
      ext y
      simp [Pi.le_def, Fin.forall_fin_one]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), hpre]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, zero_div, add_zero]
  rw [hint] at h
  refine h.congr fun N => ?_
  rw [pow_one]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun x => ?_
  congr 1
  rw [Equiv.funUnique_apply, Fin.default_eq_zero]
  ring

end PhysicsMath.Mathematics
