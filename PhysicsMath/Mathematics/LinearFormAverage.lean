module

public import PhysicsMath.Mathematics.ComplexRadialIntegrals

/-!
# The square of a linear form against a radial function on `ℝ³`

`∫ |∑ c_i x_i|² f(|x|) d³x = (∑ |c_i|²/3) ∫ |x|² f(|x|) d³x`: the average of the square of a
linear form over the directions. Pure mathematics; no physical assumption is used.

## Main results
- `integral_norm_sq_linearForm_mul_radial`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex MeasureTheory
open scoped ComplexConjugate

theorem integral_norm_sq_linearForm_mul_radial (c : Fin 3 → ℂ) {f : ℝ → ℝ}
    (hf0 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖)
    (hf2 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 * f ‖x‖) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ‖∑ i, c i * (x i : ℂ)‖ ^ 2 * f ‖x‖
      = (∑ i, ‖c i‖ ^ 2) / 3 * ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 * f ‖x‖ := by
  set F : ℝ → ℂ := fun r => (f r : ℂ) with hF
  have h0 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => F ‖x‖ := hf0.ofReal
  have h2 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => (‖x‖ : ℂ) ^ 2 * F ‖x‖ := by
    simpa [hF] using hf2.ofReal (𝕜 := ℂ)
  have hij : ∀ i j : Fin 3, Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      (x i : ℂ) * x j * F ‖x‖ := by
    intro i j
    refine h2.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x i : ℂ) * x j := by fun_prop
      exact hc.aestronglyMeasurable.mul h0.aestronglyMeasurable
    · simp only [norm_mul, sq, norm_real, norm_norm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j) (norm_nonneg _)
          (norm_nonneg _)) (norm_nonneg _)
  have hexp : ∀ x : EuclideanSpace ℝ (Fin 3),
      ((‖∑ i, c i * (x i : ℂ)‖ ^ 2 * f ‖x‖ : ℝ) : ℂ)
        = ∑ i, ∑ j, c i * conj (c j) * ((x i : ℂ) * x j * F ‖x‖) := by
    intro x
    rw [ofReal_mul, ofReal_pow, ← mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_ofReal]
    ring
  have hval : ∀ i j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), (x i : ℂ) * x j * F ‖x‖
      = if i = j then (∫ x : EuclideanSpace ℝ (Fin 3), (‖x‖ : ℂ) ^ 2 * F ‖x‖) / 3 else 0 := by
    intro i j
    split_ifs with h
    · subst h
      exact integral_coord_sq_mul_radial h2 h0 i
    · exact integral_coord_mul_coord_radial_of_ne F h
  have e : (∫ x : EuclideanSpace ℝ (Fin 3), (‖x‖ : ℂ) ^ 2 * F ‖x‖)
      = ((∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 * f ‖x‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp [hF]
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hij i j).const_mul _]
  simp only [integral_finsetSum _ fun j _ => (hij _ j).const_mul _, integral_const_mul, hval,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_conj', e]
  rw [← Finset.sum_mul]
  push_cast
  ring

end PhysicsMath.Mathematics
