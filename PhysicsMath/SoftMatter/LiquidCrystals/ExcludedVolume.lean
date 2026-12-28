module

public import PhysicsMath.SoftMatter.LiquidCrystals.RodKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The excluded volume of two thin rods

Two rods are segments of length `L` with the directions `n` and `m`; their thickness is described by
the distance `D` within which their axes may not come. The positions of the second rod relative to
the first that are forbidden fill at least the volume `2 L² D |n × m|`: a box around the
parallelogram of the two directions. This is the leading term for `D ≪ L` that enters Onsager's
second virial coefficient.

## Physical assumptions
Hard rods modelled as segments that keep the distance `D`.

## Main definitions
- `excludedDisplacements`: the displacements for which the two segments come within `D`

## Main results
- `le_volume_excludedDisplacements`: their volume is at least `2 L² D |n × m|`

## Not covered
The matching upper bound `2 L² D |n × m| + O(D²)`: the caps at the ends of the rods.

## References
- L. Onsager, *The effects of shape on the interaction of colloidal particles*, Ann. N.Y. Acad.
  Sci. **51**, 627 (1949)
-/

@[expose] public section

open Real MeasureTheory Matrix Set PhysicsMath.Mathematics

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {L : ℝ}

/-- The displacements `r` of the second rod for which the points `s n` of the first and `r + t m` of
the second rod come within the distance `D`, for some `s, t ∈ [0, L]`. -/
def excludedDisplacements (L D : ℝ) (n m : Space3) : Set Space3 :=
  {r | ∃ s ∈ Icc 0 L, ∃ t ∈ Icc 0 L, radiusSq (s • n - (r + t • m)) ≤ D ^ 2}

/-- **The excluded volume of two thin rods** is at least `2 L² D |n × m|`. -/
theorem le_volume_excludedDisplacements (hL : 0 ≤ L) (D : ℝ) (n m : Space3) :
    ENNReal.ofReal (2 * L ^ 2 * D * rodSine n m) ≤ volume (excludedDisplacements L D n m) := by
  rcases (rodSine_nonneg n m).eq_or_lt with h0 | h0
  · simp [← h0]
  set c := n ⨯₃ m with hc
  set w : Space3 := (rodSine n m)⁻¹ • c with hw
  have hcc : c ⬝ᵥ c = rodSine n m ^ 2 := by
    rw [rodSine, ← hc, radius, sq_sqrt (radiusSq_nonneg _), radiusSq_eq_dotProduct_self]
  have hww : w ⬝ᵥ w = 1 := by
    rw [hw, smul_dotProduct, dotProduct_smul, hcc, smul_eq_mul, smul_eq_mul]
    field_simp
  -- the matrix with the columns `n`, `-m` and the unit normal `w`
  set A : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![n, -m, w]).transpose with hA
  have hdet : A.det = -rodSine n m := by
    rw [hA, det_transpose]
    have h1 : (Matrix.of ![n, -m, w]).det = -(w ⬝ᵥ c) := by
      rw [hc, Matrix.det_fin_three]
      simp only [of_apply, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply]
      ring
    rw [h1, hw, smul_dotProduct, hcc, smul_eq_mul]
    field_simp
  set box : Set Space3 := Set.univ.pi ![Icc 0 L, Icc 0 L, Icc (-D) D] with hbox
  have hsub : A.mulVecLin '' box ⊆ excludedDisplacements L D n m := by
    rintro r ⟨x, hx, rfl⟩
    have h1 := hx 0 (mem_univ _)
    have h2 := hx 1 (mem_univ _)
    have h3 := hx 2 (mem_univ _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    refine ⟨x 0, h1, x 1, h2, ?_⟩
    have h4 : x 0 • n - (A.mulVecLin x + x 1 • m) = -(x 2 • w) := by
      funext i
      simp only [hA, mulVecLin_apply, mulVec, dotProduct, transpose_apply, of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rw [h4, radiusSq_eq_dotProduct_self, neg_dotProduct_neg, smul_dotProduct, dotProduct_smul,
      hww, smul_eq_mul, smul_eq_mul, mul_one, ← sq]
    exact sq_le_sq' h3.1 h3.2
  refine le_of_eq_of_le ?_ (measure_mono hsub)
  have hvol : volume box = ENNReal.ofReal (L * L * (2 * D)) := by
    rw [hbox, volume_pi_pi, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.volume_Icc,
      sub_zero, sub_neg_eq_add]
    rw [← two_mul, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul (mul_nonneg hL hL)]
  rw [Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, hdet, abs_neg, abs_of_pos h0, hvol,
    ← ENNReal.ofReal_mul h0.le]
  congr 1
  ring

end PhysicsMath.SoftMatter.LiquidCrystals
