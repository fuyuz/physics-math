module

public import PhysicsMath.Elasticity.Linear.Classification

/-!
# Each assumption on the strain energy is needed

For each of the three assumptions there is an energy that satisfies the other two and is not of the
form of Hooke's law.

## Main results
- `independent_quadratic`: `W G = tr G` (a stress in the undeformed body)
- `independent_rotationFree`: `W G = tr (G Gᵀ) = |∇u|²`
- `independent_isotropy`: `W G = ε₁₁²` (one preferred direction)
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Elasticity.Linear

/-- A quadratic form takes four times the value at twice the argument. -/
theorem IsQuadraticEnergy.apply_two_smul {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (h : IsQuadraticEnergy W) (G : Matrix (Fin 3) (Fin 3) ℝ) : W ((2 : ℝ) • G) = 4 * W G := by
  obtain ⟨B, hB⟩ := h
  rw [hB, hB]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Without the assumption that the energy is quadratic: the energy `tr G` of a body under
pressure in its undeformed state. -/
theorem independent_quadratic :
    ∃ W, IsRotationFree W ∧ IsIsotropicEnergy W ∧ ¬IsQuadraticEnergy W := by
  refine ⟨Matrix.trace, fun G A hA => ?_, fun R hR _ G => trace_conj hR G, fun h => ?_⟩
  · have h0 : A.trace = 0 := by
      have := congrArg Matrix.trace hA
      rw [Matrix.trace_transpose, Matrix.trace_neg] at this
      linarith
    rw [Matrix.trace_add, h0, add_zero]
  · have := h.apply_two_smul 1
    simp at this

/-- Without invariance under infinitesimal rotations: the energy `tr (G Gᵀ) = |∇u|²`. -/
theorem independent_rotationFree :
    ∃ W, IsQuadraticEnergy W ∧ IsIsotropicEnergy W ∧ ¬IsRotationFree W := by
  refine ⟨fun G => (G * Gᵀ).trace, ?_, fun R hR _ G => ?_, fun h => ?_⟩
  · refine ⟨LinearMap.mk₂ ℝ (fun G H => (G * Hᵀ).trace) ?_ ?_ ?_ ?_, fun G => rfl⟩
    · intro G₁ G₂ H
      rw [Matrix.add_mul, Matrix.trace_add]
    · intro c G H
      rw [Matrix.smul_mul, Matrix.trace_smul]
    · intro G H₁ H₂
      rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
    · intro c G H
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul]
  · have hsq : R * G * Rᵀ * (R * G * Rᵀ)ᵀ = R * (G * Gᵀ) * Rᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul]
    change (R * G * Rᵀ * (R * G * Rᵀ)ᵀ).trace = (G * Gᵀ).trace
    rw [hsq, trace_conj hR]
  · have := h 0 !![0, 1, 0; -1, 0, 0; 0, 0, 0]
      (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp)
    simp only [zero_add, Matrix.zero_mul, Matrix.trace_zero, Matrix.trace_fin_three,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at this
    norm_num [Matrix.cons_val_two] at this

/-- Without isotropy: the energy `ε₁₁²` of a body that resists stretching in one direction
only. -/
theorem independent_isotropy :
    ∃ W, IsQuadraticEnergy W ∧ IsRotationFree W ∧ ¬IsIsotropicEnergy W := by
  refine ⟨fun G => strain G 0 0 ^ 2, ?_, fun G A hA => ?_, fun h => ?_⟩
  · refine ⟨LinearMap.mk₂ ℝ (fun G H => strain G 0 0 * strain H 0 0) ?_ ?_ ?_ ?_,
      fun G => sq _⟩
    all_goals
      intros
      simp only [strain, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
  · change strain (G + A) 0 0 ^ 2 = strain G 0 0 ^ 2
    rw [strain_add_antisymm G hA]
  · have := h !![0, 1, 0; 1, 0, 0; 0, 0, -1]
      (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.det_fin_three]) (Matrix.diagonal ![1, 0, 0])
    simp only [strain, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] at this
    norm_num [Matrix.diagonal_apply, Matrix.cons_val_two] at this

end PhysicsMath.Elasticity.Linear
