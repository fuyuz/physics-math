module

public import PhysicsMath.ClassicalMechanics.Oscillations.Stability

/-!
# Example: two equal masses coupled by springs

Two masses `m` on a line, each tied to a wall by a spring of constant `k` and to each other by a
spring of constant `κ`:
`T = m (q̇₁² + q̇₂²)/2`, `V = k (q₁² + q₂²)/2 + κ (q₂ - q₁)²/2`.
The normal modes are the motion in phase, `q₁ = q₂`, with `ω² = k/m`, and the motion in opposite
phase, `q₁ = -q₂`, with `ω² = (k + 2κ)/m`.

## Main results
- `coupledModes`: the normal modes
- `isSolution_coupled_iff`: the general solution
-/

@[expose] public section

open Real

namespace PhysicsMath.ClassicalMechanics.Oscillations

/-- The bilinear form `(v, w) ↦ a (v₁w₁ + v₂w₂) + c (v₂ - v₁)(w₂ - w₁)` on `ℝ²`. -/
noncomputable def coupledForm (a c : ℝ) : (Fin 2 → ℝ) →L[ℝ] StrongDual ℝ (Fin 2 → ℝ) :=
  let x (i : Fin 2) : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj i
  a • ((x 0).smulRight (x 0) + (x 1).smulRight (x 1))
    + c • (x 1 - x 0).smulRight (x 1 - x 0)

theorem coupledForm_apply (a c : ℝ) (v w : Fin 2 → ℝ) :
    coupledForm a c v w = a * (v 0 * w 0 + v 1 * w 1) + c * ((v 1 - v 0) * (w 1 - w 0)) := by
  simp [coupledForm]
  ring

/-- Two masses `m` with wall springs `k` and coupling spring `κ`. -/
noncomputable def coupledMasses (m k κ : ℝ) (hm : 0 < m) : OscillatingSystem (Fin 2 → ℝ) where
  mass := coupledForm m 0
  mass_symm := fun v w => by simp only [coupledForm_apply]; ring
  mass_pos := fun v hv => by
    have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    rw [coupledForm_apply, zero_mul, add_zero]
    refine mul_pos hm ?_
    rcases this with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 1)]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 0)]
  stiffness := coupledForm k κ
  stiffness_symm := fun v w => by simp only [coupledForm_apply]; ring

/-- The mode vectors `(1, 1)/√(2m)` and `(1, -1)/√(2m)`. -/
noncomputable def coupledModeVector (m : ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  (√(2 * m))⁻¹ • ![![1, 1], ![1, -1]] i

/-- The normal modes of the coupled masses, with `ω² = k/m` and `ω² = (k + 2κ)/m`. -/
noncomputable def coupledModes (m k κ : ℝ) (hm : 0 < m) :
    NormalModes (coupledMasses m k κ hm) (Fin 2) :=
  have hs : (√(2 * m))⁻¹ * (√(2 * m))⁻¹ = (2 * m)⁻¹ := by
    rw [← mul_inv, mul_self_sqrt (by positivity)]
  have hM : ∀ i j, (coupledMasses m k κ hm).mass (coupledModeVector m i) (coupledModeVector m j)
      = if i = j then 1 else 0 := fun i j => by
    change coupledForm m 0 _ _ = _
    rw [coupledForm_apply]
    have h2 : m * (2 * m)⁻¹ * 2 = 1 := by field_simp
    simp only [coupledModeVector, Pi.smul_apply, smul_eq_mul]
    generalize (√(2 * m))⁻¹ = s at hs ⊢
    fin_cases i <;> fin_cases j <;> simp <;> linear_combination (2 * m) * hs + h2
  have hli : LinearIndependent ℝ (coupledModeVector m) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg ((coupledMasses m k κ hm).mass (coupledModeVector m j)) hg
    rw [map_sum, map_zero] at this
    simpa only [map_smul, hM, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, reduceIte] using this
  { basis := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    eigenvalue := ![k / m, (k + 2 * κ) / m]
    mass_eq := fun i j => by
      simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using hM i j
    stiffness_eq := fun i j => by
      simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
      change coupledForm k κ _ _ = _
      rw [coupledForm_apply]
      have h2 : ∀ c : ℝ, c * (2 * m)⁻¹ * 2 = c / m := fun c => by field_simp
      simp only [coupledModeVector, Pi.smul_apply, smul_eq_mul]
      generalize (√(2 * m))⁻¹ = s at hs ⊢
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination (2 * k) * hs + h2 k
      · linear_combination (2 * k + 4 * κ) * hs + h2 (k + 2 * κ) }

/-- **The motion of the coupled masses**: a superposition of the motion in phase, with frequency
`√(k/m)`, and in opposite phase, with frequency `√((k + 2κ)/m)`. -/
theorem isSolution_coupled_iff {m k κ : ℝ} (hm : 0 < m) (hk : 0 < k) (hκ : 0 ≤ κ)
    (q : ℝ → Fin 2 → ℝ) :
    (coupledMasses m k κ hm).IsSolution q ↔ ∃ a b c d : ℝ, q = fun t =>
      (a * cos (√(k / m) * t) + b * sin (√(k / m) * t)) • ![1, 1]
      + (c * cos (√((k + 2 * κ) / m) * t) + d * sin (√((k + 2 * κ) / m) * t)) • ![1, -1] := by
  have hpos : ∀ i, 0 < (coupledModes m k κ hm).eigenvalue i := fun i => by
    fin_cases i
    · exact div_pos hk hm
    · exact div_pos (by linarith) hm
  set s := (√(2 * m))⁻¹ with hs
  have hs0 : s ≠ 0 := inv_ne_zero (sqrt_pos.2 (by positivity)).ne'
  have hb : ∀ i, (coupledModes m k κ hm).basis i = s • ![![1, 1], ![1, -1]] i := fun i => by
    simp only [coupledModes, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  have h0 : (coupledModes m k κ hm).eigenvalue 0 = k / m := rfl
  have h1 : (coupledModes m k κ hm).eigenvalue 1 = (k + 2 * κ) / m := rfl
  rw [(coupledModes m k κ hm).isSolution_iff_cos_sin hpos]
  simp only [Fin.sum_univ_two, h0, h1, hb, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_smul]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a 0 * s, b 0 * s, a 1 * s, b 1 * s, funext fun t => ?_⟩
    congr 2 <;> ring
  · rintro ⟨a, b, c, d, rfl⟩
    refine ⟨![a / s, c / s], ![b / s, d / s], funext fun t => ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2 <;> field_simp

end PhysicsMath.ClassicalMechanics.Oscillations
