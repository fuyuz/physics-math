module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.Optics.Crystals.Fresnel

/-!
# Conical refraction

Along an optic axis `s` of a biaxial crystal both indices are `n² = ε₁`, and every displacement `D`
orthogonal to `s` belongs to a wave. The energy of these waves does not run along `s`: the
directions `S/(s·S)` of the flux `S = E × B` lie on a circle through `s`. This is the cone of
Hamilton's conical refraction.

## Physical assumptions
Those of `Crystals/Basic.lean` with `D = εE`, `ε = diag(ε₀, ε₁, ε₂)`, `ε₀ < ε₁ < ε₂`. The waves
are plane waves; the intensity pattern behind a slab, which needs beams of finite width, is not
treated.

Not covered: conical diffraction of a beam of finite width, and external conical refraction.

## Main results
- `OpticAxis.isCrystalWave`: along an optic axis every direction of `D` is allowed
- `OpticAxis.ray`: the direction of the energy for a given `D`
- `OpticAxis.setOf_ray_eq_circle`: these directions form a circle through `s`

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
- M. V. Berry, M. R. Jeffrey, J. G. Lunney, *Conical diffraction: observations and theory*,
  Proc. R. Soc. A **462**, 1629 (2006)
-/

@[expose] public section

open Matrix Real

namespace PhysicsMath.Optics.Crystals

/-- A biaxial crystal `ε₀ < ε₁ < ε₂` with the optic axis `(α, 0, β)`:
`α²(1/ε₁ - 1/ε₂) = β²(1/ε₀ - 1/ε₁)`. -/
structure OpticAxis (a : Fin 3 → ℝ) (α β : ℝ) : Prop where
  pos : 0 < a 0
  lt₀₁ : a 0 < a 1
  lt₁₂ : a 1 < a 2
  unit : α ^ 2 + β ^ 2 = 1
  axis : α ^ 2 * ((a 1)⁻¹ - (a 2)⁻¹) = β ^ 2 * ((a 0)⁻¹ - (a 1)⁻¹)

variable {a : Fin 3 → ℝ} {α β : ℝ}

/-- The displacement `(β t, u, -α t)`, the general vector orthogonal to the optic axis. -/
def axisDisplacement (α β t u : ℝ) : Fin 3 → ℝ := ![β * t, u, -(α * t)]

/-- The electric field `E = ε⁻¹ D` for this displacement. -/
noncomputable def axisField (a : Fin 3 → ℝ) (α β t u : ℝ) : Fin 3 → ℝ :=
  ![β * t / a 0, u / a 1, -(α * t) / a 2]

/-- Every vector orthogonal to `(α, 0, β)` is of the form `(β t, u, -α t)`. -/
theorem OpticAxis.exists_axisDisplacement (h : OpticAxis a α β) {d : Fin 3 → ℝ}
    (hd : ![α, 0, β] ⬝ᵥ d = 0) : ∃ t u, d = axisDisplacement α β t u := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero] at hd
  refine ⟨β * d 0 - α * d 2, d 1, funext fun i => ?_⟩
  fin_cases i <;> simp [axisDisplacement]
  · linear_combination (-d 0) * h.unit + α * hd
  · linear_combination (-d 2) * h.unit + β * hd

theorem OpticAxis.inv_middle (h : OpticAxis a α β) :
    β ^ 2 / a 0 + α ^ 2 / a 2 = (a 1)⁻¹ := by
  have e := h.axis
  have u := h.unit
  simp only [div_eq_mul_inv]
  linear_combination -e + (a 1)⁻¹ * u

/-- `κ = αβ(1/ε₀ - 1/ε₂)`, so that `s·E = κ t`. -/
noncomputable def axisCoupling (a : Fin 3 → ℝ) (α β : ℝ) : ℝ := α * β * ((a 0)⁻¹ - (a 2)⁻¹)

theorem dotProduct_axisField (t u : ℝ) :
    ![α, 0, β] ⬝ᵥ axisField a α β t u = axisCoupling a α β * t := by
  simp only [axisField, axisCoupling, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- The part of `E` orthogonal to the optic axis is `D/ε₁`. -/
theorem OpticAxis.transverse_axisField (h : OpticAxis a α β) (t u : ℝ) :
    axisField a α β t u - (![α, 0, β] ⬝ᵥ axisField a α β t u) • ![α, 0, β]
      = (a 1)⁻¹ • axisDisplacement α β t u := by
  rw [dotProduct_axisField]
  have m := h.inv_middle
  have u1 := h.unit
  funext i
  fin_cases i <;>
    simp only [axisField, axisCoupling, axisDisplacement, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (β * t) * m - (β * t / a 0) * u1
  · ring
  · linear_combination (-(α * t)) * m + (α * t / a 2) * u1

/-- **Along an optic axis every direction of `D` is allowed**: each `D ⊥ s` belongs to a wave with
`n² = ε₁`. -/
theorem OpticAxis.isCrystalWave (h : OpticAxis a α β) {n : ℝ} (hn : n ^ 2 = a 1) (t u : ℝ) :
    IsCrystalWave (diagonal a) ![α, 0, β] n (complexVector (axisField a α β t u))
      ∧ diagonal a *ᵥ axisField a α β t u = axisDisplacement α β t u := by
  have h1 : 0 < a 1 := h.pos.trans h.lt₀₁
  have h0 := h.pos.ne'
  have h2 := (h1.trans h.lt₁₂).ne'
  have hD : diagonal a *ᵥ axisField a α β t u = axisDisplacement α β t u := by
    funext i
    have h1' := h1.ne'
    fin_cases i <;> simp [mulVec_diagonal, axisField, axisDisplacement] <;> field_simp
  refine ⟨?_, hD⟩
  have key : n ^ 2 • (axisField a α β t u
      - (![α, 0, β] ⬝ᵥ axisField a α β t u) • ![α, 0, β]) = axisDisplacement α β t u := by
    rw [h.transverse_axisField, smul_smul, hn, mul_inv_cancel₀ h1.ne', one_smul]
  rw [IsCrystalWave, displacement_complexVector, hD, complexVector_dotProduct]
  rw [← key]
  funext i
  simp only [complexVector, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]

/-- The radius of the circle of ray directions, `ρ = ε₁ αβ (1/ε₀ - 1/ε₂)/2`. -/
noncomputable def coneRadius (a : Fin 3 → ℝ) (α β : ℝ) : ℝ := a 1 * axisCoupling a α β / 2

/-- The direction `S/(s·S)` of the energy flux of the wave along the optic axis with the fields
`E = ε⁻¹D` and `B = n s × E`. -/
noncomputable def rayDirection (a : Fin 3 → ℝ) (α β n t u : ℝ) : Fin 3 → ℝ :=
  let S := axisField a α β t u ⨯₃ (n • (![α, 0, β] ⨯₃ axisField a α β t u))
  (![α, 0, β] ⬝ᵥ S)⁻¹ • S

/-- The circle of radius `ρ` through `s`, with the centre `s - ρ(β, 0, -α)`. -/
noncomputable def coneCircle (a : Fin 3 → ℝ) (α β ψ : ℝ) : Fin 3 → ℝ :=
  ![α, 0, β] - coneRadius a α β • ![β, 0, -α]
    - coneRadius a α β • (cos ψ • ![β, 0, -α] + sin ψ • ![0, 1, 0])

/-- The direction of the energy of the wave with `D = (β t, u, -α t)`. -/
theorem OpticAxis.ray (h : OpticAxis a α β) {n t u : ℝ} (hn : n ≠ 0) (htu : t ^ 2 + u ^ 2 ≠ 0) :
    rayDirection a α β n t u = ![α, 0, β]
      - (a 1 * axisCoupling a α β * t / (t ^ 2 + u ^ 2)) • axisDisplacement α β t u := by
  have h1 : (0 : ℝ) < a 1 := h.pos.trans h.lt₀₁
  set s : Fin 3 → ℝ := ![α, 0, β] with hs
  set E := axisField a α β t u with hE
  set D := axisDisplacement α β t u with hD
  have hss : s ⬝ᵥ s = 1 := by
    simp [hs, dotProduct, Fin.sum_univ_three, ← sq, h.unit]
  have hsD : s ⬝ᵥ D = 0 := by
    simp [hs, hD, axisDisplacement, dotProduct, Fin.sum_univ_three]
    ring
  have hDD : D ⬝ᵥ D = t ^ 2 + u ^ 2 := by
    simp only [hD, axisDisplacement, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination t ^ 2 * h.unit
  set c := s ⬝ᵥ E with hc
  have hct : c = axisCoupling a α β * t := dotProduct_axisField t u
  have hEc : E = c • s + (a 1)⁻¹ • D := by
    have := h.transverse_axisField t u
    rw [← hs, ← hE, ← hD, ← hc] at this
    rw [← this]
    module
  have hEE : E ⬝ᵥ E = c ^ 2 + (a 1)⁻¹ ^ 2 * (t ^ 2 + u ^ 2) := by
    rw [hEc]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hss,
      hsD, dotProduct_comm D s, hDD]
    ring
  have hS : E ⨯₃ (n • (s ⨯₃ E)) = n • ((E ⬝ᵥ E) • s - c • E) := by
    rw [map_smul, cross_cross_eq_smul_sub_smul', ← hc]
  have hsS : s ⬝ᵥ (n • ((E ⬝ᵥ E) • s - c • E)) = n * ((a 1)⁻¹ ^ 2 * (t ^ 2 + u ^ 2)) := by
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, hss, ← hc, hEE]
    simp only [smul_eq_mul]
    ring
  have hE2 : (E ⬝ᵥ E) • s - c • E
      = ((a 1)⁻¹ ^ 2 * (t ^ 2 + u ^ 2)) • s - (c * (a 1)⁻¹) • D := by
    rw [hEE]
    conv_lhs => arg 2; rw [hEc]
    module
  rw [rayDirection]
  simp only [← hs, ← hE]
  rw [hS, hsS, smul_smul, mul_inv, mul_comm n⁻¹, mul_assoc, inv_mul_cancel₀ hn, mul_one, hE2,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2
      (inv_ne_zero h1.ne')) htu), one_smul, hct]
  congr 2
  field_simp

/-- **Conical refraction**: the directions of the energy of all waves along an optic axis are the
points of a circle that passes through `s`. -/
theorem OpticAxis.setOf_ray_eq_circle (h : OpticAxis a α β) {n : ℝ} (hn : n ≠ 0) :
    {r | ∃ t u, t ^ 2 + u ^ 2 ≠ 0 ∧ r = rayDirection a α β n t u}
      = Set.range (coneCircle a α β) := by
  have key : ∀ ρ φ : ℝ, 0 < ρ → rayDirection a α β n (ρ * cos φ) (ρ * sin φ)
      = coneCircle a α β (2 * φ) := by
    intro ρ φ hρ
    have hsum : (ρ * cos φ) ^ 2 + (ρ * sin φ) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * cos_sq_add_sin_sq φ
    rw [h.ray hn (by rw [hsum]; exact pow_ne_zero 2 hρ.ne'), hsum, coneCircle, coneRadius,
      cos_two_mul, sin_two_mul]
    have hsc := cos_sq_add_sin_sq φ
    have hρ' := hρ.ne'
    funext i
    fin_cases i <;>
      simp only [axisDisplacement, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      field_simp <;> ring
  ext r
  constructor
  · rintro ⟨t, u, htu, rfl⟩
    set z : ℂ := (t : ℂ) + (u : ℂ) * Complex.I with hz
    have hz0 : z ≠ 0 := by
      intro h0
      have := congrArg Complex.normSq h0
      rw [hz, Complex.normSq_add_mul_I, map_zero] at this
      exact htu this
    have ht : ‖z‖ * cos z.arg = t := by rw [Complex.norm_mul_cos_arg]; simp [hz]
    have hu : ‖z‖ * sin z.arg = u := by rw [Complex.norm_mul_sin_arg]; simp [hz]
    refine ⟨2 * z.arg, ?_⟩
    rw [← key ‖z‖ z.arg (norm_pos_iff.2 hz0), ht, hu]
  · rintro ⟨ψ, rfl⟩
    refine ⟨1 * cos (ψ / 2), 1 * sin (ψ / 2), ?_, ?_⟩
    · rw [one_mul, one_mul, cos_sq_add_sin_sq]
      exact one_ne_zero
    · rw [key 1 (ψ / 2) one_pos, mul_div_cancel₀ _ two_ne_zero]

end PhysicsMath.Optics.Crystals
