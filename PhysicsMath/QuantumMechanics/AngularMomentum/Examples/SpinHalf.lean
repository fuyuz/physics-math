module

public import PhysicsMath.QuantumMechanics.AngularMomentum.Rotations
public import PhysicsMath.QuantumMechanics.Foundations.Examples.SpinHalf

/-!
# Spin 1/2 as an angular momentum

The spin `1/2` of `Foundations/Examples/SpinHalf`, with `S_k = (ħ/2) σ_k`, is the case `j = 1/2`
of the representations `spinRep`.

## Main results
- `spinHalf_J`: the components are `(ħ/2) σ_x`, `(ħ/2) σ_y`, `(ħ/2) σ_z`
- `spinHalf_sq`: `S² = (3/4) ħ²`
- `spinHalf_rotation_two_pi`: a rotation by `2π` is `-1`

## Not covered
The motion of the particle that carries the spin (orbital degrees of freedom).

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.2
-/

@[expose] public section

open Matrix

namespace PhysicsMath.QuantumMechanics.AngularMomentum

open Foundations Foundations.SpinHalf

/-- The spin `1/2`: the representation with `j = 1/2` on `ℂ²`. -/
noncomputable def spinHalf (ħ : ℝ) (hħ : 0 < ħ) : Triple ħ Spinor := spinRep ħ 1 hħ

variable (ħ : ℝ) (hħ : 0 < ħ)

/-- **The components of spin `1/2` are `ħ/2` times the Pauli matrices.** -/
theorem spinHalf_J :
    (spinHalf ħ hħ).J 0 = ((ħ / 2 : ℝ) : ℂ) • (pauliX : Spinor →L[ℂ] Spinor) ∧
      (spinHalf ħ hħ).J 1 = ((ħ / 2 : ℝ) : ℂ) • (pauliY : Spinor →L[ℂ] Spinor) ∧
      (spinHalf ħ hħ).J 2 = ((ħ / 2 : ℝ) : ℂ) • (pauliZ : Spinor →L[ℂ] Spinor) := by
  have h0 : (spinHalf ħ hħ).J 0
      = (2⁻¹ : ℂ) • (matrixOp (raiseMatrix ħ 1) + star (matrixOp (raiseMatrix ħ 1))) := rfl
  have h1 : (spinHalf ħ hħ).J 1
      = (-(Complex.I / 2)) • (matrixOp (raiseMatrix ħ 1) - star (matrixOp (raiseMatrix ħ 1))) :=
    rfl
  have h2 : (spinHalf ħ hħ).J 2 = matrixOp (thirdMatrix ħ 1) := rfl
  have hr : raiseMatrix ħ 1 = !![0, (ħ : ℂ); 0, 0] := by
    ext k l
    fin_cases k <;> fin_cases l <;> norm_num [raiseMatrix]
  refine ⟨?_, ?_, ?_⟩
  · change _ = ((ħ / 2 : ℝ) : ℂ) • matrixOp !![0, 1; 1, 0]
    rw [h0, ← map_star, ← map_add, ← map_smul, ← map_smul, hr]
    congr 1
    ext k l
    fin_cases k <;> fin_cases l <;> simp [star_eq_conjTranspose] <;> ring
  · change _ = ((ħ / 2 : ℝ) : ℂ) • matrixOp !![0, -Complex.I; Complex.I, 0]
    rw [h1, ← map_star, ← map_sub, ← map_smul, ← map_smul, hr]
    congr 1
    ext k l
    fin_cases k <;> fin_cases l <;> simp [star_eq_conjTranspose] <;> ring
  · change _ = ((ħ / 2 : ℝ) : ℂ) • matrixOp !![1, 0; 0, -1]
    rw [h2, ← map_smul]
    congr 1
    ext k l
    fin_cases k <;> fin_cases l <;> simp [thirdMatrix] <;> ring

/-- `S² = (3/4) ħ²` for spin `1/2`. -/
theorem spinHalf_sq : (spinHalf ħ hħ).sq = ((3 / 4 * ħ ^ 2 : ℝ) : ℂ) • 1 := by
  refine (spinRep_sq ħ 1 hħ).trans ?_
  rw [casimir]
  congr 2
  push_cast
  ring

/-- **A rotation of a spin `1/2` by `2π` is `-1`.** -/
theorem spinHalf_rotation_two_pi {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) :
    (spinHalf ħ hħ).rotation m (2 * Real.pi) = -1 := by
  refine (Triple.rotation_two_pi_spinRep ħ hħ 1 hm).trans ?_
  rw [pow_one, neg_one_smul]

end PhysicsMath.QuantumMechanics.AngularMomentum
