module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PhysicsMath.Mathematics.TakagiFactorization
public import PhysicsMath.ParticlePhysics.FlavourMixing.Probability

/-!
# The masses of light neutrinos

A neutrino with a Dirac mass `m` to a partner that has a large Majorana mass `M` has the mass
matrix `(0 m; m M)`. One eigenvalue has the absolute value `μ ≈ m²/M`, the other is `M + μ`: the
heavier the partner, the lighter the neutrino. With several generations a change of the fields
brings the matrix to the blocks `-m M⁻¹ mᵀ` and `M`.

## Physical assumptions
The form of the mass matrix, with real `m` and `M > 0` for one generation and a symmetric
invertible `M` in general, is an input that describes the system.

## Main definitions
- `seesawMatrix`, `lightMass`, `seesawAngle`

## Main results
- `seesawMatrix_eq`: the diagonalization with a rotation, eigenvalues `-μ` and `M + μ`
- `seesawMatrix_takagi`: with the masses `μ`, `M + μ`, neither negative
- `lightMass_mul`, `lightMass_bounds`: `μ (M + μ) = m²` and `m²/M - m⁴/M³ ≤ μ ≤ m²/M`
- `tan_two_mul_seesawAngle`: `tan 2θ = 2m/M`
- `fromBlocks_congr`, `exists_lightMasses`: several generations

## Not covered
For several generations, bounds on the difference between the masses of the full matrix and those
of `-m M⁻¹ mᵀ`. The decays of the heavy neutrinos are in `ParticlePhysics/Leptogenesis/`.

## References
- P. Minkowski, *μ → eγ at a rate of one out of 10⁹ muon decays?*, Phys. Lett. B 67, 421 (1977)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

/-- The mass matrix `(0 m; m M)` of a neutrino and its heavy partner. -/
noncomputable def seesawMatrix (m M : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, (m : ℂ); m, M]

/-- The mass `μ = (√(M² + 4m²) - M)/2` of the light neutrino. -/
noncomputable def lightMass (m M : ℝ) : ℝ := (√(M ^ 2 + 4 * m ^ 2) - M) / 2

/-- The mixing angle of the neutrino with its heavy partner. -/
noncomputable def seesawAngle (m M : ℝ) : ℝ := Real.arctan (2 * m / M) / 2

variable {m M : ℝ}

theorem tan_two_mul_seesawAngle (m M : ℝ) : Real.tan (2 * seesawAngle m M) = 2 * m / M := by
  rw [seesawAngle, mul_div_cancel₀ _ two_ne_zero, Real.tan_arctan]

/-- **The diagonalization**: the eigenvalues are `-μ` and `M + μ`. -/
theorem seesawMatrix_eq (m : ℝ) (hM : 0 < M) :
    seesawMatrix m M = rotation (seesawAngle m M)
      * diagonal (fun i => ((![-lightMass m M, M + lightMass m M] i : ℝ) : ℂ))
      * (rotation (seesawAngle m M))ᴴ := by
  set θ := seesawAngle m M with hθ
  set S := √(M ^ 2 + 4 * m ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have h2 : 2 * θ = Real.arctan (2 * m / M) := by
    rw [hθ, seesawAngle, mul_div_cancel₀ _ two_ne_zero]
  have hsq : √(1 + (2 * m / M) ^ 2) = S / M := by
    have e : 1 + (2 * m / M) ^ 2 = (S / M) ^ 2 := by
      rw [div_pow S, hS, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    rw [e, Real.sqrt_sq (div_nonneg hS0.le hM.le)]
  have hcos : S * Real.cos (2 * θ) = M := by
    rw [h2, Real.cos_arctan, hsq]
    field_simp
  have hsin : S * Real.sin (2 * θ) = 2 * m := by
    rw [h2, Real.sin_arctan, hsq]
    field_simp
  have p := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_two_mul] at hcos
  rw [Real.sin_two_mul] at hsin
  have hμ : lightMass m M = (S - M) / 2 := by rw [lightMass, ← hS]
  have h00 : -lightMass m M * Real.cos θ ^ 2 + (M + lightMass m M) * Real.sin θ ^ 2 = 0 := by
    rw [hμ]
    linear_combination (-(1 : ℝ) / 2) * hcos + (M + S) / 2 * p
  have h01 : (M + lightMass m M - -lightMass m M) * (Real.sin θ * Real.cos θ) = m := by
    rw [hμ]
    linear_combination (1 : ℝ) / 2 * hsin
  have h11 : -lightMass m M * Real.sin θ ^ 2 + (M + lightMass m M) * Real.cos θ ^ 2 = M := by
    rw [hμ]
    linear_combination (1 : ℝ) / 2 * hcos + (M - S) / 2 * p
  have c00 := congrArg ofReal h00
  have c01 := congrArg ofReal h01
  have c11 := congrArg ofReal h11
  simp only [ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_zero]
    at c00 c01 c11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [seesawMatrix, rotation, Matrix.mul_apply (M := _ * diagonal _), mul_diagonal,
      conjTranspose_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Fin.zero_eta, Fin.mk_one, star_def, map_neg, conj_ofReal, ofReal_neg,
      ofReal_add]
  · linear_combination -c00
  · linear_combination -c01
  · linear_combination -c01
  · linear_combination -c11

theorem lightMass_nonneg (m M : ℝ) : 0 ≤ lightMass m M := by
  have h : M ≤ √(M ^ 2 + 4 * m ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  rw [lightMass]
  linarith

/-- **The product of the masses** is `m²`. -/
theorem lightMass_mul (m M : ℝ) : lightMass m M * (M + lightMass m M) = m ^ 2 := by
  have h : √(M ^ 2 + 4 * m ^ 2) ^ 2 = M ^ 2 + 4 * m ^ 2 := Real.sq_sqrt (by positivity)
  rw [lightMass]
  linear_combination (1 : ℝ) / 4 * h

/-- **The seesaw**: `m²/M - m⁴/M³ ≤ μ ≤ m²/M`. -/
theorem lightMass_bounds (m : ℝ) (hM : 0 < M) :
    m ^ 2 / M - m ^ 4 / M ^ 3 ≤ lightMass m M ∧ lightMass m M ≤ m ^ 2 / M := by
  have h0 := lightMass_nonneg m M
  have h := lightMass_mul m M
  have hup : lightMass m M ≤ m ^ 2 / M := by
    rw [le_div_iff₀ hM]
    nlinarith
  refine ⟨?_, hup⟩
  have e : lightMass m M = m ^ 2 / M - lightMass m M ^ 2 / M := by
    field_simp
    linear_combination h
  have e' : m ^ 4 / M ^ 3 = (m ^ 2 / M) ^ 2 / M := by
    field_simp
  rw [e']
  conv_rhs => rw [e]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hup 2) hM.le) _

/-- **Neither mass is negative** after a change of the phase of the light state:
`(0 m; m M) = U diag(μ, M + μ) Uᵀ` with a unitary `U`. -/
theorem seesawMatrix_takagi (m : ℝ) (hM : 0 < M) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ, seesawMatrix m M
      = U * diagonal (fun i => ((![lightMass m M, M + lightMass m M] i : ℝ) : ℂ)) * Uᵀ := by
  set R := rotation (seesawAngle m M) with hR
  set P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![I, 1] with hP
  have hPmem : P ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, hP, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    fin_cases i <;> simp [conj_I]
  refine ⟨R * P, mul_mem (rotation_mem_unitaryGroup _) hPmem, ?_⟩
  have hT : Rᵀ = Rᴴ := by
    ext i j
    rw [transpose_apply, conjTranspose_apply, hR]
    fin_cases i <;> fin_cases j <;> simp [rotation, -ofReal_cos, -ofReal_sin]
  have hPD : P * diagonal (fun i => ((![lightMass m M, M + lightMass m M] i : ℝ) : ℂ)) * P
      = diagonal (fun i => ((![-lightMass m M, M + lightMass m M] i : ℝ) : ℂ)) := by
    rw [hP, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    fin_cases i
    · simp only [Fin.zero_eta, cons_val_zero, ofReal_neg]
      linear_combination (lightMass m M : ℂ) * I_mul_I
    · simp only [Fin.mk_one, cons_val_one, cons_val_fin_one, one_mul, mul_one]
  rw [transpose_mul, hT, hP, diagonal_transpose, ← hP, seesawMatrix_eq m hM, ← hR, ← hPD]
  simp only [Matrix.mul_assoc]

/-! ### Several generations -/

variable {κ l : Type*} [Fintype κ] [DecidableEq κ] [Fintype l] [DecidableEq l]

/-- **The block form**: a change of the fields separates `-m M⁻¹ mᵀ` from `M`. -/
theorem fromBlocks_congr (m : Matrix κ l ℂ) {M : Matrix l l ℂ} (hM : Mᵀ = M)
    (hdet : IsUnit M.det) :
    fromBlocks 1 (-(m * M⁻¹)) 0 1 * fromBlocks 0 m mᵀ M * (fromBlocks 1 (-(m * M⁻¹)) 0 1)ᵀ
      = fromBlocks (-(m * M⁻¹ * mᵀ)) 0 0 M := by
  have hinv : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hM]
  have h₁ : m * M⁻¹ * M = m := nonsing_inv_mul_cancel_right _ _ hdet
  have h₂ : M * (M⁻¹ * mᵀ) = mᵀ := mul_nonsing_inv_cancel_left _ _ hdet
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_neg, transpose_mul, hinv, transpose_one, transpose_zero, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, h₁, h₂, add_neg_cancel, neg_zero]

/-- **The light masses**: `-m M⁻¹ mᵀ` is symmetric, so it has a factorization `U diag(d) Uᵀ` with
a unitary `U` and masses `d ≥ 0`. This is of interest for an invertible `M`; for others `M⁻¹` is `0`
by convention. -/
theorem exists_lightMasses (m : Matrix κ l ℂ) {M : Matrix l l ℂ} (hM : Mᵀ = M) :
    ∃ (U : Matrix κ κ ℂ) (d : κ → ℝ), U ∈ unitaryGroup κ ℂ ∧ (∀ i, 0 ≤ d i) ∧
      -(m * M⁻¹ * mᵀ) = U * diagonal (fun i => (d i : ℂ)) * Uᵀ := by
  refine exists_unitary_diagonal_transpose ?_
  rw [transpose_neg, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    hM, Matrix.mul_assoc]

end PhysicsMath.ParticlePhysics.FlavourMixing
