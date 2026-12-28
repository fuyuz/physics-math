module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum.Basic
public import PhysicsMath.Electromagnetism.GaugeSymmetry.Invariants

/-!
# The free Lagrangian density is determined by its symmetries

## Physical assumptions
As in `Postulates.lean`: locality and homogeneity (built into `LagrangianDensity`), gauge
symmetry, restricted Lorentz symmetry, the superposition principle and, for the last results,
parity symmetry.

## Main results
- `classification`: gauge symmetry, restricted Lorentz symmetry and superposition hold if and only
  if `ℒ = α F_μν F^μν + β ε^μνρσ F_μν F_ρσ` for some constants `α`, `β`
- `classification_parity`: with parity symmetry as well, if and only if `ℒ = α F_μν F^μν`
- `classification_lorentz`: the same for the full Lorentz symmetry

## What is not determined
The usual density is `-¼ F_μν F^μν`. The size `¼` of the coefficient is a choice of units for the
potential. The symmetries assumed here do not fix its sign, which follows from requiring the energy
to be bounded below (not formalized here), and they allow the coefficient to be zero.

The term `β ε^μνρσ F_μν F_ρσ` is a total derivative `∂_μ (4 β ε^μνρσ A_ν ∂_ρ A_σ)` and so does not
contribute to the field equations. This is proved in `TotalDerivative.lean`, and
`StationaryAction.lean` derives Maxwell's equations from the classification.

## Method
By gauge symmetry, `ℒ` is a function `q` of the six components `(E, B)` of `F`, and by
superposition `q` is a quadratic form with 21 coefficients. Rotations by `π` and `π / 2` reduce it
to `α₁ |E|² + α₂ |B|² + γ E · B`, and one boost (with `v = 3/5`, `γ = 5/4`) gives `α₂ = -α₁`.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §25, §27
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open PhysicsMath.SpaceTime.Minkowski (metricSign minkowskiMatrix)

/-- The field strength with components `v = (E_x, E_y, E_z, B_x, B_y, B_z)`. -/
def fieldMatrix (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, v 0, v 1, v 2;
     -v 0, 0, -v 5, v 4;
     -v 1, v 5, 0, -v 3;
     -v 2, -v 4, v 3, 0]

/-- The components `(E_x, E_y, E_z, B_x, B_y, B_z)` of a field strength. -/
def fieldComponents (F : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![F 0 1, F 0 2, F 0 3, F 3 2, F 1 3, F 2 1]

/-- `F` built from components is antisymmetric. -/
theorem fieldMatrix_transpose (v : Fin 6 → ℝ) : (fieldMatrix v)ᵀ = -fieldMatrix v := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [fieldMatrix]

/-- An antisymmetric matrix is determined by its six components. -/
theorem fieldMatrix_fieldComponents {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : Fᵀ = -F) :
    fieldMatrix (fieldComponents F) = F := by
  have h : ∀ μ ν, F ν μ = -F μ ν := fun μ ν => by
    have := congr_fun (congr_fun hF μ) ν
    simpa using this
  have hd : ∀ μ, F μ μ = 0 := fun μ => by linarith [h μ μ]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [fieldMatrix, fieldComponents, hd, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

/-- The derivatives `F / 2` have the field strength `F`. -/
theorem fieldStrength_half (v : Fin 6 → ℝ) :
    fieldStrength ((1 / 2 : ℝ) • fieldMatrix v) = fieldMatrix v := by
  rw [fieldStrength, Matrix.transpose_smul, fieldMatrix_transpose]
  module

/-- `F_μν F^μν = 2 (|B|² - |E|²)`. -/
theorem scalarInvariant_fieldMatrix (v : Fin 6 → ℝ) :
    scalarInvariant (fieldMatrix v)
      = 2 * (v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
  simp [scalarInvariant, fieldMatrix, metricSign, Fin.sum_univ_four]
  ring

/-- `ε^μνρσ F_μν F_ρσ = -8 E · B`. -/
theorem pseudoscalarInvariant_fieldMatrix (v : Fin 6 → ℝ) :
    pseudoscalarInvariant (fieldMatrix v) = -8 * (v 0 * v 3 + v 1 * v 4 + v 2 * v 5) := by
  rw [pseudoscalarInvariant_of_antisymm (fieldMatrix_transpose v)]
  simp [fieldMatrix]
  ring

/-! ### The Lorentz matrices used -/

/-- Rotation by `π` about the x axis. -/
def rotXPi : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- Rotation by `π` about the y axis. -/
def rotYPi : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- Rotation by `π / 2` about the x axis. -/
def rotXHalfPi : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- Rotation by `π / 2` about the z axis. -/
def rotZHalfPi : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- The boost along the x axis with velocity `3/5` (and so `γ = 5/4`). -/
noncomputable def boostX : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5/4, -(3/4), 0, 0; -(3/4), 5/4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- A matrix with `Λᵀ η Λ = η`, `det Λ = 1` and `Λ⁰₀ > 0`, checked entry by entry. -/
local macro "restricted_lorentz" m:ident : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, by norm_num [$m:ident]⟩
    · unfold IsLorentz minkowskiMatrix
      ext μ ν
      fin_cases μ <;> fin_cases ν <;>
        norm_num [$m:ident, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal, metricSign]
    · rw [Matrix.det_succ_row_zero]
      norm_num [$m:ident, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
        Fin.succAbove]))

theorem isRestrictedLorentz_rotXPi : IsRestrictedLorentz rotXPi := by restricted_lorentz rotXPi

theorem isRestrictedLorentz_rotYPi : IsRestrictedLorentz rotYPi := by restricted_lorentz rotYPi

theorem isRestrictedLorentz_rotXHalfPi : IsRestrictedLorentz rotXHalfPi := by
  restricted_lorentz rotXHalfPi

theorem isRestrictedLorentz_rotZHalfPi : IsRestrictedLorentz rotZHalfPi := by
  restricted_lorentz rotZHalfPi

theorem isRestrictedLorentz_boostX : IsRestrictedLorentz boostX := by restricted_lorentz boostX

/-- Space inversion is a Lorentz matrix (but not a restricted one). -/
theorem isLorentz_parityMatrix : IsLorentz parityMatrix := by
  unfold IsLorentz minkowskiMatrix parityMatrix
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext μ
  fin_cases μ <;> simp [metricSign]

/-- Space inversion reverses orientation. -/
theorem det_parityMatrix : parityMatrix.det = -1 := by
  simp [parityMatrix, Matrix.det_diagonal, Fin.prod_univ_four]

/-! ### Reduction of the quadratic form -/

/-- A quadratic form in six variables, written with its symmetric matrix of coefficients. -/
theorem exists_coeff (q : QuadraticForm ℝ (Fin 6 → ℝ)) :
    ∃ M : Fin 6 → Fin 6 → ℝ, (∀ i j, M i j = M j i) ∧ ∀ v, q v = ∑ i, ∑ j, M i j * v i * v j := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let B := QuadraticMap.associated (R := ℝ) q
  refine ⟨fun i j => B (Pi.single i 1) (Pi.single j 1),
    fun i j => QuadraticMap.associated_isSymm ℝ q _ _, fun v => ?_⟩
  have hv : v = ∑ i, v i • (Pi.single i 1 : Fin 6 → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    exact Finset.sum_congr rfl fun i _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  calc q v = B v v := (QuadraticMap.associated_eq_self_apply ℝ q v).symm
    _ = B (∑ i, v i • Pi.single i 1) (∑ j, v j • Pi.single j 1) := by rw [← hv]
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A quadratic form of `(E, B)` which is invariant under the rotations and the boost above is a
combination of `|E|² - |B|²` and `E · B`. -/
theorem exists_eq_of_invariant (q : QuadraticForm ℝ (Fin 6 → ℝ))
    (hq : ∀ Λ, IsRestrictedLorentz Λ → ∀ v,
      q (fieldComponents (Λᵀ * fieldMatrix v * Λ)) = q v) :
    ∃ k l : ℝ, ∀ v, q v = k * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - (v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2))
      + l * (v 0 * v 3 + v 1 * v 4 + v 2 * v 5) := by
  -- the action of each matrix on `(E, B)`
  have rXPi : ∀ v, q ![v 0, -v 1, -v 2, v 3, -v 4, -v 5] = q v := fun v => by
    rw [← hq _ isRestrictedLorentz_rotXPi v]
    congr 1
    ext i
    fin_cases i <;>
      simp [fieldComponents, fieldMatrix, rotXPi, Matrix.mul_apply, Fin.sum_univ_four]
  have rYPi : ∀ v, q ![-v 0, v 1, -v 2, -v 3, v 4, -v 5] = q v := fun v => by
    rw [← hq _ isRestrictedLorentz_rotYPi v]
    congr 1
    ext i
    fin_cases i <;>
      simp [fieldComponents, fieldMatrix, rotYPi, Matrix.mul_apply, Fin.sum_univ_four]
  have rX : ∀ v, q ![v 0, v 2, -v 1, v 3, v 5, -v 4] = q v := fun v => by
    rw [← hq _ isRestrictedLorentz_rotXHalfPi v]
    congr 1
    ext i
    fin_cases i <;>
      simp [fieldComponents, fieldMatrix, rotXHalfPi, Matrix.mul_apply, Fin.sum_univ_four]
  have rZ : ∀ v, q ![v 1, -v 0, v 2, v 4, -v 3, v 5] = q v := fun v => by
    rw [← hq _ isRestrictedLorentz_rotZHalfPi v]
    congr 1
    ext i
    fin_cases i <;>
      simp [fieldComponents, fieldMatrix, rotZHalfPi, Matrix.mul_apply, Fin.sum_univ_four]
  have boost : q ![0, 5/4, 0, 0, 0, 3/4] = q ![0, 1, 0, 0, 0, 0] := by
    rw [← hq _ isRestrictedLorentz_boostX ![0, 1, 0, 0, 0, 0]]
    congr 1
    ext i
    fin_cases i <;>
      simp [fieldComponents, fieldMatrix, boostX, Matrix.mul_apply, Fin.sum_univ_four]
  obtain ⟨M, hM, hqM⟩ := exists_coeff q
  -- components along different axes do not couple
  have z01 : M 0 1 = 0 := by
    have h := rXPi ![1, 1, 0, 0, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 0 1]
  have z02 : M 0 2 = 0 := by
    have h := rXPi ![1, 0, 1, 0, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 0 2]
  have z12 : M 1 2 = 0 := by
    have h := rYPi ![0, 1, 1, 0, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 1 2]
  have z34 : M 3 4 = 0 := by
    have h := rXPi ![0, 0, 0, 1, 1, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 3 4]
  have z35 : M 3 5 = 0 := by
    have h := rXPi ![0, 0, 0, 1, 0, 1]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 3 5]
  have z45 : M 4 5 = 0 := by
    have h := rYPi ![0, 0, 0, 0, 1, 1]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 4 5]
  have z04 : M 0 4 = 0 := by
    have h := rXPi ![1, 0, 0, 0, 1, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 0 4]
  have z05 : M 0 5 = 0 := by
    have h := rXPi ![1, 0, 0, 0, 0, 1]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 0 5]
  have z13 : M 1 3 = 0 := by
    have h := rXPi ![0, 1, 0, 1, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 1 3]
  have z15 : M 1 5 = 0 := by
    have h := rYPi ![0, 1, 0, 0, 0, 1]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 1 5]
  have z23 : M 2 3 = 0 := by
    have h := rXPi ![0, 0, 1, 1, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 2 3]
  have z24 : M 2 4 = 0 := by
    have h := rYPi ![0, 0, 1, 0, 1, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 2 4]
  -- the three axes are equivalent
  have e11 : M 1 1 = M 0 0 := by
    have h := rZ ![1, 0, 0, 0, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith
  have e22 : M 2 2 = M 0 0 := by
    have h := rX ![0, 1, 0, 0, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith
  have e44 : M 4 4 = M 3 3 := by
    have h := rZ ![0, 0, 0, 1, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith
  have e55 : M 5 5 = M 3 3 := by
    have h := rX ![0, 0, 0, 0, 1, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith
  have e14 : M 1 4 = M 0 3 := by
    have h := rZ ![1, 0, 0, 1, 0, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 0 3, hM 1 4]
  have e25 : M 2 5 = M 0 3 := by
    have h := rX ![0, 1, 0, 0, 1, 0]
    simp [hqM, Fin.sum_univ_succ] at h
    linarith [hM 1 4, hM 2 5]
  -- the boost relates the electric and magnetic parts
  have b : M 3 3 = -M 0 0 := by
    have h := boost
    simp [hqM, Fin.sum_univ_succ] at h
    rw [hM 5 1, z15, e11, e55] at h
    linarith
  refine ⟨M 0 0, 2 * M 0 3, fun v => ?_⟩
  simp only [hqM, Fin.sum_univ_six]
  rw [hM 1 0, hM 2 0, hM 3 0, hM 4 0, hM 5 0, hM 2 1, hM 3 1, hM 4 1, hM 5 1, hM 3 2, hM 4 2,
    hM 5 2, hM 4 3, hM 5 3, hM 5 4]
  rw [z01, z02, z04, z05, z12, z13, z15, z23, z24, z34, z35, z45, e11, e22, e14, e25, e44, e55, b]
  ring

/-! ### The classification -/

/-- The density `α F_μν F^μν + β ε^μνρσ F_μν F_ρσ`. -/
def invariantDensity (α β : ℝ) : LagrangianDensity := fun _ d =>
  α * scalarInvariant (fieldStrength d) + β * pseudoscalarInvariant (fieldStrength d)

/-- `invariantDensity` is gauge invariant. -/
theorem gaugeInvariance_invariantDensity (α β : ℝ) : GaugeInvariance (invariantDensity α β) :=
  (gaugeInvariance_iff _).2
    ⟨fun F => α * scalarInvariant F + β * pseudoscalarInvariant F, fun _ _ => rfl⟩

/-- Under a Lorentz matrix, the pseudoscalar term of `invariantDensity` is multiplied by
`det Λ`. -/
theorem invariantDensity_lorentz (α β : ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ)
    (a : Fin 4 → ℝ) (d : Matrix (Fin 4) (Fin 4) ℝ) :
    invariantDensity α β (Λᵀ *ᵥ a) (Λᵀ * d * Λ) = invariantDensity α (β * Λ.det) a d := by
  simp only [invariantDensity, fieldStrength_lorentz, scalarInvariant_lorentz hΛ,
    pseudoscalarInvariant_lorentz Λ (fieldStrength_transpose d)]
  ring

/-- `invariantDensity` has restricted Lorentz symmetry. -/
theorem restrictedLorentzSymmetry_invariantDensity (α β : ℝ) :
    RestrictedLorentzSymmetry (invariantDensity α β) := fun Λ hΛ a d => by
  rw [invariantDensity_lorentz α β hΛ.isLorentz, hΛ.det_eq_one, mul_one]

/-- The component `F_μν` as a linear function of `(a, d)`. -/
def fieldStrengthEntry (μ ν : Fin 4) :
    (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ where
  toFun x := fieldStrength x.2 μ ν
  map_add' x y := by
    simp only [fieldStrength, Prod.snd_add, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.add_apply]
    ring
  map_smul' c x := by
    simp only [fieldStrength, Prod.smul_snd, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `invariantDensity` satisfies the superposition principle. -/
theorem superposition_invariantDensity (α β : ℝ) : Superposition (invariantDensity α β) := by
  refine ⟨α • (∑ μ, ∑ ν, (metricSign μ * metricSign ν) •
      QuadraticMap.linMulLin (fieldStrengthEntry μ ν) (fieldStrengthEntry μ ν))
    + β • ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ) •
      QuadraticMap.linMulLin (fieldStrengthEntry (p 0) (p 1)) (fieldStrengthEntry (p 2) (p 3)),
    fun a d => ?_⟩
  simp only [invariantDensity, scalarInvariant, pseudoscalarInvariant, add_apply,
    smul_apply, sum_apply, QuadraticMap.linMulLin_apply, smul_eq_mul]
  simp only [fieldStrengthEntry, LinearMap.coe_mk, AddHom.coe_mk, sq, mul_assoc]

/-- **Classification of the free Lagrangian density**: gauge symmetry, restricted Lorentz symmetry
and the superposition principle hold if and only if
`ℒ = α F_μν F^μν + β ε^μνρσ F_μν F_ρσ` for some constants `α` and `β`. -/
theorem classification (ℒ : LagrangianDensity) :
    GaugeInvariance ℒ ∧ RestrictedLorentzSymmetry ℒ ∧ Superposition ℒ ↔
      ∃ α β : ℝ, ℒ = invariantDensity α β := by
  constructor
  · rintro ⟨hg, hl, Q, hQ⟩
    -- the density as a quadratic form of the six components of `F`
    let T : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ :=
      { toFun := fun v => (0, (1 / 2 : ℝ) • fieldMatrix v)
        map_add' := fun v w => by
          refine Prod.ext (by simp) ?_
          ext μ ν
          fin_cases μ <;> fin_cases ν <;> simp [fieldMatrix] <;> ring
        map_smul' := fun c v => by
          refine Prod.ext (by simp) ?_
          ext μ ν
          fin_cases μ <;> fin_cases ν <;> simp [fieldMatrix] <;> ring }
    have hq : ∀ v, Q.comp T v = ℒ 0 ((1 / 2 : ℝ) • fieldMatrix v) := fun v => (hQ _ _).symm
    have hℒ : ∀ a d, ℒ a d = Q.comp T (fieldComponents (fieldStrength d)) := fun a d => by
      rw [hq, fieldMatrix_fieldComponents (fieldStrength_transpose d), ← hg.apply_eq a d]
    obtain ⟨k, l, h⟩ := exists_eq_of_invariant (Q.comp T) fun Λ hΛ v => by
      have := hℒ (Λᵀ *ᵥ 0) (Λᵀ * ((1 / 2 : ℝ) • fieldMatrix v) * Λ)
      rw [hl Λ hΛ, fieldStrength_lorentz, fieldStrength_half, ← hq] at this
      exact this.symm
    refine ⟨-k / 2, -l / 8, ?_⟩
    funext a d
    rw [hℒ, h, invariantDensity,
      ← fieldMatrix_fieldComponents (fieldStrength_transpose d), scalarInvariant_fieldMatrix,
      pseudoscalarInvariant_fieldMatrix,
      fieldMatrix_fieldComponents (fieldStrength_transpose d)]
    ring
  · rintro ⟨α, β, rfl⟩
    exact ⟨gaugeInvariance_invariantDensity α β, restrictedLorentzSymmetry_invariantDensity α β,
      superposition_invariantDensity α β⟩

/-- A gauge invariant density with parity symmetry has no `ε^μνρσ F_μν F_ρσ` term. -/
theorem eq_zero_of_paritySymmetry {α β : ℝ} (h : ParitySymmetry (invariantDensity α β)) :
    β = 0 := by
  let d : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • fieldMatrix ![1, 0, 0, 1, 0, 0]
  have key := h 0 d
  rw [invariantDensity_lorentz α β isLorentz_parityMatrix, det_parityMatrix] at key
  simp only [invariantDensity, d, fieldStrength_half, scalarInvariant_fieldMatrix,
    pseudoscalarInvariant_fieldMatrix] at key
  norm_num at key
  linarith

/-- **With parity symmetry**, the free Lagrangian density is `α F_μν F^μν`. -/
theorem classification_parity (ℒ : LagrangianDensity) :
    GaugeInvariance ℒ ∧ RestrictedLorentzSymmetry ℒ ∧ ParitySymmetry ℒ ∧ Superposition ℒ ↔
      ∃ α : ℝ, ℒ = invariantDensity α 0 := by
  constructor
  · rintro ⟨hg, hl, hp, hs⟩
    obtain ⟨α, β, rfl⟩ := (classification ℒ).1 ⟨hg, hl, hs⟩
    obtain rfl := eq_zero_of_paritySymmetry hp
    exact ⟨α, rfl⟩
  · rintro ⟨α, rfl⟩
    refine ⟨gaugeInvariance_invariantDensity α 0, restrictedLorentzSymmetry_invariantDensity α 0,
      fun a d => ?_, superposition_invariantDensity α 0⟩
    rw [invariantDensity_lorentz α 0 isLorentz_parityMatrix, zero_mul]

/-- **With the full Lorentz symmetry**, the free Lagrangian density is `α F_μν F^μν`. -/
theorem classification_lorentz (ℒ : LagrangianDensity) :
    GaugeInvariance ℒ ∧ LorentzSymmetry ℒ ∧ Superposition ℒ ↔
      ∃ α : ℝ, ℒ = invariantDensity α 0 := by
  constructor
  · rintro ⟨hg, hl, hs⟩
    exact (classification_parity ℒ).1
      ⟨hg, fun Λ hΛ => hl Λ hΛ.isLorentz, hl _ isLorentz_parityMatrix, hs⟩
  · rintro ⟨α, rfl⟩
    refine ⟨gaugeInvariance_invariantDensity α 0, fun Λ hΛ a d => ?_,
      superposition_invariantDensity α 0⟩
    rw [invariantDensity_lorentz α 0 hΛ, zero_mul]

end PhysicsMath.Electromagnetism.GaugeSymmetry
