module

public import PhysicsMath.Mathematics.LorentzDecomposition
public import PhysicsMath.ParticlePhysics.DiracEquation.Equation
public import PhysicsMath.ParticlePhysics.DiracEquation.Gamma5

/-!
# Lorentz covariance: spinors

For every Lorentz transformation `Λ` there is an invertible matrix `S` with
`S⁻¹ γ^μ S = Λ^μ_ν γ^ν`, and then `ψ'(x) = S ψ(Λ⁻¹ x)` solves the Dirac equation in the
transformed potential if `ψ` solves it. So a field that transforms in this way, a **spinor**, has
the same equation in all inertial frames. A rotation by `2π` turns `S` into `-1`: spin ½.

## Physical assumptions
The Dirac equation `SolvesDirac`, for `SolvesDirac.lorentz`. The rest is algebra.

## Conventions
The transformations are active: `ψ'` is the field moved by `Λ`. `Λ^μ_ν = lorentzMatrix Λ μ ν`, and
the covariant components of the potential transform as `A'_μ(x) = (Λ⁻¹)^ν_μ A_ν(Λ⁻¹ x)`.

## Main definitions
- `IsSpinLift γ Λ S`: `S⁻¹ γ^μ S = Λ^μ_ν γ^ν`
- `spinSubgroup γ`: the Lorentz transformations that have such an `S`
- `rotationSpinor1`, `rotationSpinor2`, `rotationSpinor3`, `boostSpinor`: `S` for the generators

## Main results
- `exists_isSpinLift_rotation1` (and `2`, `3`), `exists_isSpinLift_boost`,
  `exists_isSpinLift_spaceInversion`, `exists_isSpinLift_totalInversion`
- `spinSubgroup_eq_top`: every Lorentz transformation has a lift
- `SolvesDirac.lorentz`: covariance of the equation
- `rotationSpinor3_two_pi`: the rotation by `2π` is `1` on vectors and `-1` on spinors

## What is not covered
Uniqueness of `S` up to a factor (it needs that the representation is irreducible), and the
transformation law of the current. Time reversal appears here as a symmetry of the c-number
equation through the linear matrix `γ⁵`, together with space inversion; the antiunitary time
reversal of quantum mechanics is not treated.

## References
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 2
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-- `S` represents the Lorentz transformation `Λ` on spinors: `S⁻¹ γ^μ S = Λ^μ_ν γ^ν`. -/
def IsSpinLift (γ : Fin 4 → Matrix m m ℂ) (Λ : lorentzGroup) (S : (Matrix m m ℂ)ˣ) : Prop :=
  ∀ μ, (↑S⁻¹ : Matrix m m ℂ) * γ μ * (S : Matrix m m ℂ)
    = ∑ ν, (lorentzMatrix Λ μ ν : ℂ) • γ ν

theorem isSpinLift_one (γ : Fin 4 → Matrix m m ℂ) : IsSpinLift γ 1 1 := by
  intro μ
  simp [Matrix.one_apply]

/-- Lifts of two transformations multiply to a lift of the product. -/
theorem IsSpinLift.mul {Λ Λ' : lorentzGroup} {S S' : (Matrix m m ℂ)ˣ} (h : IsSpinLift γ Λ S)
    (h' : IsSpinLift γ Λ' S') : IsSpinLift γ (Λ * Λ') (S * S') := by
  intro μ
  have h1 : (↑(S * S')⁻¹ : Matrix m m ℂ) * γ μ * ((S * S' : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)
      = (↑S'⁻¹ : Matrix m m ℂ) * ((↑S⁻¹ : Matrix m m ℂ) * γ μ * (S : Matrix m m ℂ))
        * (S' : Matrix m m ℂ) := by
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  rw [h1, h μ, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, h' _, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, lorentzMatrix_mul]
  simp only [Matrix.mul_apply, ofReal_sum, ofReal_mul, Finset.sum_smul]

/-- A lift of `Λ` inverts to a lift of `Λ⁻¹`. -/
theorem IsSpinLift.inv {Λ : lorentzGroup} {S : (Matrix m m ℂ)ˣ} (h : IsSpinLift γ Λ S) :
    IsSpinLift γ Λ⁻¹ S⁻¹ := by
  intro κ
  have h1 : ∀ μ, γ μ = ∑ ν, (lorentzMatrix Λ μ ν : ℂ)
      • ((S : Matrix m m ℂ) * γ ν * (↑S⁻¹ : Matrix m m ℂ)) := by
    intro μ
    have h2 := congrArg (fun X => (S : Matrix m m ℂ) * X * (↑S⁻¹ : Matrix m m ℂ)) (h μ)
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h2
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at h2
    rw [h2, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hinv : lorentzMatrix Λ⁻¹ * lorentzMatrix Λ = 1 := by
    rw [← lorentzMatrix_mul, inv_mul_cancel, lorentzMatrix_one]
  have h3 : ∑ μ, (lorentzMatrix Λ⁻¹ κ μ : ℂ) • γ μ
      = (S : Matrix m m ℂ) * γ κ * (↑S⁻¹ : Matrix m m ℂ) := by
    rw [Finset.sum_congr rfl fun μ _ => by rw [h1 μ, Finset.smul_sum]]
    simp only [smul_smul, ← ofReal_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← ofReal_sum, ← Matrix.mul_apply, hinv]
    simp [Matrix.one_apply]
  rw [inv_inv, h3]

/-- The Lorentz transformations that can be represented on spinors. -/
def spinSubgroup (γ : Fin 4 → Matrix m m ℂ) : Subgroup lorentzGroup where
  carrier := {Λ | ∃ S, IsSpinLift γ Λ S}
  one_mem' := ⟨1, isSpinLift_one γ⟩
  mul_mem' := fun ⟨S, h⟩ ⟨S', h'⟩ => ⟨S * S', h.mul h'⟩
  inv_mem' := fun ⟨S, h⟩ => ⟨S⁻¹, h.inv⟩

/-! ### The generators -/

/-- The criterion for a matrix `c + s γ^a γ^b`, the exponential of a multiple of `γ^a γ^b`. -/
private theorem exists_isSpinLift_plane (h : IsClifford γ) {a b : Fin 4} (hab : a ≠ b)
    {c s C D : ℂ} (hinv : c * c + s * s * (metricSign a * metricSign b) = 1)
    (hC : c * c - s * s * (metricSign a * metricSign b) = C) (hD : 2 * (c * s) = D)
    (Λ : lorentzGroup)
    (ha : ∑ ν, (lorentzMatrix Λ a ν : ℂ) • γ ν = C • γ a + (D * metricSign a) • γ b)
    (hb : ∑ ν, (lorentzMatrix Λ b ν : ℂ) • γ ν = C • γ b - (D * metricSign b) • γ a)
    (ho : ∀ μ, μ ≠ a → μ ≠ b → ∑ ν, (lorentzMatrix Λ μ ν : ℂ) • γ ν = γ μ) :
    ∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ) = c • 1 + s • (γ a * γ b) ∧ IsSpinLift γ Λ S := by
  set B := γ a * γ b with hB
  set κ : ℂ := -(metricSign a * metricSign b) with hκ
  have hBB : B * B = κ • 1 := by
    rw [hB, Matrix.mul_assoc, ← Matrix.mul_assoc (γ b), h.mul_eq_neg hab.symm, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc (γ a), h.mul_self, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, h.mul_self, smul_smul, hκ, neg_smul, mul_comm]
  have hprod : ∀ x y z w : ℂ, (x • (1 : Matrix m m ℂ) + y • B) * (z • 1 + w • B)
      = (x * z + y * w * κ) • 1 + (x * w + y * z) • B := by
    intro x y z w
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hBB, smul_smul]
    module
  have h1 : (c • (1 : Matrix m m ℂ) + s • B) * (c • 1 + (-s) • B) = 1 := by
    rw [hprod, show c * c + s * -s * κ = 1 by rw [hκ]; linear_combination hinv,
      show c * -s + s * c = 0 by ring, one_smul, zero_smul, add_zero]
  have h2 : (c • (1 : Matrix m m ℂ) + (-s) • B) * (c • 1 + s • B) = 1 := by
    rw [hprod, show c * c + -s * s * κ = 1 by rw [hκ]; linear_combination hinv,
      show c * s + -s * c = 0 by ring, one_smul, zero_smul, add_zero]
  refine ⟨⟨_, _, h1, h2⟩, rfl, fun μ => ?_⟩
  rw [Units.inv_mk, Units.val_mk]
  -- on the plane `γ^μ` anticommutes with `B`, elsewhere it commutes
  have hflip : γ μ * B = -(B * γ μ) →
      (c • 1 + (-s) • B) * γ μ * (c • 1 + s • B) = C • γ μ + D • (γ μ * B) := by
    intro hm
    have h3 : (c • 1 + (-s) • B) * γ μ = γ μ * (c • 1 + s • B) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hm]
      module
    rw [h3, Matrix.mul_assoc, hprod,
      show c * c + s * s * κ = C by rw [hκ, ← hC]; ring,
      show c * s + s * c = D by rw [← hD]; ring, mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one]
  by_cases hμa : μ = a
  · subst hμa
    have hm : γ μ * B = (metricSign μ : ℂ) • γ b := by
      rw [hB, ← Matrix.mul_assoc, h.mul_self, Matrix.smul_mul, Matrix.one_mul]
    have hm' : B * γ μ = -((metricSign μ : ℂ) • γ b) := by
      rw [hB, Matrix.mul_assoc, h.mul_eq_neg hab.symm, Matrix.mul_neg,
    ← Matrix.mul_assoc,
        h.mul_self, Matrix.smul_mul, Matrix.one_mul]
    rw [hflip (by rw [hm, hm', neg_neg]), hm, smul_smul, ha]
  by_cases hμb : μ = b
  · subst hμb
    have hm : γ μ * B = -((metricSign μ : ℂ) • γ a) := by
      rw [hB, ← Matrix.mul_assoc, h.mul_eq_neg hab.symm, Matrix.neg_mul, Matrix.mul_assoc,
        h.mul_self, Matrix.mul_smul, Matrix.mul_one]
    have hm' : B * γ μ = (metricSign μ : ℂ) • γ a := by
      rw [hB, Matrix.mul_assoc, h.mul_self, Matrix.mul_smul, Matrix.mul_one]
    rw [hflip (by rw [hm, hm']), hm, smul_neg, smul_smul, ← sub_eq_add_neg, hb]
  · have hm : γ μ * B = B * γ μ := by
      rw [hB, ← Matrix.mul_assoc, h.mul_eq_neg hμa, Matrix.neg_mul, Matrix.mul_assoc,
        h.mul_eq_neg hμb, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have h3 : (c • 1 + (-s) • B) * γ μ = γ μ * (c • 1 + (-s) • B) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hm]
    rw [h3, Matrix.mul_assoc, h2, Matrix.mul_one, ho μ hμa hμb]

/-- `S = cos (θ/2) + sin (θ/2) γ² γ³`, the rotation about the first axis. -/
noncomputable def rotationSpinor1 (γ : Fin 4 → Matrix m m ℂ) (θ : ℝ) : Matrix m m ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 + (Real.sin (θ / 2) : ℂ) • (γ 2 * γ 3)

/-- `S = cos (θ/2) + sin (θ/2) γ³ γ¹`, the rotation about the second axis. -/
noncomputable def rotationSpinor2 (γ : Fin 4 → Matrix m m ℂ) (θ : ℝ) : Matrix m m ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 + (Real.sin (θ / 2) : ℂ) • (γ 3 * γ 1)

/-- `S = cos (θ/2) + sin (θ/2) γ¹ γ²`, the rotation about the third axis. -/
noncomputable def rotationSpinor3 (γ : Fin 4 → Matrix m m ℂ) (θ : ℝ) : Matrix m m ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 + (Real.sin (θ / 2) : ℂ) • (γ 1 * γ 2)

/-- `S = cosh (φ/2) - sinh (φ/2) γ⁰ γ¹`, the boost along the first axis with rapidity `φ`. -/
noncomputable def boostSpinor (γ : Fin 4 → Matrix m m ℂ) (φ : ℝ) : Matrix m m ℂ :=
  (Real.cosh (φ / 2) : ℂ) • 1 + (-(Real.sinh (φ / 2) : ℂ)) • (γ 0 * γ 1)

private theorem half_angle (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1
      ∧ (Real.cos (θ / 2) : ℂ) * Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin (θ / 2)
        = Real.cos θ
      ∧ 2 * ((Real.cos (θ / 2) : ℂ) * Real.sin (θ / 2)) = Real.sin θ := by
  have h : θ = 2 * (θ / 2) := by ring
  have h1 : Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
    rw [← pow_two, ← pow_two, Real.cos_sq_add_sin_sq]
  have h2 : Real.cos (θ / 2) * Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin (θ / 2)
      = Real.cos θ := by
    conv_rhs => rw [h, Real.cos_two_mul']
    ring
  have h3 : 2 * (Real.cos (θ / 2) * Real.sin (θ / 2)) = Real.sin θ := by
    conv_rhs => rw [h, Real.sin_two_mul]
    ring
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

private theorem metricSign_spatial {a : Fin 4} (ha : a ≠ 0) : (metricSign a : ℂ) = -1 := by
  fin_cases a <;> simp [metricSign] at ha ⊢

/-- The criterion for a rotation in the plane of two spatial axes. -/
private theorem exists_isSpinLift_rotation (h : IsClifford γ) {a b : Fin 4} (hab : a ≠ b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (θ : ℝ) (Λ : lorentzGroup)
    (ha : ∑ ν, (lorentzMatrix Λ a ν : ℂ) • γ ν
      = (Real.cos θ : ℂ) • γ a + (-(Real.sin θ : ℂ)) • γ b)
    (hb : ∑ ν, (lorentzMatrix Λ b ν : ℂ) • γ ν
      = (Real.cos θ : ℂ) • γ b + (Real.sin θ : ℂ) • γ a)
    (ho : ∀ μ, μ ≠ a → μ ≠ b → ∑ ν, (lorentzMatrix Λ μ ν : ℂ) • γ ν = γ μ) :
    ∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ)
        = (Real.cos (θ / 2) : ℂ) • 1 + (Real.sin (θ / 2) : ℂ) • (γ a * γ b)
      ∧ IsSpinLift γ Λ S := by
  have hsign : (metricSign a : ℂ) * metricSign b = 1 := by
    rw [metricSign_spatial ha0, metricSign_spatial hb0, neg_mul_neg, one_mul]
  obtain ⟨h1, h2, h3⟩ := half_angle θ
  refine exists_isSpinLift_plane h hab (C := Real.cos θ) (D := Real.sin θ) ?_ ?_ h3 Λ ?_ ?_ ho
  · rw [hsign, mul_one, h1]
  · rw [hsign, mul_one, h2]
  · rw [ha, metricSign_spatial ha0, mul_neg_one]
  · rw [hb, metricSign_spatial hb0, mul_neg_one, neg_smul, sub_neg_eq_add]

theorem exists_isSpinLift_rotation1 (h : IsClifford γ) (θ : ℝ) :
    ∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ) = rotationSpinor1 γ θ
      ∧ IsSpinLift γ (rotation1 θ) S := by
  refine exists_isSpinLift_rotation h (by decide) (by decide) (by decide) θ _ ?_ ?_ ?_
  · simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation1, rotationMap1]
  · simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation1, rotationMap1, add_comm]
  · intro μ h2 h3
    fin_cases μ <;> simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation1, rotationMap1]
      at h2 h3 ⊢

theorem exists_isSpinLift_rotation2 (h : IsClifford γ) (θ : ℝ) :
    ∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ) = rotationSpinor2 γ θ
      ∧ IsSpinLift γ (rotation2 θ) S := by
  refine exists_isSpinLift_rotation h (by decide) (by decide) (by decide) θ _ ?_ ?_ ?_
  · simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation2, rotationMap2, add_comm]
  · simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation2, rotationMap2]
  · intro μ h2 h3
    fin_cases μ <;> simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation2, rotationMap2]
      at h2 h3 ⊢

theorem exists_isSpinLift_rotation3 (h : IsClifford γ) (θ : ℝ) :
    ∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ) = rotationSpinor3 γ θ
      ∧ IsSpinLift γ (rotation3 θ) S := by
  refine exists_isSpinLift_rotation h (by decide) (by decide) (by decide) θ _ ?_ ?_ ?_
  · simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation3, rotationMap3]
  · simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation3, rotationMap3, add_comm]
  · intro μ h2 h3
    fin_cases μ <;> simp [Fin.sum_univ_four, lorentzMatrix_apply, rotation3, rotationMap3]
      at h2 h3 ⊢

theorem exists_isSpinLift_boost (h : IsClifford γ) (φ : ℝ) :
    ∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ) = boostSpinor γ φ
      ∧ IsSpinLift γ (boost φ) S := by
  have hφ : φ = 2 * (φ / 2) := by ring
  have h1 : Real.cosh (φ / 2) * Real.cosh (φ / 2) - Real.sinh (φ / 2) * Real.sinh (φ / 2) = 1 := by
    rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq]
  have h2 : Real.cosh (φ / 2) * Real.cosh (φ / 2) + Real.sinh (φ / 2) * Real.sinh (φ / 2)
      = Real.cosh φ := by
    conv_rhs => rw [hφ, Real.cosh_two_mul]
    ring
  have h3 : 2 * (Real.cosh (φ / 2) * Real.sinh (φ / 2)) = Real.sinh φ := by
    conv_rhs => rw [hφ, Real.sinh_two_mul]
    ring
  have h1' := congrArg (fun r : ℝ => (r : ℂ)) h1
  have h2' := congrArg (fun r : ℝ => (r : ℂ)) h2
  have h3' := congrArg (fun r : ℝ => (r : ℂ)) h3
  push_cast only [ofReal_sub, ofReal_add, ofReal_mul, ofReal_one, ofReal_ofNat] at h1' h2' h3'
  have m0 : (metricSign 0 : ℂ) = 1 := by simp [metricSign]
  have m1 : (metricSign 1 : ℂ) = -1 := metricSign_spatial (by decide)
  refine exists_isSpinLift_plane h (a := 0) (b := 1) (by decide) (C := (Real.cosh φ : ℂ))
    (D := -(Real.sinh φ : ℂ)) ?_ ?_ ?_ _ ?_ ?_ ?_
  · rw [m0, m1]
    linear_combination h1'
  · rw [m0, m1]
    linear_combination h2'
  · linear_combination -h3'
  · rw [m0, mul_one]
    simp [Fin.sum_univ_four, lorentzMatrix_apply, boost_apply]
  · rw [m1]
    simp [Fin.sum_univ_four, lorentzMatrix_apply, boost_apply]
    module
  · intro μ h2 h3
    fin_cases μ <;> simp [Fin.sum_univ_four, lorentzMatrix_apply, boost_apply] at h2 h3 ⊢

/-- Space inversion is represented by `γ⁰`. -/
theorem exists_isSpinLift_spaceInversion (h : IsClifford γ) :
    ∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ) = γ 0 ∧ IsSpinLift γ spaceInversion S := by
  refine ⟨⟨γ 0, γ 0, h.gamma_zero_mul_self, h.gamma_zero_mul_self⟩, rfl, fun μ => ?_⟩
  rw [Units.inv_mk, Units.val_mk]
  have hflip : ∀ ν : Fin 4, ν ≠ 0 → γ 0 * γ ν * γ 0 = -γ ν := fun ν hν => by
    rw [h.mul_eq_neg hν.symm, Matrix.neg_mul, Matrix.mul_assoc, h.gamma_zero_mul_self,
      Matrix.mul_one]
  fin_cases μ <;>
    simp [Fin.sum_univ_four, lorentzMatrix_apply, spaceInversion, hflip, h.gamma_zero_mul_self]

/-- The inversion of space and time is represented by `γ⁵`. -/
theorem exists_isSpinLift_totalInversion (h : IsClifford γ) :
    ∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ) = gamma5 γ
      ∧ IsSpinLift γ totalInversion S := by
  refine ⟨⟨gamma5 γ, gamma5 γ, h.gamma5_mul_self, h.gamma5_mul_self⟩, rfl, fun μ => ?_⟩
  rw [Units.inv_mk, Units.val_mk, Matrix.mul_assoc, h.gamma_mul_gamma5, Matrix.mul_neg,
    ← Matrix.mul_assoc, h.gamma5_mul_self, Matrix.one_mul, lorentzMatrix_totalInversion]
  simp [Matrix.one_apply, ite_smul]

/-- **Every Lorentz transformation is represented on spinors.** -/
theorem spinSubgroup_eq_top (h : IsClifford γ) : spinSubgroup γ = ⊤ := by
  have mem : ∀ {Λ : lorentzGroup} {T : Matrix m m ℂ},
      (∃ S : (Matrix m m ℂ)ˣ, (S : Matrix m m ℂ) = T ∧ IsSpinLift γ Λ S) → Λ ∈ spinSubgroup γ :=
    fun ⟨S, _, hS⟩ => ⟨S, hS⟩
  have hrestricted : ∀ Λ : lorentzGroup, (lorentzMatrix Λ).det = 1 → 0 < lorentzMatrix Λ 0 0 →
      Λ ∈ spinSubgroup γ := by
    intro Λ hd ht
    obtain ⟨a, b, φ, c, d, e, rfl⟩ := exists_rotation_boost_rotation Λ hd ht
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mem (exists_isSpinLift_rotation3 h a))
      (mem (exists_isSpinLift_rotation2 h b))) (mem (exists_isSpinLift_boost h φ)))
      (mem (exists_isSpinLift_rotation3 h c))) (mem (exists_isSpinLift_rotation2 h d)))
      (mem (exists_isSpinLift_rotation1 h e))
  have hortho : ∀ Λ : lorentzGroup, 0 < lorentzMatrix Λ 0 0 → Λ ∈ spinSubgroup γ := by
    intro Λ ht
    rcases sq_eq_one_iff.1 (det_lorentzMatrix_sq Λ) with hd | hd
    · exact hrestricted Λ hd ht
    have hP := mem (exists_isSpinLift_spaceInversion h)
    have h00 : lorentzMatrix (Λ * spaceInversion) 0 0 = lorentzMatrix Λ 0 0 := by
      have hP0 : ∀ κ, lorentzMatrix spaceInversion κ 0 = if κ = 0 then 1 else 0 := by
        intro κ
        rw [lorentzMatrix_apply]
        fin_cases κ <;> simp [spaceInversion]
      rw [lorentzMatrix_mul, Matrix.mul_apply]
      simp [hP0]
    have h1 := hrestricted (Λ * spaceInversion)
      (by rw [lorentzMatrix_mul, det_mul, hd, det_spaceInversion, neg_mul_neg, one_mul])
      (by rwa [h00])
    exact (Subgroup.mul_mem_cancel_right _ hP).1 h1
  refine eq_top_iff.2 fun Λ _ => ?_
  rcases lt_or_gt_of_ne (lorentzMatrix_zero_zero_ne_zero Λ) with ht | ht
  · have hT := mem (exists_isSpinLift_totalInversion h)
    have h1 := hortho (Λ * totalInversion) (by
      rw [lorentzMatrix_mul, lorentzMatrix_totalInversion, Matrix.mul_neg, Matrix.mul_one,
        Matrix.neg_apply, neg_pos]
      exact ht)
    exact (Subgroup.mul_mem_cancel_right _ hT).1 h1
  · exact hortho Λ ht

/-- For every Lorentz transformation `Λ` there is `S` with `S⁻¹ γ^μ S = Λ^μ_ν γ^ν`. -/
theorem exists_isSpinLift (h : IsClifford γ) (Λ : lorentzGroup) :
    ∃ S : (Matrix m m ℂ)ˣ, IsSpinLift γ Λ S :=
  show Λ ∈ spinSubgroup γ by
    rw [spinSubgroup_eq_top h]
    exact Subgroup.mem_top Λ

/-- **Spin ½**: the rotation by `2π` is the identity on four-vectors and `-1` on spinors. -/
theorem rotationSpinor3_two_pi (γ : Fin 4 → Matrix m m ℂ) :
    rotation3 (2 * Real.pi) = 1 ∧ rotationSpinor3 γ (2 * Real.pi) = -1
      ∧ rotation3 0 = 1 ∧ rotationSpinor3 γ 0 = 1 := by
  have h : ∀ θ, Real.cos θ = 1 → Real.sin θ = 0 → rotation3 θ = 1 := by
    intro θ hc hs
    refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    rw [rotation3_apply, Subgroup.coe_one, FunLike.coe_one_eq_id, id_eq]
    funext μ
    fin_cases μ <;> simp [rotationMap3, hc, hs]
  refine ⟨h _ Real.cos_two_pi Real.sin_two_pi, ?_, h _ Real.cos_zero Real.sin_zero, ?_⟩
  · rw [rotationSpinor3, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_pi, Real.sin_pi]
    simp
  · simp [rotationSpinor3]

/-! ### Covariance of the equation -/

/-- The potential moved by `Λ`: `A'_μ(x) = (Λ⁻¹)^ν_μ A_ν(Λ⁻¹ x)`. -/
noncomputable def lorentzPotential (Λ : lorentzGroup) (A : Potential) : Potential :=
  fun x μ => ∑ ν, lorentzMatrix Λ⁻¹ ν μ * A (Λ⁻¹.1 x) ν

/-- The spinor field moved by `Λ`: `ψ'(x) = S ψ(Λ⁻¹ x)`. -/
noncomputable def lorentzSpinor (Λ : lorentzGroup) (S : (Matrix m m ℂ)ˣ) (ψ : SpinorField m) :
    SpinorField m :=
  fun x => (S : Matrix m m ℂ) *ᵥ ψ (Λ⁻¹.1 x)

/-- **Lorentz covariance of the Dirac equation.** -/
theorem SolvesDirac.lorentz {M q : ℝ} {A : Potential} {ψ : SpinorField m} {Λ : lorentzGroup}
    {S : (Matrix m m ℂ)ˣ} (h : SolvesDirac γ M q A ψ) (hS : IsSpinLift γ Λ S) :
    SolvesDirac γ M q (lorentzPotential Λ A) (lorentzSpinor Λ S ψ) := by
  set L : FourVector →L[ℝ] FourVector := Λ⁻¹.1.toLinearMap.toContinuousLinearMap with hL
  have hLx : ∀ x, Λ⁻¹.1 x = L x := fun x => by
    rw [hL, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap]
  have hcomp : ∀ x, HasFDerivAt (fun y => ψ (Λ⁻¹.1 y)) ((fderiv ℝ ψ (L x)).comp L) x := by
    intro x
    have he : (fun y => ψ (Λ⁻¹.1 y)) = ψ ∘ L := by
      funext y
      rw [Function.comp_apply, hLx]
    rw [he]
    exact (h.differentiable (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have hbasis : ∀ μ, L (Pi.single μ 1) = ∑ ν, lorentzMatrix Λ⁻¹ ν μ • Pi.single ν (1 : ℝ) := by
    intro μ
    funext κ
    simp [← hLx, lorentzMatrix_apply, Finset.sum_apply, Pi.single_apply]
  have hD : ∀ x μ, covD q (lorentzPotential Λ A) (lorentzSpinor Λ S ψ) x μ
      = (S : Matrix m m ℂ) *ᵥ ∑ ν, (lorentzMatrix Λ⁻¹ ν μ : ℂ) • covD q A ψ (L x) ν := by
    intro x μ
    have hd : partialDeriv μ (lorentzSpinor Λ S ψ) x
        = (S : Matrix m m ℂ) *ᵥ ∑ ν, (lorentzMatrix Λ⁻¹ ν μ : ℂ) • partialDeriv ν ψ (L x) := by
      have h1 := partialDeriv_mulVec_const (i := μ) (S : Matrix m m ℂ)
        (hcomp x).differentiableAt
      unfold lorentzSpinor
      rw [h1, partialDeriv, (hcomp x).fderiv, ContinuousLinearMap.comp_apply, hbasis, map_sum]
      simp only [map_smul, partialDeriv, Complex.coe_smul]
    have hsum : ∑ ν, (lorentzMatrix Λ⁻¹ ν μ : ℂ) • covD q A ψ (L x) ν
        = (∑ ν, (lorentzMatrix Λ⁻¹ ν μ : ℂ) • partialDeriv ν ψ (L x))
          + (I * (q * lorentzPotential Λ A x μ : ℝ)) • ψ (L x) := by
      simp only [covD, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
      congr 2
      rw [lorentzPotential, hLx]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [covD, hd, hsum, mulVec_add, mulVec_smul, lorentzSpinor, hLx]
  have hγS : ∀ ν, ∑ μ, (lorentzMatrix Λ⁻¹ ν μ : ℂ) • (γ μ * (S : Matrix m m ℂ))
      = (S : Matrix m m ℂ) * γ ν := by
    intro ν
    have h1 : ∀ μ, γ μ * (S : Matrix m m ℂ)
        = (S : Matrix m m ℂ) * ∑ κ, (lorentzMatrix Λ μ κ : ℂ) • γ κ := by
      intro μ
      rw [← hS μ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    have hinv : lorentzMatrix Λ⁻¹ * lorentzMatrix Λ = 1 := by
      rw [← lorentzMatrix_mul, inv_mul_cancel, lorentzMatrix_one]
    have h2 : ∑ μ, (lorentzMatrix Λ⁻¹ ν μ : ℂ) • ∑ κ, (lorentzMatrix Λ μ κ : ℂ) • γ κ
        = γ ν := by
      simp only [Finset.smul_sum, smul_smul, ← ofReal_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← ofReal_sum, ← Matrix.mul_apply, hinv]
      simp [Matrix.one_apply]
    conv_rhs => rw [← h2, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [h1, Matrix.mul_smul]
  refine ⟨fun x => differentiableAt_mulVec_const _ (hcomp x).differentiableAt, fun x => ?_⟩
  have hsum : ∑ μ, γ μ *ᵥ covD q (lorentzPotential Λ A) (lorentzSpinor Λ S ψ) x μ
      = (S : Matrix m m ℂ) *ᵥ ∑ ν, γ ν *ᵥ covD q A ψ (L x) ν := by
    simp only [hD, mulVec_mulVec, mulVec_sum, mulVec_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← hγS ν, sum_mulVec]
    simp only [smul_mulVec]
  have he : diracResidual γ M q (lorentzPotential Λ A) (lorentzSpinor Λ S ψ) x
      = (S : Matrix m m ℂ) *ᵥ diracResidual γ M q A ψ (L x) := by
    rw [diracResidual, diracResidual, hsum, lorentzSpinor, hLx, mulVec_sub, mulVec_smul,
      mulVec_smul]
  rw [he, h.equation, mulVec_zero]

end PhysicsMath.ParticlePhysics.DiracEquation
