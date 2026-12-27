module

public import PhysicsMath.QuantumMechanics.Composite.NoSignalling
public import PhysicsMath.QuantumMechanics.Foundations.Examples.SpinHalf

/-!
# The Bell state of two spins

The state `(↑↑ + ↓↓)/√2` of two spins 1/2 on `ℂ² ⊗ ℂ²`. It is entangled: its vector is not a
product. When both spins are measured along `z`, the two outcomes are random and always agree.

## Main results
- `not_isProductVector_bell`: the Bell state is entangled
- `isBornDistribution_bell`: the joint probabilities are `1/2` for equal and `0` for different
  outcomes

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §1.3.6, §2.3
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.Composite

open Foundations Foundations.SpinHalf

/-- The vector `(↑↑ + ↓↓)/√2`. -/
noncomputable def bellVec : Spinor ⊗[ℂ] Spinor :=
  (√2 : ℂ)⁻¹ • ((!₂[1, 0] : Spinor) ⊗ₜ[ℂ] (!₂[1, 0] : Spinor)
    + (!₂[0, 1] : Spinor) ⊗ₜ[ℂ] (!₂[0, 1] : Spinor))

/-- `(1/√2)² = 1/2`. -/
theorem inv_sqrt_two_mul_self : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le, Complex.ofReal_ofNat]

/-- The components of the Bell vector: `⟪a ⊗ b, bell⟫ = (ā₀ b̄₀ + ā₁ b̄₁)/√2`. -/
theorem inner_tmul_bellVec (a₀ a₁ b₀ b₁ : ℂ) :
    ⟪(!₂[a₀, a₁] : Spinor) ⊗ₜ[ℂ] (!₂[b₀, b₁] : Spinor), bellVec⟫_ℂ
      = (√2 : ℂ)⁻¹ * (starRingEnd ℂ a₀ * starRingEnd ℂ b₀
          + starRingEnd ℂ a₁ * starRingEnd ℂ b₁) := by
  simp [bellVec, inner_smul_right, inner_add_right, inner_spinor, mul_add]

/-- The Bell state. -/
noncomputable def bell : State (Spinor ⊗[ℂ] Spinor) :=
  ⟨bellVec, by
    have h0 : ‖(!₂[1, 0] : Spinor)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h1 : ‖(!₂[0, 1] : Spinor)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have horth : ⟪(!₂[1, 0] : Spinor) ⊗ₜ[ℂ] (!₂[1, 0] : Spinor),
        (!₂[0, 1] : Spinor) ⊗ₜ[ℂ] (!₂[0, 1] : Spinor)⟫_ℂ = 0 := by
      simp [inner_spinor]
    have hsq : ‖bellVec‖ ^ 2 = 1 := by
      rw [bellVec, norm_smul, mul_pow, @norm_add_sq ℂ]
      erw [horth]
      rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, h0, h1, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt two_pos.le, map_zero]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq⟩

/-- **The Bell state is entangled**: its vector is not a product `a ⊗ b`. -/
theorem not_isProductVector_bell : ¬ IsProductVector bell.vec := by
  rintro ⟨a, b, h⟩
  have hcomp : ∀ x y : Spinor, ⟪x, a⟫_ℂ * ⟪y, b⟫_ℂ = ⟪x ⊗ₜ[ℂ] y, bellVec⟫_ℂ := fun x y => by
    rw [show bellVec = a ⊗ₜ[ℂ] b from h, TensorProduct.inner_tmul]
  have h00 := hcomp !₂[1, 0] !₂[1, 0]
  have h01 := hcomp !₂[1, 0] !₂[0, 1]
  have h10 := hcomp !₂[0, 1] !₂[1, 0]
  have h11 := hcomp !₂[0, 1] !₂[0, 1]
  rw [inner_tmul_bellVec] at h00 h01 h10 h11
  simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at h00 h01 h10 h11
  have hne : (√2 : ℂ)⁻¹ ≠ 0 := by
    simp
  apply mul_ne_zero hne hne
  calc (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹
      = (⟪!₂[1, 0], a⟫_ℂ * ⟪!₂[1, 0], b⟫_ℂ) * (⟪!₂[0, 1], a⟫_ℂ * ⟪!₂[0, 1], b⟫_ℂ) := by
        rw [h00, h11]
    _ = (⟪!₂[1, 0], a⟫_ℂ * ⟪!₂[0, 1], b⟫_ℂ) * (⟪!₂[0, 1], a⟫_ℂ * ⟪!₂[1, 0], b⟫_ℂ) := by
        ring
    _ = 0 := by rw [h01, zero_mul]

/-- Measuring both spins of the Bell state along `z` gives equal outcomes with probability `1/2`
each, and never different outcomes. -/
theorem isBornDistribution_bell :
    IsBornDistribution (jointMeasurement measureZ measureZ) bell
      (fun k => if k.1 = k.2 then 1 / 2 else 0) := by
  refine ⟨fun k => ?_⟩
  have hproj : ∀ i : Fin 2, ∀ a b : ℂ, measureZ.proj i !₂[a, b]
      = if i = 0 then !₂[a, 0] else !₂[0, b] := fun i a b => by
    change op (Matrix.diagonal (Pi.single i 1)) !₂[a, b] = _
    rw [op_apply]
    fin_cases i <;> simp
  have hzero : (!₂[0, 0] : Spinor) = 0 := by
    ext i
    fin_cases i <;> simp
  have hnorm : ∀ x y : Spinor, ‖x‖ = 1 → ‖y‖ = 1 → ‖(√2 : ℂ)⁻¹ • x ⊗ₜ[ℂ] y‖ ^ 2 = 1 / 2 := by
    intro x y hx hy
    rw [norm_smul, TensorProduct.norm_tmul, hx, hy, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, mul_one, mul_one, inv_pow, sq_abs, Real.sq_sqrt two_pos.le, one_div]
  have hunit : ‖(!₂[1, 0] : Spinor)‖ = 1 ∧ ‖(!₂[0, 1] : Spinor)‖ = 1 := by
    constructor <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  obtain ⟨i, j⟩ := k
  change _ = ‖TensorProduct.mapL (measureZ.proj i) (measureZ.proj j) bellVec‖ ^ 2
  rw [bellVec, map_smul, map_add, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul]
  fin_cases i <;> fin_cases j <;>
    simp [hproj, hzero, hnorm _ _ hunit.1 hunit.1, hnorm _ _ hunit.2 hunit.2]

end PhysicsMath.QuantumMechanics.Composite
