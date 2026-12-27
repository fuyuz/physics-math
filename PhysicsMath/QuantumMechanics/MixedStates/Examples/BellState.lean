module

public import PhysicsMath.QuantumMechanics.Composite.Examples.BellState
public import PhysicsMath.QuantumMechanics.MixedStates.PartialTrace
public import PhysicsMath.QuantumMechanics.MixedStates.Purity

/-!
# The reduced state of a Bell state

The Bell state of two spins is a pure state of the whole, but each spin alone is in the maximally
mixed state `1/2`.

## Main results
- `reducedFst_bell`: the reduced density operator is `(1/2) • 1`
- `purity_reducedFst_bell`: its purity is `1/2`
- `not_isPure_reducedFst_bell`: a pure state of the whole can have a mixed part

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.4.3
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.MixedStates

open Foundations Foundations.SpinHalf Composite DensityOperator

/-- Spin up is a unit vector. -/
theorem norm_up : ‖(!₂[1, 0] : Spinor)‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Spin down is a unit vector. -/
theorem norm_down : ‖(!₂[0, 1] : Spinor)‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The trace on `ℂ²` in the basis spin up, spin down. -/
theorem tr_spinor (T : Spinor →L[ℂ] Spinor) :
    tr T = ⟪(!₂[1, 0] : Spinor), T !₂[1, 0]⟫_ℂ + ⟪(!₂[0, 1] : Spinor), T !₂[0, 1]⟫_ℂ := by
  have h0 : EuclideanSpace.basisFun (Fin 2) ℂ 0 = !₂[1, 0] := by
    ext i
    fin_cases i <;> simp
  have h1 : EuclideanSpace.basisFun (Fin 2) ℂ 1 = !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [tr, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℂ), Fin.sum_univ_two,
    h0, h1]
  rfl

/-- **The reduced state of a Bell state is `1/2` times the identity.** -/
theorem reducedFst_bell :
    (ofState bell).reducedFst.op = (2⁻¹ : ℂ) • (1 : Spinor →L[ℂ] Spinor) := by
  refine eq_of_tr_mul_eq fun A => ?_
  have hsmul : ∀ x y : Spinor ⊗[ℂ] Spinor,
      ⟪(√2 : ℂ)⁻¹ • x, (√2 : ℂ)⁻¹ • y⟫_ℂ = 2⁻¹ * ⟪x, y⟫_ℂ := fun x y => by
    refine (inner_smul_left x _ (√2 : ℂ)⁻¹).trans ?_
    refine (congrArg _ (inner_smul_right x y (√2 : ℂ)⁻¹)).trans ?_
    rw [← mul_assoc, map_inv₀, Complex.conj_ofReal, inv_sqrt_two_mul_self]
  rw [tr_reducedFst_mul, tr_ofState_mul, smul_mul_assoc, one_mul, tr_smul, tr_spinor]
  change ⟪bellVec, A.rTensor Spinor bellVec⟫_ℂ = _
  rw [bellVec, map_smul, hsmul, map_add, ContinuousLinearMap.rTensor_tmul,
    ContinuousLinearMap.rTensor_tmul]
  congr 1
  simp only [inner_add_left, inner_add_right, TensorProduct.inner_tmul]
  simp [inner_spinor, norm_up, norm_down]

/-- The purity of each part of a Bell state is `1/2`. -/
theorem purity_reducedFst_bell : (ofState bell).reducedFst.purity = 1 / 2 := by
  rw [purity, reducedFst_bell, smul_mul_smul_comm, one_mul, tr_smul, tr_spinor]
  simp [norm_up, norm_down]
  norm_num

/-- **A pure state of the whole can have a mixed part.** -/
theorem not_isPure_reducedFst_bell : ¬ (ofState bell).reducedFst.IsPure := by
  rw [← purity_eq_one_iff, purity_reducedFst_bell]
  norm_num

end PhysicsMath.QuantumMechanics.MixedStates
