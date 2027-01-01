module

public import PhysicsMath.QuantumMechanics.Nonlocality.GHZ

/-!
# The Peres–Mermin square and the Kochen–Specker theorem

Nine observables of two qubits, arranged in a square:

```
σx ⊗ 1     1 ⊗ σx     σx ⊗ σx
1 ⊗ σy     σy ⊗ 1     σy ⊗ σy
σx ⊗ σy    σy ⊗ σx    σz ⊗ σz
```

The observables of each row, and of each column, commute, so they can be measured together. The
product along every row and along the first two columns is `+1`, along the third column it is
`-1`. Hence they cannot all have values, independent of which row or column is measured, that
multiply as the operators do. This holds in every state. A proof with 18 vectors and nine
measurements is in `QuantumMechanics/Contextuality/KochenSpecker.lean`.

## Main results
- `commute_square_row`, `commute_square_col`
- `square_prod_row`, `square_prod_col`
- `no_square_values`: no nine numbers have these products
- `no_noncontextual_valuation`: **Kochen–Specker theorem** in dimension 4: there is no
  noncontextual value assignment

## References
- A. Peres, *Incompatible results of quantum measurements*, Phys. Lett. A 151, 107 (1990)
- N. D. Mermin, *Simple unified form for the major no-hidden-variables theorems*, Phys. Rev. Lett.
  65, 3373 (1990)
- S. Kochen, E. P. Specker, *The Problem of Hidden Variables in Quantum Mechanics*, J. Math. Mech.
  17, 59 (1967)
-/

@[expose] public section

open scoped TensorProduct

namespace PhysicsMath.QuantumMechanics.Nonlocality

open Foundations Foundations.SpinHalf Composite

/-- The operators on the Hilbert space of two qubits. -/
abbrev TwoQubitOp := Spinor ⊗[ℂ] Spinor →L[ℂ] Spinor ⊗[ℂ] Spinor

/-- The Peres–Mermin square: `square i j` is the observable in row `i` and column `j`. -/
noncomputable def square : Fin 3 → Fin 3 → TwoQubitOp :=
  ![![TensorProduct.mapL sX 1, TensorProduct.mapL 1 sX, TensorProduct.mapL sX sX],
    ![TensorProduct.mapL 1 sY, TensorProduct.mapL sY 1, TensorProduct.mapL sY sY],
    ![TensorProduct.mapL sX sY, TensorProduct.mapL sY sX, TensorProduct.mapL sZ sZ]]

/-! ## Products of Pauli matrices -/

/-- `σx σy = i σz`. -/
theorem sX_mul_sY : sX * sY = Complex.I • sZ :=
  spinor_clm_ext fun a b => by
    ext i
    fin_cases i <;> simp [pauliX_apply, pauliY_apply, pauliZ_apply]

/-- `σy σx = -i σz`. -/
theorem sY_mul_sX : sY * sX = (-Complex.I) • sZ :=
  spinor_clm_ext fun a b => by
    ext i
    fin_cases i <;> simp [pauliX_apply, pauliY_apply, pauliZ_apply]

/-- `σy σz = i σx`. -/
theorem sY_mul_sZ : sY * sZ = Complex.I • sX :=
  spinor_clm_ext fun a b => by
    ext i
    fin_cases i <;> simp [pauliX_apply, pauliY_apply, pauliZ_apply]

/-- `σz σy = -i σx`. -/
theorem sZ_mul_sY : sZ * sY = (-Complex.I) • sX :=
  spinor_clm_ext fun a b => by
    ext i
    fin_cases i <;> simp [pauliX_apply, pauliY_apply, pauliZ_apply]

/-- `σz σx = i σy`. -/
theorem sZ_mul_sX : sZ * sX = Complex.I • sY :=
  spinor_clm_ext fun a b => by
    ext i
    fin_cases i <;> simp [pauliX_apply, pauliY_apply, pauliZ_apply, ← mul_assoc]

/-- `σx σz = -i σy`. -/
theorem sX_mul_sZ : sX * sZ = (-Complex.I) • sY :=
  spinor_clm_ext fun a b => by
    ext i
    fin_cases i <;> simp [pauliX_apply, pauliY_apply, pauliZ_apply, ← mul_assoc]

/-- Products of operators on two qubits are taken factor by factor. -/
theorem mapL_mul_mapL (A B C D : Spinor →L[ℂ] Spinor) :
    TensorProduct.mapL A B * TensorProduct.mapL C D = TensorProduct.mapL (A * C) (B * D) :=
  (TensorProduct.mapL_mul A C B D).symm

/-- `1 ⊗ 1 = 1`. -/
theorem mapL_one_one : TensorProduct.mapL (1 : Spinor →L[ℂ] Spinor) (1 : Spinor →L[ℂ] Spinor)
    = 1 :=
  TensorProduct.mapL_id_id

/-! ## The properties of the square -/

/-- The entries of the square are observables. -/
theorem isSelfAdjoint_square (i j : Fin 3) : IsSelfAdjoint (square i j) := by
  have h : ∀ A B : Spinor →L[ℂ] Spinor, IsSelfAdjoint A → IsSelfAdjoint B →
      IsSelfAdjoint (TensorProduct.mapL A B) := fun A B hA hB => by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq,
      hB.star_eq]
  have hX : IsSelfAdjoint sX := pauliX.2
  have hY : IsSelfAdjoint sY := pauliY.2
  have hZ : IsSelfAdjoint sZ := pauliZ.2
  have h1 : IsSelfAdjoint (1 : Spinor →L[ℂ] Spinor) := .one _
  fin_cases i <;> fin_cases j <;> exact h _ _ (by assumption) (by assumption)

/-- The entries of the square have the values `±1`. -/
theorem square_mul_self (i j : Fin 3) : square i j * square i j = 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [square, mapL_mul_mapL, sX_mul_sX, sY_mul_sY, sZ_mul_sZ, mapL_one_one]

/-- **The observables of a row commute.** -/
theorem commute_square_row (i j k : Fin 3) : Commute (square i j) (square i k) := by
  unfold Commute SemiconjBy
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [square, mapL_mul_mapL, sX_mul_sY, sY_mul_sX, sY_mul_sZ, sZ_mul_sY, sZ_mul_sX,
      sX_mul_sZ, TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, smul_smul]

/-- **The observables of a column commute.** -/
theorem commute_square_col (i j k : Fin 3) : Commute (square i k) (square j k) := by
  unfold Commute SemiconjBy
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [square, mapL_mul_mapL, sX_mul_sY, sY_mul_sX, sY_mul_sZ, sZ_mul_sY, sZ_mul_sX,
      sX_mul_sZ, TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, smul_smul]

/-- **The product along every row is `+1`.** -/
theorem square_prod_row (i : Fin 3) : square i 0 * square i 1 * square i 2 = 1 := by
  fin_cases i <;>
    simp [square, mapL_mul_mapL, sX_mul_sX, sY_mul_sY, sZ_mul_sZ, sX_mul_sY, sY_mul_sX,
      TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, smul_smul, mapL_one_one]

/-- **The product along a column is `+1`, except for the last one, where it is `-1`.** -/
theorem square_prod_col (j : Fin 3) :
    square 0 j * square 1 j * square 2 j = if j = 2 then -1 else 1 := by
  fin_cases j <;>
    simp [square, mapL_mul_mapL, sX_mul_sX, sY_mul_sY, sZ_mul_sZ, sX_mul_sY,
      TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, smul_smul, mapL_one_one]

/-- **No values fit the square**: there are no nine numbers whose products along the rows and
columns are those of the operators. -/
theorem no_square_values (v : Fin 3 → Fin 3 → ℝ) (hrow : ∀ i, v i 0 * v i 1 * v i 2 = 1)
    (hcol : ∀ j, v 0 j * v 1 j * v 2 j = if j = 2 then -1 else 1) : False := by
  have h0 := hcol 0
  have h1 := hcol 1
  have h2 := hcol 2
  simp at h0 h1 h2
  have h : (1 : ℝ) = -1 := by
    calc (1 : ℝ)
        = (v 0 0 * v 0 1 * v 0 2) * (v 1 0 * v 1 1 * v 1 2) * (v 2 0 * v 2 1 * v 2 2) := by
          rw [hrow, hrow, hrow, one_mul, one_mul]
      _ = (v 0 0 * v 1 0 * v 2 0) * (v 0 1 * v 1 1 * v 2 1) * (v 0 2 * v 1 2 * v 2 2) := by ring
      _ = -1 := by rw [h0, h1, h2, one_mul, one_mul]
  norm_num at h

/-- The constant observable `1 = (-1)(-1)` has the value `1`. -/
theorem IsNoncontextualValuation.map_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {val : (H →L[ℂ] H) → ℝ}
    (h : IsNoncontextualValuation val) : val 1 = 1 := by
  have hs : IsSelfAdjoint (-1 : H →L[ℂ] H) := (IsSelfAdjoint.one _).neg
  have h1 := h.map_mul _ _ hs hs (Commute.refl _)
  rwa [neg_one_mul, neg_neg, h.map_neg_one, neg_one_mul, neg_neg] at h1

/-- A noncontextual valuation is multiplicative on three commuting observables. -/
theorem IsNoncontextualValuation.map_mul_three {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {val : (H →L[ℂ] H) → ℝ}
    (h : IsNoncontextualValuation val) {R S T : H →L[ℂ] H} (hR : IsSelfAdjoint R)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (hRS : Commute R S) (hRT : Commute R T)
    (hST : Commute S T) : val (R * S * T) = val R * val S * val T := by
  rw [h.map_mul (R * S) T ((hR.commute_iff hS).mp hRS) hT (hRT.mul_left hST),
    h.map_mul R S hR hS hRS]

/-- **Kochen–Specker theorem** for two qubits: the observables cannot all have noncontextual
values. -/
theorem no_noncontextual_valuation (val : TwoQubitOp → ℝ) : ¬ IsNoncontextualValuation val := by
  intro h
  refine no_square_values (fun i j => val (square i j)) (fun i => ?_) (fun j => ?_)
  · rw [← h.map_mul_three (isSelfAdjoint_square _ _) (isSelfAdjoint_square _ _)
      (isSelfAdjoint_square _ _) (commute_square_row _ _ _) (commute_square_row _ _ _)
      (commute_square_row _ _ _), square_prod_row, h.map_one]
  · rw [← h.map_mul_three (isSelfAdjoint_square _ _) (isSelfAdjoint_square _ _)
      (isSelfAdjoint_square _ _) (commute_square_col _ _ _) (commute_square_col _ _ _)
      (commute_square_col _ _ _), square_prod_col]
    split
    · exact h.map_neg_one
    · exact h.map_one

end PhysicsMath.QuantumMechanics.Nonlocality
