module

public import PhysicsMath.QuantumMechanics.AngularMomentum.Addition
public import PhysicsMath.QuantumMechanics.AngularMomentum.Examples.SpinHalf
public import PhysicsMath.QuantumMechanics.AngularMomentum.Spectrum

/-!
# Two spins 1/2: singlet and triplet

The coupling of two spins `1/2` is the exchange of the two spins:
`S⁽¹⁾·S⁽²⁾ = (ħ²/4) (2 P - 1)` with `P (a ⊗ b) = b ⊗ a`. Antisymmetric states (the singlet,
`j = 0`) have `S⁽¹⁾·S⁽²⁾ = -3ħ²/4`, symmetric states (the triplet, `j = 1`) have `ħ²/4`.

## Main results
- `coupling_tmul`: `S⁽¹⁾·S⁽²⁾ (a ⊗ b) = (ħ²/4) (2 b ⊗ a - a ⊗ b)`
- `singlet_coupling`, `singlet_sq`: the singlet has `S⁽¹⁾·S⁽²⁾ = -3ħ²/4` and `j = 0`
- `triplet_coupling`, `triplet_sq`, `triplet_third`: the three triplet states have
  `S⁽¹⁾·S⁽²⁾ = ħ²/4`, `j = 1` and `m = 1, 0, -1`
- `orthonormal_singlet_triplet`: the four states are orthonormal, so they are a basis
- `coupling_minimal_polynomial`: `-3ħ²/4` and `ħ²/4` are the only values of the coupling

## Not covered
Identical particles (the spins are distinguishable), more than two spins, and orbital angular
momentum.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.8
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct
open Matrix

namespace PhysicsMath.QuantumMechanics.AngularMomentum.TwoSpins

open Foundations Foundations.SpinHalf Composite

variable (ħ : ℝ) (hħ : 0 < ħ)

/-- The spin up vector. -/
noncomputable abbrev up : Spinor := !₂[1, 0]

/-- The spin down vector. -/
noncomputable abbrev down : Spinor := !₂[0, 1]

/-- The total spin of two spins `1/2`. -/
noncomputable abbrev total : Triple ħ (Spinor ⊗[ℂ] Spinor) := (spinHalf ħ hħ).add (spinHalf ħ hħ)

/-- Every spinor is a combination of spin up and spin down. -/
theorem spinor_eq (a : Spinor) : a = a 0 • up + a 1 • down := by
  ext i
  fin_cases i <;> simp

/-- **The coupling is the exchange of the spins**:
`S⁽¹⁾·S⁽²⁾ (a ⊗ b) = (ħ²/4) (2 b ⊗ a - a ⊗ b)`. -/
theorem coupling_tmul (a b : Spinor) :
    (spinHalf ħ hħ).coupling (spinHalf ħ hħ) (a ⊗ₜ[ℂ] b)
      = ((ħ ^ 2 / 4 : ℝ) : ℂ) • ((2 : ℂ) • (b ⊗ₜ[ℂ] a) - a ⊗ₜ[ℂ] b) := by
  have hJ := spinHalf_J ħ hħ
  have h : (spinHalf ħ hħ).coupling (spinHalf ħ hħ) (a ⊗ₜ[ℂ] b)
      = ∑ k, (spinHalf ħ hħ).J k a ⊗ₜ[ℂ] (spinHalf ħ hħ).J k b := by
    rw [Triple.coupling, sum_apply]
    rfl
  rw [h, Fin.sum_univ_three, hJ.1, hJ.2.1, hJ.2.2, spinor_eq a, spinor_eq b]
  simp only [smul_apply, map_add, map_smul, up, down, pauliX_apply, pauliY_apply, pauliZ_apply]
  have hX : ∀ x y : ℂ, (!₂[x, y] : Spinor) = x • !₂[1, 0] + y • !₂[0, 1] := fun x y => by
    ext i
    fin_cases i <;> simp
  rw [hX (-Complex.I * 0), hX (-Complex.I * 1), hX 1 (-0), hX 0 (-1)]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- The singlet state `(↑↓ - ↓↑)/√2`. -/
noncomputable def singlet : Spinor ⊗[ℂ] Spinor :=
  (√2 : ℂ)⁻¹ • (up ⊗ₜ[ℂ] down - down ⊗ₜ[ℂ] up)

/-- The triplet states `↑↑`, `(↑↓ + ↓↑)/√2`, `↓↓`, with `m = 1, 0, -1`. -/
noncomputable def triplet : Fin 3 → Spinor ⊗[ℂ] Spinor :=
  ![up ⊗ₜ[ℂ] up, (√2 : ℂ)⁻¹ • (up ⊗ₜ[ℂ] down + down ⊗ₜ[ℂ] up), down ⊗ₜ[ℂ] down]

/-- **The singlet** has `S⁽¹⁾·S⁽²⁾ = -3ħ²/4`. -/
theorem singlet_coupling :
    (spinHalf ħ hħ).coupling (spinHalf ħ hħ) singlet
      = ((-(3 * ħ ^ 2 / 4) : ℝ) : ℂ) • singlet := by
  simp only [singlet, map_smul, map_sub, coupling_tmul]
  match_scalars <;> ring

/-- **The triplet** has `S⁽¹⁾·S⁽²⁾ = ħ²/4`. -/
theorem triplet_coupling (i : Fin 3) :
    (spinHalf ħ hħ).coupling (spinHalf ħ hħ) (triplet i)
      = ((ħ ^ 2 / 4 : ℝ) : ℂ) • triplet i := by
  fin_cases i <;>
    simp only [triplet, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_smul, map_add, coupling_tmul] <;>
    match_scalars <;> ring

/-- `S² = 3ħ²/2 + 2 S⁽¹⁾·S⁽²⁾` for the total spin of two spins `1/2`. -/
theorem total_sq_apply (v : Spinor ⊗[ℂ] Spinor) :
    (total ħ hħ).sq v = ((3 / 2 * ħ ^ 2 : ℝ) : ℂ) • v
      + (2 : ℂ) • (spinHalf ħ hħ).coupling (spinHalf ħ hħ) v := by
  have h : (total ħ hħ).sq
      = ((3 / 2 * ħ ^ 2 : ℝ) : ℂ) • 1 + (2 : ℂ) • (spinHalf ħ hħ).coupling (spinHalf ħ hħ) := by
    rw [total, Triple.sq_add, spinHalf_sq, ContinuousLinearMap.rTensor_smul,
      ContinuousLinearMap.lTensor_smul, ContinuousLinearMap.rTensor_one]
    have h1 : (1 : Spinor →L[ℂ] Spinor).lTensor Spinor = 1 :=
      ContinuousLinearMap.lTensor_one _
    rw [h1]
    match_scalars <;> ring
  rw [h, add_apply, smul_apply, smul_apply, one_apply_eq_self]

/-- The singlet has total spin `j = 0`. -/
theorem singlet_sq : (total ħ hħ).sq singlet = casimir ħ 0 • singlet := by
  rw [total_sq_apply, singlet_coupling, casimir, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- The triplet states have total spin `j = 1`. -/
theorem triplet_sq (i : Fin 3) : (total ħ hħ).sq (triplet i) = casimir ħ 2 • triplet i := by
  rw [total_sq_apply, triplet_coupling, casimir, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- The triplet states have `S₃ = ħ, 0, -ħ`. -/
theorem triplet_third (i : Fin 3) :
    (total ħ hħ).J 2 (triplet i) = ((ħ * (1 - (i : ℕ)) : ℝ) : ℂ) • triplet i := by
  have h : ∀ a b : Spinor, (total ħ hħ).J 2 (a ⊗ₜ[ℂ] b)
      = (spinHalf ħ hħ).J 2 a ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] (spinHalf ħ hħ).J 2 b := fun a b => by
    rw [total, Triple.J_add, add_apply]
    rfl
  have hu : (spinHalf ħ hħ).J 2 up = ((ħ / 2 : ℝ) : ℂ) • up := by
    rw [(spinHalf_J ħ hħ).2.2, smul_apply, pauliZ_apply, neg_zero]
  have hd : (spinHalf ħ hħ).J 2 down = ((-(ħ / 2) : ℝ) : ℂ) • down := by
    have hneg : (!₂[0, -1] : Spinor) = -down := by
      ext i
      fin_cases i <;> simp
    rw [(spinHalf_J ħ hħ).2.2, smul_apply, pauliZ_apply, hneg, smul_neg, Complex.ofReal_neg,
      neg_smul]
  fin_cases i <;>
    simp only [triplet, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_smul, map_add, h, hu, hd,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] <;>
    match_scalars <;> ring

/-- The inner product is conjugate linear in the first argument, for the scalar multiplication of
the tensor product. -/
private theorem inner_smul_left_tensor (c : ℂ) (x y : Spinor ⊗[ℂ] Spinor) :
    ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ := inner_smul_left x y c

/-- The inner product is linear in the second argument, for the scalar multiplication of the tensor
product. -/
private theorem inner_smul_right_tensor (c : ℂ) (x y : Spinor ⊗[ℂ] Spinor) :
    ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ := inner_smul_right x y c

/-- **The singlet and the triplet are orthonormal**; as the space has dimension `4`, they form a
basis. -/
theorem orthonormal_singlet_triplet :
    Orthonormal ℂ ![singlet, triplet 0, triplet 1, triplet 2] := by
  have h2 : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le, Complex.ofReal_ofNat]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [singlet, triplet, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, inner_smul_left_tensor, inner_smul_right_tensor,
      inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, TensorProduct.inner_tmul, inner_spinor,
      map_inv₀, Complex.conj_ofReal, map_zero, map_one, mul_zero, mul_one, add_zero,
      zero_add, sub_zero, zero_sub, Fin.reduceEq, ite_true, ite_false]
  all_goals ring_nf
  all_goals
    rw [sq, h2]
    norm_num

/-- The coupling has no other values than `-3ħ²/4` and `ħ²/4`:
`(S·S + 3ħ²/4)(S·S - ħ²/4) = 0`. -/
theorem coupling_minimal_polynomial :
    ((spinHalf ħ hħ).coupling (spinHalf ħ hħ) + ((3 * ħ ^ 2 / 4 : ℝ) : ℂ) • 1)
      * ((spinHalf ħ hħ).coupling (spinHalf ħ hħ) - ((ħ ^ 2 / 4 : ℝ) : ℂ) • 1) = 0 := by
  apply ContinuousLinearMap.coe_injective
  refine TensorProduct.ext' fun a b => ?_
  simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, add_apply, sub_apply, smul_apply,
    one_apply_eq_self, coupling_tmul, map_sub, map_smul, zero_apply]
  match_scalars <;> ring

end PhysicsMath.QuantumMechanics.AngularMomentum.TwoSpins
