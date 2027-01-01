module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import PhysicsMath.Mathematics.FermionModes
public import PhysicsMath.Mathematics.GriffithsInequalities
public import PhysicsMath.Mathematics.TracePower
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.DualCoupling

/-!
# The transfer matrix of the Ising model on a torus

`M` rows of `N` sites with periodic boundary conditions in both directions. `K₁` is the coupling
between neighbouring rows and `K₂` the coupling inside a row, both including the inverse
temperature. The partition function is `tr V^M` with the symmetric, positive definite matrix
`V = V₂^(1/2) V₁ V₂^(1/2)` indexed by the configurations of one row. A row is described by the
set `T` of its sites with spin `-1`.

## Physical assumptions
The nearest-neighbour Ising model is an input. Its Gibbs state is the canonical distribution of
`Canonical/`, so no postulate is added.

## Main definitions
- `torusEnergy`, `torusPartitionFunction`: the model, with `β = 1`
- `rowSpin`, `rowChar`: the spins of a row and the characters `∏_(j ∈ S) s_j`
- `bondWeight`, `rowWeight`, `transferMatrix`: `V₁`, the diagonal `V₂^(1/2)` and `V`

## Main results
- `prod_transferMatrix_apply`: the product of the entries of `V` along a cycle is the Boltzmann
  factor
- `trace_transferMatrix_pow`: `tr V^M = Z(M, N)`
- `sum_bondWeight_mul_rowChar`: the characters diagonalize `V₁`
- `posDef_transferMatrix`: `V` is positive definite for `K₁ > 0`
- `le_torusPartitionFunction_of_eigenvector`, `torusPartitionFunction_le`: `Z` lies between
  `ν^M` for every eigenvalue `ν` of `V` and `2^N λ^M` for a bound `λ` of the eigenvalues

## References
- H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*, Phys. Rev.
  **60**, 252 (1941)
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Matrix Finset Real PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical
open scoped ComplexOrder

/-- The energy of the Ising model on the torus of `M` rows and `N` columns, in units of the
temperature: `K₁` couples neighbouring rows and `K₂` neighbours inside a row. -/
def torusEnergy {M N : ℕ} [NeZero M] [NeZero N] (K₁ K₂ : ℝ) (σ : Fin M → Fin N → ℤˣ) : ℝ :=
  -∑ i, ∑ j, (K₁ * (signValue (σ i j) * signValue (σ (i + 1) j))
    + K₂ * (signValue (σ i j) * signValue (σ i (j + 1))))

/-- The partition function `Z(M, N)` of the Ising model on the torus. -/
noncomputable def torusPartitionFunction (M N : ℕ) [NeZero M] [NeZero N] (K₁ K₂ : ℝ) : ℝ :=
  partitionFunction (torusEnergy (M := M) (N := N) K₁ K₂) 1

variable {N : ℕ}

/-- The spin at the site `j` of a row whose sites with spin `-1` form the set `T`. -/
def rowSpin (T : Finset (Fin N)) (j : Fin N) : ℝ := if j ∈ T then -1 else 1

theorem rowSpin_mul_self (T : Finset (Fin N)) (j : Fin N) : rowSpin T j * rowSpin T j = 1 := by
  unfold rowSpin
  split_ifs <;> norm_num

/-- A spin has the absolute value `1`. -/
theorem abs_rowSpin (T : Finset (Fin N)) (j : Fin N) : |rowSpin T j| = 1 := by
  unfold rowSpin
  split_ifs <;> norm_num

/-- Reversing all spins of a row. -/
theorem rowSpin_compl (T : Finset (Fin N)) (j : Fin N) : rowSpin Tᶜ j = -rowSpin T j := by
  unfold rowSpin
  by_cases h : j ∈ T <;> simp [h]

/-- The character `∏_(j ∈ S) s_j` of the row with the down spins `T`. -/
def rowChar (S T : Finset (Fin N)) : ℝ := ∏ j ∈ S, rowSpin T j

theorem rowChar_eq_prod (S T : Finset (Fin N)) :
    rowChar S T = ∏ j, if j ∈ S ∧ j ∈ T then -1 else 1 := by
  rw [rowChar, prod_ite_mem_eq S (rowSpin T) |>.symm]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ S <;> simp [rowSpin, h]

theorem rowChar_comm (S T : Finset (Fin N)) : rowChar S T = rowChar T S := by
  simp only [rowChar_eq_prod, and_comm]

theorem rowChar_compl (S T : Finset (Fin N)) : rowChar S Tᶜ = (-1) ^ S.card * rowChar S T := by
  simp only [rowChar, rowSpin_compl, prod_neg]

/-- The characters are orthogonal. -/
theorem sum_rowChar_mul_rowChar (S U : Finset (Fin N)) :
    ∑ T, rowChar S T * rowChar T U = if S = U then 2 ^ N else 0 := by
  have h : ∀ T : Finset (Fin N),
      rowChar S T * rowChar T U = ∏ j ∈ T, rowSpin S j * rowSpin U j := fun T => by
    rw [rowChar_comm S T, rowChar, rowChar, prod_mul_distrib]
  simp only [h, ← powerset_univ, ← prod_one_add]
  split_ifs with hSU
  · subst hSU
    simp [rowSpin_mul_self, one_add_one_eq_two]
  · obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ S ↔ j ∈ U) := by
      by_contra h'
      push Not at h'
      exact hSU (Finset.ext h')
    refine prod_eq_zero (mem_univ j) ?_
    by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ U <;> simp_all [rowSpin]

/-- The weight `V₁` of the bonds between two neighbouring rows. -/
noncomputable def bondWeight (K₁ : ℝ) (T U : Finset (Fin N)) : ℝ :=
  exp (K₁ * ∑ j, rowSpin T j * rowSpin U j)

/-- The eigenvalue of `V₁` on the character of `S`. -/
noncomputable def bondEigenvalue (K₁ : ℝ) (S : Finset (Fin N)) : ℝ :=
  ∏ j, (exp K₁ + rowSpin S j * exp (-K₁))

theorem bondEigenvalue_pos {K₁ : ℝ} (hK : 0 < K₁) (S : Finset (Fin N)) :
    0 < bondEigenvalue K₁ S := by
  refine prod_pos fun j _ => ?_
  have h : exp (-K₁) < exp K₁ := exp_lt_exp.mpr (by linarith)
  unfold rowSpin
  split_ifs
  · rw [neg_one_mul]
    linarith
  · positivity

/-- **The characters are the eigenvectors of `V₁`.** -/
theorem sum_bondWeight_mul_rowChar (K₁ : ℝ) (S T : Finset (Fin N)) :
    ∑ U, bondWeight K₁ T U * rowChar S U = bondEigenvalue K₁ S * rowChar S T := by
  set f : Fin N → ℝ := fun j => exp (-(K₁ * rowSpin T j)) * rowSpin S j with hf
  set g : Fin N → ℝ := fun j => exp (K₁ * rowSpin T j) with hg
  have h : ∀ U : Finset (Fin N),
      bondWeight K₁ T U * rowChar S U = (∏ j ∈ U, f j) * ∏ j ∈ Uᶜ, g j := fun U => by
    have h1 : bondWeight K₁ T U = ∏ j, exp (K₁ * (rowSpin T j * rowSpin U j)) := by
      rw [bondWeight, mul_sum, exp_sum]
    have h2 : rowChar S U = ∏ j, if j ∈ U then rowSpin S j else 1 := by
      rw [rowChar_comm, rowChar, prod_ite_mem_eq]
    rw [h1, h2, ← prod_mul_distrib, ← prod_mul_prod_compl U]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      have hU : rowSpin U j = -1 := ite_eq_left hj
      rw [ite_eq_left hj, hU, mul_neg_one, mul_neg]
    · refine prod_congr rfl fun j hj => ?_
      rw [mem_compl] at hj
      rw [ite_eq_right hj, mul_one, hg]
      simp [rowSpin, hj]
  simp only [h, ← Fintype.prod_add]
  rw [bondEigenvalue, rowChar_comm, rowChar, ← prod_ite_mem_eq T (rowSpin S),
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hT : j ∈ T <;> by_cases hS : j ∈ S <;> simp [hf, hg, rowSpin, hT, hS] <;> ring

/-- The square root `V₂^(1/2)` of the weight of the bonds inside a row. -/
noncomputable def rowWeight [NeZero N] (K₂ : ℝ) (T : Finset (Fin N)) : ℝ :=
  exp (K₂ / 2 * ∑ j, rowSpin T j * rowSpin T (j + 1))

theorem rowWeight_compl [NeZero N] (K₂ : ℝ) (T : Finset (Fin N)) :
    rowWeight K₂ Tᶜ = rowWeight K₂ T := by
  simp only [rowWeight, rowSpin_compl, neg_mul_neg]

/-- The **transfer matrix** `V = V₂^(1/2) V₁ V₂^(1/2)`. -/
noncomputable def transferMatrix (N : ℕ) [NeZero N] (K₁ K₂ : ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  Matrix.of fun T U => ((rowWeight K₂ T * bondWeight K₁ T U * rowWeight K₂ U : ℝ) : ℂ)

/-- The configuration of a row from the set of its down spins. -/
def rowEquiv (N : ℕ) : Finset (Fin N) ≃ (Fin N → ℤˣ) where
  toFun T j := if j ∈ T then -1 else 1
  invFun σ := univ.filter fun j => σ j = -1
  left_inv T := by
    ext j
    by_cases h : j ∈ T <;> simp [h]
  right_inv σ := by
    funext j
    rcases Int.units_eq_one_or (σ j) with h | h <;> simp [h]

theorem signValue_rowEquiv (T : Finset (Fin N)) (j : Fin N) :
    signValue (rowEquiv N T j) = rowSpin T j := by
  by_cases h : j ∈ T <;> simp [rowEquiv, rowSpin, signValue, h]

variable [NeZero N] {K₁ K₂ : ℝ}

/-- The product of the entries of `V` along a cycle of rows is the Boltzmann factor of the
configuration of the torus. -/
theorem prod_transferMatrix_apply {M : ℕ} [NeZero M] (K₁ K₂ : ℝ) (f : Fin M → Finset (Fin N)) :
    ∏ i, transferMatrix N K₁ K₂ (f i) (f (i + 1))
      = (exp (-1 * torusEnergy K₁ K₂
          (Equiv.piCongrRight (fun _ : Fin M => rowEquiv N) f)) : ℂ) := by
  simp only [transferMatrix, of_apply, ← Complex.ofReal_prod]
  congr 1
  simp only [rowWeight, bondWeight, ← exp_add, ← exp_sum, torusEnergy, neg_mul, one_mul, neg_neg,
    Equiv.piCongrRight_apply, Pi.map_apply, signValue_rowEquiv]
  congr 1
  have hshift : ∑ i : Fin M, K₂ / 2 * ∑ j, rowSpin (f (i + 1)) j * rowSpin (f (i + 1)) (j + 1)
      = ∑ i : Fin M, K₂ / 2 * ∑ j, rowSpin (f i) j * rowSpin (f i) (j + 1) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin M))
      fun i => K₂ / 2 * ∑ j, rowSpin (f i) j * rowSpin (f i) (j + 1)
  simp only [sum_add_distrib, hshift, ← mul_sum]
  ring

/-- **The transfer matrix gives the partition function**: `tr V^M = Z(M, N)`. -/
theorem trace_transferMatrix_pow (M : ℕ) [NeZero M] (K₁ K₂ : ℝ) :
    (transferMatrix N K₁ K₂ ^ M).trace = (torusPartitionFunction M N K₁ K₂ : ℂ) := by
  rw [trace_pow_eq_sum_cycles, torusPartitionFunction, partitionFunction,
    ← (Equiv.piCongrRight fun _ : Fin M => rowEquiv N).sum_comp, Complex.ofReal_sum]
  exact sum_congr rfl fun f _ => prod_transferMatrix_apply K₁ K₂ f

/-- The matrix of the characters, `H_(T S) = ∏_(j ∈ S) s_j(T)`. -/
def charMatrix (N : ℕ) : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  Matrix.of fun S T => (rowChar S T : ℂ)

theorem charMatrix_mul_self (N : ℕ) : charMatrix N * charMatrix N = (2 ^ N : ℂ) • 1 := by
  ext S U
  have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_rowChar_mul_rowChar S U)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [charMatrix, of_apply]
  rw [h]
  split_ifs <;> simp

theorem conjTranspose_charMatrix (N : ℕ) : (charMatrix N)ᴴ = charMatrix N := by
  ext S T
  rw [conjTranspose_apply, charMatrix, of_apply, of_apply, rowChar_comm, Complex.star_def,
    Complex.conj_ofReal]

theorem isUnit_charMatrix (N : ℕ) : IsUnit (charMatrix N) := by
  refine isUnit_iff_exists.mpr ⟨(2 ^ N : ℂ)⁻¹ • charMatrix N, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_smul, Matrix.smul_mul, charMatrix_mul_self, smul_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

theorem charMatrix_mulVec_injective (N : ℕ) :
    Function.Injective (charMatrix N *ᵥ ·) :=
  mulVec_injective_iff_isUnit.mpr (isUnit_charMatrix N)

/-- **The transfer matrix is positive definite.** -/
theorem posDef_transferMatrix (hK : 0 < K₁) (K₂ : ℝ) : (transferMatrix N K₁ K₂).PosDef := by
  set D : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
    diagonal fun T => (rowWeight K₂ T : ℂ) with hD
  set L : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
    diagonal fun S => ((bondEigenvalue K₁ S / 2 ^ N : ℝ) : ℂ) with hL
  have hLpos : L.PosDef := PosDef.diagonal fun S => by
    have := bondEigenvalue_pos hK S
    rw [Complex.zero_lt_real]
    positivity
  have hDu : IsUnit D := by
    rw [hD, isUnit_diagonal, Pi.isUnit_iff]
    exact fun T => isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (exp_ne_zero _))
  have hfac : transferMatrix N K₁ K₂ = D * charMatrix N * L * (D * charMatrix N)ᴴ := by
    have hDh : Dᴴ = D := by
      rw [hD, diagonal_conjTranspose]
      congr 1
      funext T
      simp
    have hV1 : charMatrix N * L * charMatrix N
        = Matrix.of fun T U => (bondWeight K₁ T U : ℂ) := by
      ext T U
      have key : ∑ S, rowChar T S * (bondEigenvalue K₁ S / 2 ^ N) * rowChar S U
          = bondWeight K₁ T U := by
        have hexp : ∀ S : Finset (Fin N), bondEigenvalue K₁ S * rowChar S T
            = ∑ W, bondWeight K₁ T W * rowChar S W := fun S =>
          (sum_bondWeight_mul_rowChar K₁ S T).symm
        have h1 : ∀ S : Finset (Fin N),
            rowChar T S * (bondEigenvalue K₁ S / 2 ^ N) * rowChar S U
              = (∑ W, bondWeight K₁ T W * (rowChar W S * rowChar S U)) / 2 ^ N := fun S => by
          rw [rowChar_comm T S, mul_div_assoc', mul_comm (rowChar S T), hexp, div_mul_eq_mul_div,
            sum_mul]
          congr 1
          exact sum_congr rfl fun W _ => by rw [rowChar_comm S W, mul_assoc]
        simp only [h1, ← sum_div]
        rw [sum_comm]
        simp only [← mul_sum, sum_rowChar_mul_rowChar, mul_ite, mul_zero, sum_ite_eq',
          mem_univ, ite_true]
        rw [mul_div_assoc, div_self (pow_ne_zero _ two_ne_zero), mul_one]
      rw [hL, Matrix.mul_apply]
      simp only [mul_diagonal, charMatrix, of_apply]
      exact_mod_cast key
    rw [conjTranspose_mul, hDh, conjTranspose_charMatrix]
    have hassoc : D * charMatrix N * L * (charMatrix N * D)
        = D * (charMatrix N * L * charMatrix N) * D := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hV1]
    ext T U
    rw [hD, mul_diagonal, diagonal_mul, transferMatrix, of_apply, of_apply]
    push_cast
    ring
  rw [hfac]
  exact hLpos.mul_mul_conjTranspose_same
    (vecMul_injective_iff_isUnit.mpr (hDu.mul (isUnit_charMatrix N)))

/-- `Z(M, N) = ∑ λ_i^M` over the eigenvalues of the transfer matrix. -/
theorem torusPartitionFunction_eq_sum_eigenvalues (M : ℕ) [NeZero M]
    (hV : (transferMatrix N K₁ K₂).IsHermitian) :
    torusPartitionFunction M N K₁ K₂ = ∑ i, hV.eigenvalues i ^ M := by
  have h := trace_transferMatrix_pow (N := N) M K₁ K₂
  rw [trace_pow_eq_sum_eigenvalues hV] at h
  exact_mod_cast h.symm

/-- `Z(M, N) ≥ ν^M` for every eigenvalue `ν` of the transfer matrix. -/
theorem le_torusPartitionFunction_of_eigenvector (M : ℕ) [NeZero M] (hK : 0 < K₁)
    {φ : Finset (Fin N) → ℂ} {ν : ℝ} (hφ : φ ≠ 0)
    (h : transferMatrix N K₁ K₂ *ᵥ φ = (ν : ℂ) • φ) :
    ν ^ M ≤ torusPartitionFunction M N K₁ K₂ := by
  have hV := posDef_transferMatrix (N := N) hK K₂
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq hV.isHermitian hφ h
  rw [torusPartitionFunction_eq_sum_eigenvalues M hV.isHermitian, ← hi]
  exact single_le_sum (f := fun i => hV.isHermitian.eigenvalues i ^ M)
    (fun j _ => (pow_pos (hV.eigenvalues_pos j) M).le) (mem_univ i)

/-- `Z(M, N) ≤ 2^N λ^M` if all eigenvalues of the transfer matrix are at most `λ`. -/
theorem torusPartitionFunction_le (M : ℕ) [NeZero M] (hK : 0 < K₁) {bound : ℝ}
    (h : ∀ (ν : ℝ) (φ : Finset (Fin N) → ℂ), φ ≠ 0 →
      transferMatrix N K₁ K₂ *ᵥ φ = (ν : ℂ) • φ → ν ≤ bound) :
    torusPartitionFunction M N K₁ K₂ ≤ 2 ^ N * bound ^ M := by
  have hV := posDef_transferMatrix (N := N) hK K₂
  rw [torusPartitionFunction_eq_sum_eigenvalues M hV.isHermitian]
  have hle : ∀ i ∈ univ, hV.isHermitian.eigenvalues i ^ M ≤ bound ^ M := fun i _ => by
    refine pow_le_pow_left₀ (hV.eigenvalues_pos i).le
      (h _ (⇑(hV.isHermitian.eigenvectorBasis i)) ?_ ?_) M
    · exact fun h0 => hV.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
        ((WithLp.ofLp_eq_zero 2).mp h0)
    · rw [hV.isHermitian.mulVec_eigenvectorBasis, Complex.coe_smul]
  refine (sum_le_card_nsmul _ _ _ hle).trans_eq ?_
  rw [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

end PhysicsMath.StatisticalMechanics.IsingModel
