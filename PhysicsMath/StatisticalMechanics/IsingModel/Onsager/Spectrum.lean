module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Dispersion
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.FermionModes
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Fock

/-!
# Diagonalization of the transfer matrix

The waves with the momenta `q_k = (2k+s)π/N` turn the linear map `R` of
`fockTransferClosing` into `2×2` matrices with the eigenvalues `e^(±ε(q_k))`. Their eigenvectors
give `N` fermion operators `a_k` with `W a_k = e^(ε(q_k)) a_k W`. Hence, for the antiperiodic
momenta `s = 1` of the even sector, the largest eigenvalue of `W`, and with Perron's argument of
the transfer matrix, is at most

`λ = (2 sinh 2K₁)^(N/2) e^(∑_k ε(q_k) / 2)`,

and the transfer matrix has an eigenvalue of at least `λ e^(-2K₁* - 2K₂)`. This bounds the
partition function from both sides.

## Physical assumptions
Those of `Transfer`.

## Main definitions
- `closingMomentum`, `antiMomentum`: the momenta (from `FermionModes.lean`)
- `onsagerEigenvalue`: `λ`

## Main results
- `exists_fermionModes_closing`, `exists_fermionModes` (`FermionModes.lean`): the operators `a_k`
- `le_onsagerEigenvalue_of_eigenvector`: all eigenvalues of the transfer matrix are at most `λ`
- `pow_le_torusPartitionFunction`, `torusPartitionFunction_le_pow`:
  `(λ e^(-2K₁* - 2K₂))^M ≤ Z(M, N) ≤ 2^N λ^M`

## Not covered
The full spectrum of the transfer matrix and the degeneracy of its largest eigenvalue below the
critical temperature. The two sectors are compared above it, in `Sectors`.

## References
- T. D. Schultz, D. C. Mattis, E. H. Lieb, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Matrix Finset Real Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains
open scoped ComplexOrder ComplexConjugate

variable {N : ℕ} {K₁ K₂ : ℝ}

/-- The bound `λ = (2 sinh 2K₁)^(N/2) e^(∑_k ε(q_k) / 2)` of the transfer matrix. -/
noncomputable def onsagerEigenvalue (N : ℕ) (K₁ K₂ : ℝ) : ℝ :=
  transferScale N K₁ * Real.exp ((∑ k, onsagerEnergy K₁ K₂ (antiMomentum N k)) / 2)

theorem onsagerEigenvalue_pos (hK₁ : 0 < K₁) : 0 < onsagerEigenvalue N K₁ K₂ :=
  mul_pos (transferScale_pos hK₁) (Real.exp_pos _)

variable [NeZero N]

omit [NeZero N] in
private theorem card_finset_fin :
    Fintype.card (Finset (Fin N)) = 2 ^ Fintype.card (Fin N) := Fintype.card_finset

/-- All eigenvalues of `W` are at most `λ`. -/
theorem posSemidef_onsagerEigenvalue_sub_fockTransfer (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    ((onsagerEigenvalue N K₁ K₂ : ℂ) • 1 - fockTransfer N K₁ K₂).PosSemidef := by
  obtain ⟨a, haa, haa', hVa, -⟩ := exists_fermionModes (N := N) hK₁ hK₂
  have hpos := posDef_fockTransfer (N := N) hK₁ K₂
  have hbound := (exists_vacuum_of_ladder hpos
    (fun k => onsagerEnergy_pos hK₁ hK₂ (cos_antiMomentum_ne_one k)) haa haa' hVa
    card_finset_fin (transferScale_pos hK₁) (det_fockTransfer K₁ K₂)).2
  have hH : ((onsagerEigenvalue N K₁ K₂ : ℂ) • 1 - fockTransfer N K₁ K₂).IsHermitian := by
    refine IsHermitian.sub ?_ hpos.isHermitian
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, conj_ofReal]
  refine hH.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
  set y : Finset (Fin N) → ℂ := ⇑(hH.eigenvectorBasis i) with hy
  have hy0 : y ≠ 0 := fun h => hH.eigenvectorBasis.orthonormal.ne_zero i
    ((WithLp.ofLp_eq_zero 2).mp h)
  have h := hH.mulVec_eigenvectorBasis i
  rw [← hy, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
    ← Complex.coe_smul, ← sub_smul, ← ofReal_sub] at h
  have := hbound _ y hy0 h.symm
  have h2 : transferScale N K₁
      * Real.exp ((∑ k, onsagerEnergy K₁ K₂ (antiMomentum N k)) / 2)
        = onsagerEigenvalue N K₁ K₂ := by rw [onsagerEigenvalue]
  simp only [Pi.zero_apply]
  linarith

/-- **All eigenvalues of the transfer matrix are at most `λ`.** The largest one has a
nonnegative eigenvector (Perron), which is even, so that `W` applies. -/
theorem le_onsagerEigenvalue_of_eigenvector (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) {ν : ℝ}
    {φ : Finset (Fin N) → ℂ} (hφ : φ ≠ 0) (h : transferMatrix N K₁ K₂ *ᵥ φ = (ν : ℂ) • φ) :
    ν ≤ onsagerEigenvalue N K₁ K₂ := by
  set V := transferMatrix N K₁ K₂ with hV
  set bound := onsagerEigenvalue N K₁ K₂ with hbound
  -- the even vector `ψ = |φ| + |φ ∘ reversal|`
  set ψ : Finset (Fin N) → ℝ := fun T => ‖φ T‖ + ‖φ Tᶜ‖ with hψ
  have hψ0 : ∀ T, 0 ≤ ψ T := fun T => add_nonneg (norm_nonneg _) (norm_nonneg _)
  set w : Finset (Fin N) → Finset (Fin N) → ℝ :=
    fun T U => rowWeight K₂ T * bondWeight K₁ T U * rowWeight K₂ U with hw
  have hw0 : ∀ T U, 0 ≤ w T U := fun T U => by
    simp only [hw, rowWeight, bondWeight]
    positivity
  have hwc : ∀ T U, w Tᶜ U = w T Uᶜ := fun T U => by
    have hb : bondWeight K₁ Tᶜ U = bondWeight K₁ T Uᶜ := by
      simp only [bondWeight, rowSpin_compl, neg_mul, mul_neg]
    simp only [hw, rowWeight_compl, hb]
  -- `V ψ ≥ ν ψ` entry by entry
  have hφle : ∀ T, ν * ‖φ T‖ ≤ ∑ U, w T U * ‖φ U‖ := by
    intro T
    have hT := congrFun h T
    rw [Pi.smul_apply, smul_eq_mul] at hT
    calc ν * ‖φ T‖ ≤ ‖(ν : ℂ) * φ T‖ := by
          rw [norm_mul, norm_real]
          exact mul_le_mul_of_nonneg_right (le_abs_self ν) (norm_nonneg _)
      _ = ‖∑ U, (w T U : ℂ) * φ U‖ := by
          rw [← hT]
          simp only [mulVec, dotProduct, hV, hw, transferMatrix, of_apply]
      _ ≤ ∑ U, ‖(w T U : ℂ) * φ U‖ := norm_sum_le _ _
      _ = ∑ U, w T U * ‖φ U‖ := sum_congr rfl fun U _ => by
          rw [norm_mul, norm_real, Real.norm_of_nonneg (hw0 T U)]
  have hψle : ∀ T, ν * ψ T ≤ ∑ U, w T U * ψ U := by
    intro T
    have hc : ∑ U, w Tᶜ U * ‖φ U‖ = ∑ U, w T U * ‖φ Uᶜ‖ :=
      Fintype.sum_bijective compl compl_bijective _ _ fun U => by rw [hwc, compl_compl]
    have h2 := hφle Tᶜ
    rw [hc] at h2
    calc ν * ψ T = ν * ‖φ T‖ + ν * ‖φ Tᶜ‖ := mul_add _ _ _
      _ ≤ (∑ U, w T U * ‖φ U‖) + ∑ U, w T U * ‖φ Uᶜ‖ := add_le_add (hφle T) h2
      _ = ∑ U, w T U * ψ U := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun U _ => (mul_add _ _ _).symm
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin N) → ℂ, g = fun T => (ψ T : ℂ) := ⟨_, rfl⟩
  have hginv : ∀ T, g Tᶜ = g T := fun T => by simp only [hg, hψ, compl_compl, add_comm]
  set x := charMatrix N *ᵥ g with hx
  -- the quadratic forms of `W` at `H g` and of `V` at `g`
  have hHH : ∀ y, star x ⬝ᵥ (charMatrix N *ᵥ y) = 2 ^ N * (star g ⬝ᵥ y) := fun y => by
    rw [hx, star_mulVec, conjTranspose_charMatrix, ← dotProduct_mulVec, mulVec_mulVec,
      charMatrix_mul_self, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hform := (posSemidef_onsagerEigenvalue_sub_fockTransfer (N := N) hK₁ hK₂
    ).dotProduct_mulVec_nonneg x
  have hWx : fockTransfer N K₁ K₂ *ᵥ x = charMatrix N *ᵥ (V *ᵥ g) :=
    fockTransfer_mulVec_charMatrix hK₁ K₂ hginv
  have hxx : star x ⬝ᵥ x = 2 ^ N * (star g ⬝ᵥ g) := hHH g
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hWx, hxx, hHH,
    ← hbound] at hform
  have hgg : star g ⬝ᵥ g = ((∑ T, ψ T ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_sum]
    exact sum_congr rfl fun T _ => by
      rw [Pi.star_apply, hg, Complex.star_def, conj_ofReal, ofReal_pow, sq]
  have hgVg : star g ⬝ᵥ (V *ᵥ g) = ((∑ T, ψ T * ∑ U, w T U * ψ U : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine sum_congr rfl fun T _ => ?_
    have hVg : (V *ᵥ g) T = ∑ U, ((w T U * ψ U : ℝ) : ℂ) := by
      simp only [mulVec, dotProduct]
      refine sum_congr rfl fun U _ => ?_
      rw [hV, hg, transferMatrix, of_apply, ofReal_mul (w T U)]
    rw [Pi.star_apply, hVg, hg, Complex.star_def, conj_ofReal, ofReal_mul, ofReal_sum]
  rw [hgg, hgVg, smul_eq_mul] at hform
  have hreal : 0 ≤ bound * (2 ^ N * ∑ T, ψ T ^ 2)
      - 2 ^ N * ∑ T, ψ T * ∑ U, w T U * ψ U := by exact_mod_cast hform
  have hnorm : 0 < ∑ T, ψ T ^ 2 := by
    obtain ⟨T, hT⟩ := Function.ne_iff.mp hφ
    have hpos : 0 < ψ T := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hT) (norm_nonneg _)
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨T, mem_univ T, pow_pos hpos 2⟩
  have hlow : ν * ∑ T, ψ T ^ 2 ≤ ∑ T, ψ T * ∑ U, w T U * ψ U := by
    rw [mul_sum]
    refine sum_le_sum fun T _ => ?_
    calc ν * ψ T ^ 2 = ψ T * (ν * ψ T) := by ring
      _ ≤ ψ T * ∑ U, w T U * ψ U := mul_le_mul_of_nonneg_left (hψle T) (hψ0 T)
  refine le_of_mul_le_mul_right (hlow.trans ?_) hnorm
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 ^ N by positivity)
  linarith

/-- **The transfer matrix has an eigenvalue close to `λ`.** -/
theorem exists_eigenvector_transferMatrix (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    ∃ (g : Finset (Fin N) → ℂ) (ν : ℝ), g ≠ 0 ∧ transferMatrix N K₁ K₂ *ᵥ g = (ν : ℂ) • g
      ∧ onsagerEigenvalue N K₁ K₂ * Real.exp (-(2 * dualCoupling K₁ + 2 * K₂)) ≤ ν := by
  obtain ⟨a, haa, haa', hVa, haP⟩ := exists_fermionModes (N := N) hK₁ hK₂
  have hP : (parity N).IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun S => ?_)
    simp
  obtain ⟨φ, ν, hφ0, hPφ, hVφ, hν⟩ := exists_even_eigenvector_of_ladder
    (posDef_fockTransfer (N := N) hK₁ K₂)
    (fun k => onsagerEnergy_pos hK₁ hK₂ (cos_antiMomentum_ne_one k)) haa haa' hVa
    card_finset_fin (transferScale_pos hK₁) (det_fockTransfer K₁ K₂) hP (parity_mul_self N)
    (commute_parity_fockTransfer K₁ K₂).eq haP (0 : Fin N)
  -- an even state is `H g` with `g` invariant under spin reversal
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin N) → ℂ, g = (2 ^ N : ℂ)⁻¹ • (charMatrix N *ᵥ φ) :=
    ⟨_, rfl⟩
  have hHg : charMatrix N *ᵥ g = φ := by
    rw [hg, mulVec_smul, mulVec_mulVec, charMatrix_mul_self, smul_mulVec, one_mulVec, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  have hginv : ∀ T, g Tᶜ = g T := by
    intro T
    have h : (charMatrix N *ᵥ φ) Tᶜ = (charMatrix N *ᵥ φ) T := by
      rw [charMatrix_mulVec_apply, charMatrix_mulVec_apply]
      refine sum_congr rfl fun S _ => ?_
      have hS : (-1 : ℂ) ^ S.card * φ S = φ S := by
        have h := congrFun hPφ S
        rwa [parity_mulVec] at h
      rw [rowChar_comm, rowChar_compl, rowChar_comm T S]
      push_cast
      linear_combination (rowChar S T : ℂ) * hS
    simp only [hg, Pi.smul_apply, h]
  refine ⟨g, ν, fun h => hφ0 (by rw [← hHg, h, mulVec_zero]), ?_, ?_⟩
  · refine charMatrix_mulVec_injective N ?_
    dsimp only
    rw [← fockTransfer_mulVec_charMatrix hK₁ K₂ hginv, mulVec_smul, hHg, hVφ]
  · refine le_trans ?_ hν
    rw [onsagerEigenvalue, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (transferScale_pos hK₁).le
    have := onsagerEnergy_le hK₁ hK₂ (antiMomentum N 0)
    linarith

/-- `(λ e^(-2K₁* - 2K₂))^M ≤ Z(M, N)`. -/
theorem pow_le_torusPartitionFunction (M : ℕ) [NeZero M] (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    (onsagerEigenvalue N K₁ K₂ * Real.exp (-(2 * dualCoupling K₁ + 2 * K₂))) ^ M
      ≤ torusPartitionFunction M N K₁ K₂ := by
  obtain ⟨g, ν, hg0, hg, hν⟩ := exists_eigenvector_transferMatrix (N := N) hK₁ hK₂
  refine le_trans (pow_le_pow_left₀ ?_ hν M)
    (le_torusPartitionFunction_of_eigenvector M hK₁ hg0 hg)
  exact mul_nonneg (onsagerEigenvalue_pos hK₁).le (Real.exp_pos _).le

/-- `Z(M, N) ≤ 2^N λ^M`. -/
theorem torusPartitionFunction_le_pow (M : ℕ) [NeZero M] (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    torusPartitionFunction M N K₁ K₂ ≤ 2 ^ N * onsagerEigenvalue N K₁ K₂ ^ M :=
  torusPartitionFunction_le M hK₁ fun _ _ hφ h =>
    le_onsagerEigenvalue_of_eigenvector hK₁ hK₂ hφ h

end PhysicsMath.StatisticalMechanics.IsingModel
