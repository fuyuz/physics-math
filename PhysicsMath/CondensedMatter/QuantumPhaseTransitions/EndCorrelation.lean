module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.Fermions
public import PhysicsMath.Mathematics.BidiagonalLimit

/-!
# The correlation between the two ends of the open chain

In the ground state of the open chain of `N` spins with `h > 0` the correlation `⟨σᶻ_1 σᶻ_N⟩` of
the first and the last spin equals the corner element of the orthogonal polar factor of the
bidiagonal matrix of the fermion modes. For `J > 0` it is positive and tends to
`max (1 - (h/J)²) 0`: the chain has long-range order for `h < J` and none between its ends for
`h ≥ J`.

## Physical assumptions
Those of `Chain`.

## Main results
- `openChain_endCorrelation`: `⟨σᶻ_1 σᶻ_N⟩ = polarCorner h J N`
- `openChain_endCorrelation_pos`, `tendsto_openChain_endCorrelation`

## Not covered
The bulk order parameter and the boundary magnetization as limits of expectation values in a
field that breaks the symmetry.

## References
- E. Lieb, T. Schultz, D. Mattis, *Two soluble models of an antiferromagnetic chain*, Ann. Phys.
  **16**, 407 (1961)
- P. Pfeuty, *The one-dimensional Ising model with a transverse field*, Ann. Phys. **57**, 79 (1970)
- I. Peschel, *Surface magnetization in inhomogeneous two-dimensional Ising systems*, Phys. Rev. B
  **30**, 6783 (1984)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Complex Filter PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel
open scoped Topology

/-- A real linear part of a complex eigenvector, such as its real or imaginary part, is a real
eigenvector. -/
theorem chainHamiltonian_mulVec_comp_linearMap {N : ℕ} [NeZero N] {J h : Fin N → ℝ} {E : ℝ}
    {g : Finset (Fin N) → ℂ}
    (hg : (chainHamiltonian J h).map Complex.ofRealHom *ᵥ g = (E : ℂ) • g) (f : ℂ →ₗ[ℝ] ℝ) :
    chainHamiltonian J h *ᵥ (fun T => f (g T)) = E • fun T => f (g T) := by
  funext T
  have h1 := congrFun hg T
  have h2 : ((chainHamiltonian J h).map Complex.ofRealHom *ᵥ g) T
      = ∑ U, chainHamiltonian J h T U • g U := by
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.real_smul, ofRealHom_eq_coe]
  have h3 : (E : ℂ) * g T = E • g T := Complex.real_smul.symm
  rw [h2, Pi.smul_apply, smul_eq_mul, h3] at h1
  have h4 := congrArg f h1
  simp only [map_sum, map_smul, smul_eq_mul] at h4
  exact h4

/-- A complex eigenvector of the Hamiltonian cannot lie below the ground-state energy. -/
theorem eq_zero_of_lt_chainGroundEnergy {N : ℕ} [NeZero N] {J h : Fin N → ℝ} {E : ℝ}
    {g : Finset (Fin N) → ℂ} (hE : E < chainGroundEnergy J h)
    (hg : (chainHamiltonian J h).map Complex.ofRealHom *ᵥ g = (E : ℂ) • g) : g = 0 := by
  have key : ∀ f : ℂ →ₗ[ℝ] ℝ, (fun T => f (g T)) = 0 := by
    intro f
    by_contra h0
    exact hE.not_ge (lowestEigenvalue_le_of_mulVec isSymm_chainHamiltonian h0
      (chainHamiltonian_mulVec_comp_linearMap hg f))
  funext T
  exact Complex.ext (congrFun (key Complex.reLm) T) (congrFun (key Complex.imLm) T)

variable {n : ℕ} {h J : ℝ}

private theorem bidiagonal_mulVec (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (bidiagonal h J (n + 1) *ᵥ v) j = h * v j - openCouplings J j * v (j + 1) := by
  simp only [mulVec, dotProduct, bidiagonal, of_apply, sub_mul, sum_sub_distrib, ite_mul,
    zero_mul, sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  unfold openCouplings
  by_cases hj : j = Fin.last n
  · rw [ite_eq_left (by rw [hj, Fin.last_add_one]), zero_mul]
    refine sum_eq_zero fun k _ => ite_eq_right ?_
    rw [hj, Fin.val_last]
    exact k.isLt.ne
  · have h1 : ((j + 1 : Fin (n + 1)) : ℕ) = j + 1 :=
      Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hj)
    have h2 : j + 1 ≠ 0 := fun e => by
      rw [e, Fin.val_zero] at h1
      omega
    rw [ite_eq_right h2]
    simp only [← h1, Fin.val_inj, sum_ite_eq', Finset.mem_univ, ite_true]

private theorem transpose_bidiagonal_mulVec (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ((bidiagonal h J (n + 1))ᵀ *ᵥ u) j = h * u j - openCouplings J (j - 1) * u (j - 1) := by
  simp only [mulVec, dotProduct, transpose_apply, bidiagonal, of_apply, sub_mul,
    sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  unfold openCouplings
  rw [sub_add_cancel]
  by_cases hj : j = 0
  · rw [ite_eq_left hj, zero_mul]
    refine sum_eq_zero fun k _ => ite_eq_right ?_
    rw [hj, Fin.val_zero]
    omega
  · have h1 : ((j - 1 : Fin (n + 1)) : ℕ) = j - 1 := Fin.val_sub_one_of_ne_zero hj
    have h2 : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
    have h3 : ∀ k : Fin (n + 1), (j : ℕ) = k + 1 ↔ k = j - 1 := fun k => by
      rw [Fin.ext_iff, h1]
      omega
    simp only [ite_eq_right hj, h3, sum_ite_eq', Finset.mem_univ, ite_true]

/-- The ground state of the open chain is annihilated by all the modes: each of them would lower
the energy. -/
private theorem majoranaLin_mode_mulVec_eq_zero {φ : Finset (Fin (n + 1)) → ℝ}
    (hφ : IsChainGroundState (openCouplings J) (fun _ => h) φ)
    {u v : Fin (n + 1) → Fin (n + 1) → ℝ} {l : Fin (n + 1) → ℝ} (hl : ∀ a, 0 < l a)
    (hMv : ∀ a, bidiagonal h J (n + 1) *ᵥ v a = l a • u a)
    (hMu : ∀ a, (bidiagonal h J (n + 1))ᵀ *ᵥ u a = l a • v a) (a : Fin (n + 1)) :
    majoranaLin majorana (Sum.elim (fun j => (v a j : ℂ)) (fun j => I * u a j))
      *ᵥ (charMatrix (n + 1) *ᵥ fun T => (φ T : ℂ)) = 0 := by
  set E := chainGroundEnergy (openCouplings (N := n + 1) J) (fun _ => h) with hE
  set g : Finset (Fin (n + 1)) → ℂ := fun T => (φ T : ℂ) with hg
  set W := charMatrix (n + 1) with hW
  set ψ := W *ᵥ g with hψ
  set H := fockHamiltonian (openCouplings (N := n + 1) J) (fun _ => h) 1 with hH
  have hopen : ∀ j : Fin (n + 1), j + 1 = 0 → openCouplings J j = 0 := fun j hj => ite_eq_left hj
  have hgE : (chainHamiltonian (openCouplings J) (fun _ => h)).map Complex.ofRealHom *ᵥ g
      = (E : ℂ) • g := by
    funext T
    have h1 := (RingHom.map_mulVec Complex.ofRealHom
      (chainHamiltonian (openCouplings J) (fun _ => h)) φ T).symm
    rw [hφ.eigen, Pi.smul_apply, smul_eq_mul, map_mul] at h1
    exact h1
  have hHψ : H *ᵥ ψ = (E : ℂ) • ψ := by
    rw [hH, hψ, hW, fockHamiltonian_mulVec_charMatrix_of_open hopen, hgE, mulVec_smul]
  -- the ground state is annihilated by all the modes
  set x : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1) → ℂ :=
    fun a => Sum.elim (fun j => (v a j : ℂ)) (fun j => I * u a j) with hx
  have hmode : ∀ a, modeMap (openCouplings J) (fun _ => h) 1 (x a)
      = (-(2 * l a) : ℂ) • x a := by
    intro a
    have hsign : ∀ j : Fin (n + 1), (openCouplings J j : ℂ) * closingSign 1 j
        = openCouplings J j := by
      intro j
      unfold openCouplings closingSign
      split_ifs <;> simp
    funext y
    rcases y with j | j
    · have h1 := congrFun (hMu a) j
      rw [transpose_bidiagonal_mulVec, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := congrArg Complex.ofReal h1
      push_cast at h2
      simp only [modeMap, hx, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hsign]
      linear_combination -2 * h2
        + (2 * (h * u a j - openCouplings J (j - 1) * u a (j - 1))) * I_mul_I
    · have h1 := congrFun (hMv a) j
      rw [bidiagonal_mulVec, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := congrArg Complex.ofReal h1
      push_cast at h2
      simp only [modeMap, hx, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hsign]
      linear_combination (-2 * I) * h2
  set χ := majoranaLin majorana (x a) *ᵥ ψ with hχ
  have hHχ : H *ᵥ χ = ((E - 2 * l a : ℝ) : ℂ) • χ := by
    have hcomm := fockHamiltonian_commutator (J := openCouplings J) (h := fun _ => h) 1 (x a)
    rw [hmode, sub_eq_iff_eq_add, ← hH] at hcomm
    have hlin : majoranaLin (majorana (N := n + 1)) ((-(2 * l a) : ℂ) • x a)
        = (-(2 * l a) : ℂ) • majoranaLin majorana (x a) := by
      simp only [majoranaLin, Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum]
    rw [hχ, mulVec_mulVec, hcomm, hlin, add_mulVec, smul_mulVec, ← mulVec_mulVec, hHψ,
      mulVec_smul, ← add_smul]
    congr 1
    push_cast
    ring
  obtain ⟨f, hWf⟩ : ∃ f, W *ᵥ f = χ := by
    refine ⟨(2 ^ (n + 1) : ℂ)⁻¹ • (W *ᵥ χ), ?_⟩
    rw [mulVec_smul, mulVec_mulVec, hW, charMatrix_mul_self, smul_mulVec, one_mulVec,
      inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]
  have hf0 : f = 0 := by
    refine eq_zero_of_lt_chainGroundEnergy (J := openCouplings J) (h := fun _ => h)
      (E := E - 2 * l a) (by rw [← hE]; linarith [hl a]) (charMatrix_mulVec_injective (n + 1) ?_)
    dsimp only
    rw [← fockHamiltonian_mulVec_charMatrix_of_open hopen 1, mulVec_smul, ← hH, ← hW, hWf]
    exact hHχ
  rw [← hWf, hf0, mulVec_zero]

/-- Orthonormal vectors `u`: the relations `∑ v A + i ∑ u B = 0` give `B` in terms of `A`. -/
private theorem eq_I_smul_sum_of_modes {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℂ V] {u v : ι → ι → ℝ} (hcomp : ∀ i j, ∑ a, u a i * u a j = if i = j then 1 else 0)
    {A B : ι → V} (hlin : ∀ a, ∑ k, (v a k : ℂ) • A k + I • ∑ k, (u a k : ℂ) • B k = 0) (j : ι) :
    B j = I • ∑ k, ((∑ a, u a j * v a k : ℝ) : ℂ) • A k := by
  have h1 : ∑ a, (u a j : ℂ) • (∑ k, (v a k : ℂ) • A k + I • ∑ k, (u a k : ℂ) • B k) = 0 :=
    sum_eq_zero fun a _ => by rw [hlin, smul_zero]
  have h2 : ∑ a, (u a j : ℂ) • ∑ k, (v a k : ℂ) • A k
      = ∑ k, ((∑ a, u a j * v a k : ℝ) : ℂ) • A k := by
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_smul]
    push_cast
    rfl
  have h3 : ∑ a, (u a j : ℂ) • (I • ∑ k, (u a k : ℂ) • B k) = I • B j := by
    simp only [smul_comm _ I, ← smul_sum]
    congr 1
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    have h4 : ∀ k, ∑ a, ((u a j : ℂ) * u a k) • B k = if j = k then B k else 0 := by
      intro k
      have h5 : ∑ a, (u a j : ℂ) * u a k = if j = k then 1 else 0 := by
        have := congrArg Complex.ofReal (hcomp j k)
        push_cast [apply_ite Complex.ofReal] at this
        exact this
      rw [← sum_smul, h5, ite_smul, one_smul, zero_smul]
    simp only [h4, sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [smul_add, sum_add_distrib] at h1
  rw [h2, h3] at h1
  rw [eq_neg_of_add_eq_zero_left h1, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]

/-- The expectation value of the product of two of the Hermitian Majorana operators: only the
equal pairs have a real part. -/
private theorem re_star_dotProduct_majorana_inl (ψ : Finset (Fin (n + 1)) → ℂ) (i k : Fin (n + 1)) :
    (star ψ ⬝ᵥ (majorana (.inl i) *ᵥ (majorana (.inl k) *ᵥ ψ))).re
      = if i = k then (star ψ ⬝ᵥ ψ).re else 0 := by
  set A : Fin (n + 1) → Finset (Fin (n + 1)) → ℂ := fun k => majorana (.inl k) *ᵥ ψ with hA
  have hadj : ∀ a b : Fin (n + 1), star ψ ⬝ᵥ (majorana (.inl a) *ᵥ A b) = star (A a) ⬝ᵥ A b := by
    intro a b
    change _ = star (majorana (.inl a) *ᵥ ψ) ⬝ᵥ A b
    rw [dotProduct_mulVec]
    congr 1
    rw [star_mulVec (majorana (.inl a)), (isHermitian_majorana _).eq]
  have hsym : (star (A k) ⬝ᵥ A i).re = (star (A i) ⬝ᵥ A k).re := by
    have : star (star (A i) ⬝ᵥ A k) = star (A k) ⬝ᵥ A i := by
      rw [star_dotProduct, star_star]
    rw [← this, Complex.star_def, Complex.conj_re]
  have hac : star ψ ⬝ᵥ (majorana (.inl i) *ᵥ A k) + star ψ ⬝ᵥ (majorana (.inl k) *ᵥ A i)
      = if i = k then 2 * (star ψ ⬝ᵥ ψ) else 0 := by
    simp only [hA, mulVec_mulVec]
    rw [← dotProduct_add, ← add_mulVec, majorana_anticomm]
    simp only [Sum.inl.injEq]
    split_ifs
    · rw [show (2 : Matrix (Finset (Fin (n + 1))) (Finset (Fin (n + 1))) ℂ) = (2 : ℂ) • 1 by
        rw [two_smul, one_add_one_eq_two], smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    · rw [zero_mulVec, dotProduct_zero]
  rw [hadj, hadj] at hac
  have h1 := congrArg Complex.re hac
  rw [Complex.add_re, hsym, ← hadj] at h1
  split_ifs with hk
  · rw [ite_eq_left hk, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at h1
    linarith
  · rw [ite_eq_right hk, Complex.zero_re] at h1
    linarith

/-- The overlap of two real functions of the spins, carried over to the fermions. -/
private theorem re_star_charMatrix_mulVec (φ f : Finset (Fin (n + 1)) → ℝ) :
    (star (charMatrix (n + 1) *ᵥ fun T => (φ T : ℂ))
        ⬝ᵥ (charMatrix (n + 1) *ᵥ fun T => (f T : ℂ))).re = 2 ^ (n + 1) * ∑ T, φ T * f T := by
  set W := charMatrix (n + 1) with hW
  have hWh : Wᴴ = W := by
    ext S T
    rw [conjTranspose_apply, hW, charMatrix, of_apply, of_apply, Complex.star_def,
      Complex.conj_ofReal, rowChar_comm]
  have h2 : (2 ^ (n + 1) : ℂ) = ((2 ^ (n + 1) : ℝ) : ℂ) := by norm_num
  rw [star_mulVec, hWh, ← dotProduct_mulVec, mulVec_mulVec, hW, charMatrix_mul_self,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, h2, Complex.re_ofReal_mul,
    dotProduct, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.ofReal_re]

/-- **The end-to-end correlation of the open chain** is the corner element of the polar factor. -/
theorem openChain_endCorrelation (hh : 0 < h) {φ : Finset (Fin (n + 1)) → ℝ}
    (hφ : IsChainGroundState (openCouplings J) (fun _ => h) φ) :
    diagonalExpect φ (fun T => rowSpin T 0 * rowSpin T (Fin.last n))
      = polarCorner h J (n + 1) := by
  obtain ⟨u, v, l, hl, huu, -, hMv, hMu, hcomp, hcorner⟩ :=
    exists_singular_pairs_bidiagonal hh J n
  have heven : ∀ T, φ Tᶜ = φ T := IsChainGroundState.compl (fun _ => hh) hφ
  set g : Finset (Fin (n + 1)) → ℂ := fun T => (φ T : ℂ) with hg
  set W := charMatrix (n + 1) with hW
  set ψ := W *ᵥ g with hψ
  set x : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1) → ℂ :=
    fun a => Sum.elim (fun j => (v a j : ℂ)) (fun j => I * u a j) with hx
  -- the ground state is annihilated by all the modes
  have hann : ∀ a, majoranaLin majorana (x a) *ᵥ ψ = 0 := fun a =>
    majoranaLin_mode_mulVec_eq_zero hφ hl hMv hMu a
  set A : Fin (n + 1) → Finset (Fin (n + 1)) → ℂ := fun k => majorana (.inl k) *ᵥ ψ with hA
  set B : Fin (n + 1) → Finset (Fin (n + 1)) → ℂ := fun k => majorana (.inr k) *ᵥ ψ with hB
  set U : Fin (n + 1) → Fin (n + 1) → ℝ := fun j k => ∑ a, u a j * v a k with hU
  have hlin : ∀ a, ∑ k, (v a k : ℂ) • A k + I • ∑ k, (u a k : ℂ) • B k = 0 := by
    intro a
    rw [← hann a, majoranaLin, Fintype.sum_sum_type, add_mulVec, sum_mulVec, sum_mulVec,
      smul_sum]
    simp only [hx, Sum.elim_inl, Sum.elim_inr, smul_mulVec, mul_smul, hA, hB]
  have hBA : ∀ j, B j = I • ∑ k, (U j k : ℂ) • A k := eq_I_smul_sum_of_modes hcomp hlin
  -- the product of the two end spins is a product of two Majorana operators
  set P := pairTerm majorana (rowPairs (n + 1)) (closingSign 1) (Fin.last n) with hP
  have hPW : P *ᵥ ψ = W *ᵥ fun T => ((rowSpin T (Fin.last n) * rowSpin T 0 : ℝ) : ℂ) * g T := by
    have := pairTerm_closing_mulVec_charMatrix (N := n + 1) 1 (Fin.last n) (g := g) (fun T => by
      simp only [hg, heven]
      norm_num)
    rwa [Fin.last_add_one] at this
  have hPψ : P *ᵥ ψ = ∑ k, (U (Fin.last n) k : ℂ) • (majorana (.inl 0) *ᵥ A k) := by
    have hτ : closingSign 1 (Fin.last n) = -1 := by
      rw [closingSign, ite_eq_left (Fin.last_add_one n), pow_one]
    have he1 : rowPairs (n + 1) (.inl (Fin.last n)) = .inl 0 :=
      congrArg Sum.inl (Fin.last_add_one n)
    have he2 : rowPairs (n + 1) (.inr (Fin.last n)) = .inr (Fin.last n) := rfl
    rw [hP, pairTerm, hτ, he1, he2, smul_mulVec, ← mulVec_mulVec]
    change (I * ((-1 : ℝ) : ℂ)) • (majorana (.inl 0) *ᵥ B (Fin.last n)) = _
    rw [hBA, mulVec_smul, smul_smul, mulVec_sum]
    have : I * ((-1 : ℝ) : ℂ) * I = 1 := by
      push_cast
      linear_combination -I_mul_I
    rw [this, one_smul]
    exact sum_congr rfl fun k _ => mulVec_smul _ _ _
  have hre : ∀ k, (star ψ ⬝ᵥ (majorana (.inl 0) *ᵥ A k)).re
      = if 0 = k then (star ψ ⬝ᵥ ψ).re else 0 := re_star_dotProduct_majorana_inl ψ 0
  have hleft : (star ψ ⬝ᵥ (P *ᵥ ψ)).re = polarCorner h J (n + 1) * (star ψ ⬝ᵥ ψ).re := by
    rw [hPψ, dotProduct_sum, Complex.re_sum]
    simp only [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hre, mul_ite, mul_zero,
      sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hcorner]
  have hWW : ∀ f : Finset (Fin (n + 1)) → ℝ,
      (star ψ ⬝ᵥ (W *ᵥ fun T => (f T : ℂ))).re = 2 ^ (n + 1) * ∑ T, φ T * f T :=
    re_star_charMatrix_mulVec φ
  have hnum : (star ψ ⬝ᵥ (P *ᵥ ψ)).re
      = 2 ^ (n + 1) * ∑ T, rowSpin T 0 * rowSpin T (Fin.last n) * φ T ^ 2 := by
    rw [hPW]
    have : (fun T => ((rowSpin T (Fin.last n) * rowSpin T 0 : ℝ) : ℂ) * g T)
        = fun T => ((rowSpin T (Fin.last n) * rowSpin T 0 * φ T : ℝ) : ℂ) := by
      funext T
      rw [hg, ← Complex.ofReal_mul]
    rw [this, hWW]
    congr 1
    exact sum_congr rfl fun T _ => by ring
  have hden : (star ψ ⬝ᵥ ψ).re = 2 ^ (n + 1) * ∑ T, φ T ^ 2 := by
    conv_lhs => enter [1, 2]; rw [hψ]
    rw [hg, hWW]
    congr 1
    exact sum_congr rfl fun T _ => (sq _).symm
  have hpos := hφ.sum_sq_pos
  rw [hnum, hden, mul_left_comm] at hleft
  rw [diagonalExpect, div_eq_iff hpos.ne']
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hleft

/-- The two ends of an open chain are positively correlated. -/
theorem openChain_endCorrelation_pos (hh : 0 < h) (hJ : 0 < J) {φ : Finset (Fin (n + 1)) → ℝ}
    (hφ : IsChainGroundState (openCouplings J) (fun _ => h) φ) :
    0 < diagonalExpect φ (fun T => rowSpin T 0 * rowSpin T (Fin.last n)) := by
  rw [openChain_endCorrelation hh hφ]
  exact polarCorner_pos hh hJ (Nat.succ_ne_zero n)

/-- **Order between the ends of the open chain**: the correlation of the two end spins tends to
`max (1 - (h/J)²) 0`. -/
theorem tendsto_openChain_endCorrelation (hh : 0 < h) (hJ : 0 < J)
    (φ : (n : ℕ) → Finset (Fin (n + 1)) → ℝ)
    (hφ : ∀ n, IsChainGroundState (openCouplings J) (fun _ => h) (φ n)) :
    Tendsto (fun n => diagonalExpect (φ n) (fun T => rowSpin T 0 * rowSpin T (Fin.last n)))
      atTop (𝓝 (max (1 - (h / J) ^ 2) 0)) :=
  (tendsto_polarCorner hh hJ).congr fun n => (openChain_endCorrelation hh (hφ n)).symm

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
