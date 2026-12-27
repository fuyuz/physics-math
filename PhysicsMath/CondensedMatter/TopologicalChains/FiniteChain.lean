module

public import Mathlib.Analysis.Matrix.Spectrum
public import PhysicsMath.Mathematics.ApproximateEigenvector
public import PhysicsMath.CondensedMatter.TopologicalChains.Chiral

/-!
# The finite open Su–Schrieffer–Heeger chain

A chain of `N` cells with open ends. The sites are `Sum.inl i` (site `A` of cell `i`) and
`Sum.inr i` (site `B`). The hopping amplitudes `v i` (inside the cell `i`) and `w i` (from the cell
`i` to the cell `i + 1`) may be complex and may depend on the cell. The Hamiltonian is the matrix
`[[0, Tᴴ], [T, 0]]`.

## Physical assumptions
Non-interacting electrons, one orbital per site, nearest-neighbour hopping: the Hamiltonian is an
input that describes the system.

## Main definitions
- `chainBlock v w N`: the block `T` from the sites `A` to the sites `B`
- `chainHamiltonian v w N`: the Hamiltonian
- `staggerMatrix N`: the chiral symmetry, `1` on `A` and `-1` on `B`

## Main results
- `isHermitian_chainHamiltonian`, `isChiralSymmetry_chainHamiltonian`,
  `spectrum_neg_chainHamiltonian`
- `exists_eigenvalue_abs_le`: in the uniform chain there is an energy `E` with
  `|E| ≤ ‖w‖ ‖v / w‖^N`, exponentially small in `N` when `‖v‖ < ‖w‖`
- `det_chainBlock`, `eq_zero_of_chainHamiltonian_mulVec_eq_zero`: for `v ≠ 0` no energy of a finite
  chain is exactly zero
- `exists_two_zeroModes`: for `v = 0` there are two exact zero modes, at the two ends

## References
- J. K. Asbóth, L. Oroszlány, A. Pályi, *A Short Course on Topological Insulators*, Ch. 1
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TopologicalChains

open Matrix
open scoped Pointwise ComplexConjugate

variable (v w : ℕ → ℂ) (N : ℕ)

/-- The block `T` of the Hamiltonian, from the sites `A` to the sites `B`: `conj (v i)` on the
diagonal and `conj (w i)` just above it. -/
noncomputable def chainBlock : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if j = i then conj (v i) else if (j : ℕ) = i + 1 then conj (w i) else 0

/-- The **Hamiltonian** of the open chain of `N` cells. -/
noncomputable def chainHamiltonian : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  fromBlocks 0 (chainBlock v w N)ᴴ (chainBlock v w N) 0

/-- The sublattice sign `Γ` of the finite chain. -/
def staggerMatrix : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  fromBlocks 1 0 0 (-1)

/-- The Hamiltonian is Hermitian. -/
theorem isHermitian_chainHamiltonian : (chainHamiltonian v w N).IsHermitian :=
  isHermitian_zero.fromBlocks (conjTranspose_conjTranspose _) isHermitian_zero

/-- The finite chain has the chiral symmetry `Γ H Γ = -H`. -/
theorem isChiralSymmetry_chainHamiltonian :
    IsChiralSymmetry (staggerMatrix N) (chainHamiltonian v w N) where
  mul_self := by
    simp [staggerMatrix, fromBlocks_multiply]
  conj_eq_neg := by
    simp [staggerMatrix, chainHamiltonian, fromBlocks_multiply, fromBlocks_neg]

/-- **The spectrum of the finite chain is symmetric about zero.** -/
theorem spectrum_neg_chainHamiltonian :
    -spectrum ℂ (chainHamiltonian v w N) = spectrum ℂ (chainHamiltonian v w N) :=
  (isChiralSymmetry_chainHamiltonian v w N).spectrum_neg

/-- The action of the Hamiltonian on the amplitudes `a` on `A` and `b` on `B`. -/
theorem chainHamiltonian_mulVec (a b : Fin N → ℂ) :
    chainHamiltonian v w N *ᵥ Sum.elim a b
      = Sum.elim ((chainBlock v w N)ᴴ *ᵥ b) (chainBlock v w N *ᵥ a) := by
  simp [chainHamiltonian, fromBlocks_mulVec]

/-- `(T a) i = conj (v i) a i + conj (w i) a (i + 1)`, the last term being absent at the end. -/
theorem chainBlock_mulVec (a : Fin N → ℂ) (i : Fin N) :
    (chainBlock v w N *ᵥ a) i
      = conj (v i) * a i + if h : (i : ℕ) + 1 < N then conj (w i) * a ⟨i + 1, h⟩ else 0 := by
  have hsplit : ∀ j : Fin N, chainBlock v w N i j * a j
      = (if j = i then conj (v i) * a j else 0)
        + if (j : ℕ) = i + 1 then conj (w i) * a j else 0 := by
    intro j
    simp only [chainBlock, of_apply]
    by_cases h : j = i
    · subst h
      simp
    · by_cases h' : (j : ℕ) = i + 1 <;> simp [h, h']
  simp only [mulVec, dotProduct, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i + 1, h⟩ : Fin N)]
    · simp
    · exact fun j _ hj => ite_eq_right fun hj' => hj (Fin.ext hj')
    · simp
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => h (by rw [← hj]; exact j.isLt)

/-- The block `T` is triangular: its determinant is the product of the hoppings inside the
cells. -/
theorem det_chainBlock : (chainBlock v w N).det = ∏ i : Fin N, conj (v i) := by
  rw [det_of_isUpperTriangular]
  · simp [chainBlock]
  · intro i j hij
    have h1 : (j : ℕ) < i := hij
    have h2 : j ≠ i := Fin.ne_of_val_ne h1.ne
    have h3 : (j : ℕ) ≠ i + 1 := by omega
    simp [chainBlock, h2, h3]

/-- **A finite chain with `v i ≠ 0` has no exact zero mode**: the edge states of the two ends
hybridize. -/
theorem eq_zero_of_chainHamiltonian_mulVec_eq_zero (hv : ∀ i < N, v i ≠ 0)
    (ψ : Fin N ⊕ Fin N → ℂ) (h : chainHamiltonian v w N *ᵥ ψ = 0) : ψ = 0 := by
  have hdet : (chainBlock v w N).det ≠ 0 := by
    rw [det_chainBlock, Finset.prod_ne_zero_iff]
    exact fun i _ => (map_ne_zero _).mpr (hv i i.isLt)
  have hψ : ψ = Sum.elim (ψ ∘ Sum.inl) (ψ ∘ Sum.inr) := (Sum.elim_comp_inl_inr ψ).symm
  rw [hψ, chainHamiltonian_mulVec] at h
  have h1 : (chainBlock v w N)ᴴ *ᵥ (ψ ∘ Sum.inr) = 0 := funext fun i => congrFun h (Sum.inl i)
  have h2 : chainBlock v w N *ᵥ (ψ ∘ Sum.inl) = 0 := funext fun i => congrFun h (Sum.inr i)
  have h3 : ψ ∘ Sum.inr = 0 :=
    eq_zero_of_mulVec_eq_zero (by rwa [det_conjTranspose, Ne, star_eq_zero]) h1
  have h4 : ψ ∘ Sum.inl = 0 := eq_zero_of_mulVec_eq_zero hdet h2
  rw [hψ, h3, h4]
  exact Sum.elim_zero_zero

/-- **The finite chain has an exponentially small energy**: for constant hoppings `v`, `w ≠ 0` and
`N ≥ 1` cells there is an energy `E` with `|E| ≤ ‖w‖ ‖v / w‖^N`. In the phase `‖v‖ < ‖w‖` the
right-hand side decays exponentially in the length of the chain. -/
theorem exists_eigenvalue_abs_le {v w : ℂ} (hw : w ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∃ E : ℝ, |E| ≤ ‖w‖ * ‖v / w‖ ^ N ∧
      ∃ ψ ≠ 0, chainHamiltonian (fun _ => v) (fun _ => w) N *ᵥ ψ = (E : ℂ) • ψ := by
  set r : ℂ := -(conj v / conj w) with hr
  set a : Fin N → ℂ := fun i => r ^ (i : ℕ) with ha
  have hw' : conj w ≠ 0 := (map_ne_zero _).mpr hw
  let last : Fin N := ⟨N - 1, by omega⟩
  have hTa : chainBlock (fun _ => v) (fun _ => w) N *ᵥ a
      = Pi.single last (conj v * r ^ (N - 1)) := by
    funext i
    rw [chainBlock_mulVec]
    split_ifs with h
    · have hi : i ≠ last := Fin.ne_of_val_ne (by change (i : ℕ) ≠ N - 1; omega)
      have hwr : conj w * r = -conj v := by
        rw [hr]
        field_simp
      rw [Pi.single_eq_of_ne hi]
      simp only [ha, pow_succ']
      rw [← mul_assoc (conj w), hwr]
      ring
    · have hi : i = last := Fin.ext (by change (i : ℕ) = N - 1; omega)
      rw [hi, Pi.single_eq_same, add_zero]
  set H := chainHamiltonian (fun _ => v) (fun _ => w) N with hH
  set ψ : EuclideanSpace ℂ (Fin N ⊕ Fin N) := WithLp.toLp 2 (Sum.elim a 0) with hψ
  have hψ1 : 1 ≤ ‖ψ‖ := by
    have := PiLp.norm_apply_le ψ (Sum.inl ⟨0, hN⟩)
    simpa [hψ, ha] using this
  have hψ0 : ψ ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hψ1)
  have hHψ : toEuclideanLin H ψ
      = EuclideanSpace.single (Sum.inr last) (conj v * r ^ (N - 1)) := by
    have h : H *ᵥ Sum.elim a 0 = Pi.single (Sum.inr last) (conj v * r ^ (N - 1)) := by
      rw [hH, chainHamiltonian_mulVec, hTa, mulVec_zero]
      funext x
      rcases x with i | i
      · simp
      · rw [Sum.elim_inr]
        by_cases hi : i = last
        · rw [hi, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (by simpa using hi)]
    rw [toLpLin_apply]
    exact congrArg (WithLp.toLp 2) h
  have hbound : ‖toEuclideanLin H ψ‖ ≤ ‖w‖ * ‖v / w‖ ^ N * ‖ψ‖ := by
    have hnorm : ‖conj v * r ^ (N - 1)‖ = ‖w‖ * ‖v / w‖ ^ N := by
      have hN' : N = N - 1 + 1 := by omega
      conv_rhs => rw [hN', pow_succ']
      rw [hr, norm_mul, norm_pow, norm_neg, norm_div, norm_div, RCLike.norm_conj,
        RCLike.norm_conj, ← mul_assoc, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
    rw [hHψ, PiLp.norm_single, hnorm]
    exact le_mul_of_one_le_right (by positivity) hψ1
  have hsymm : (toEuclideanLin H).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_chainHamiltonian _ _ _)
  obtain ⟨E, hE, hEle⟩ :=
    PhysicsMath.Mathematics.exists_hasEigenvalue_abs_le hsymm hψ0 hbound
  obtain ⟨φ, hφ⟩ := hE.exists_hasEigenvector
  refine ⟨E, hEle, WithLp.ofLp φ, fun h => hφ.2 (WithLp.ofLp_injective 2 h), ?_⟩
  have := congrArg WithLp.ofLp hφ.apply_eq_smul
  rwa [toLpLin_apply] at this

/-- **For `v = 0` there are two exact zero modes**, one on the site `A` of the first cell and one
on the site `B` of the last cell. -/
theorem exists_two_zeroModes (w : ℕ → ℂ) {N : ℕ} (hN : 0 < N) :
    chainHamiltonian 0 w N *ᵥ Pi.single (Sum.inl ⟨0, hN⟩) 1 = 0 ∧
      chainHamiltonian 0 w N *ᵥ Pi.single (Sum.inr ⟨N - 1, by omega⟩) 1 = 0 := by
  constructor
  · ext x
    rw [mulVec_single_one]
    rcases x with i | i
    · rfl
    · simp [chainHamiltonian, chainBlock]
  · ext x
    rw [mulVec_single_one]
    rcases x with i | i
    · have h : (i : ℕ) ≠ N - 1 + 1 := by omega
      simp [chainHamiltonian, chainBlock, h]
    · rfl

end PhysicsMath.CondensedMatter.TopologicalChains
