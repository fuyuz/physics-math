module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# The lowest eigenvalue of a real symmetric matrix

The lowest eigenvalue of a finite real symmetric matrix, the variational principle, and two ways to
obtain the spectrum: from a complex eigenbasis with real eigenvalues. Pure mathematics; no physical
assumption is used.

## Main definitions
- `lowestEigenvalue M`

## Main results
- `isLeast_lowestEigenvalue`, `lowestEigenvalue_mul_dotProduct_le`: the variational principle
- `spectrum_eq_range_of_complex_basis`: the spectrum from a complex eigenbasis
- `abs_lowestEigenvalue_sub_le`: the lowest eigenvalue moves at most as much as the quadratic form
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- The smallest number in the spectrum of a real matrix. -/
noncomputable def lowestEigenvalue (M : Matrix ι ι ℝ) : ℝ := sInf (spectrum ℝ M)

theorem mem_spectrum_iff_exists_mulVec {E : ℝ} :
    E ∈ spectrum ℝ M ↔ ∃ v : ι → ℝ, v ≠ 0 ∧ M *ᵥ v = E • v := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using h), hv⟩

omit [Fintype ι] [DecidableEq ι] in
theorem isHermitian_of_isSymm (hM : M.IsSymm) : M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hM

variable [Nonempty ι]

/-- The lowest eigenvalue of a symmetric matrix is its smallest eigenvalue. -/
theorem isLeast_lowestEigenvalue (hM : M.IsSymm) :
    IsLeast (spectrum ℝ M) (lowestEigenvalue M) := by
  have h := (isHermitian_of_isSymm hM).spectrum_real_eq_range_eigenvalues
  have hfin : (spectrum ℝ M).Finite := h ▸ Set.finite_range _
  have hne : (spectrum ℝ M).Nonempty := h ▸ Set.range_nonempty _
  exact ⟨hne.csInf_mem hfin, fun x hx => csInf_le hfin.bddBelow hx⟩

theorem exists_eigenvector_lowestEigenvalue (hM : M.IsSymm) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ M *ᵥ v = lowestEigenvalue M • v :=
  mem_spectrum_iff_exists_mulVec.mp (isLeast_lowestEigenvalue hM).1

theorem lowestEigenvalue_le_of_mulVec (hM : M.IsSymm) {E : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (h : M *ᵥ v = E • v) : lowestEigenvalue M ≤ E :=
  (isLeast_lowestEigenvalue hM).2 (mem_spectrum_iff_exists_mulVec.mpr ⟨v, hv, h⟩)

/-- **The variational principle**: `E₀ ⟨v, v⟩ ≤ ⟨v, M v⟩`. -/
theorem lowestEigenvalue_mul_dotProduct_le (hM : M.IsSymm) (v : ι → ℝ) :
    lowestEigenvalue M * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  have hH := isHermitian_of_isSymm hM
  have hA : (M - algebraMap ℝ (Matrix ι ι ℝ) (lowestEigenvalue M)).IsHermitian := by
    refine hH.sub ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact isHermitian_one.smul (IsSelfAdjoint.all _)
  have hpos : (M - algebraMap ℝ (Matrix ι ι ℝ) (lowestEigenvalue M)).PosSemidef := by
    refine hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
    have h1 := hA.eigenvalues_mem_spectrum_real i
    have h2 : hA.eigenvalues i + lowestEigenvalue M ∈ spectrum ℝ M := by
      rw [spectrum.add_mem_iff, neg_add_eq_sub]
      exact h1
    have := (isLeast_lowestEigenvalue hM).2 h2
    exact (le_add_iff_nonneg_left _).mp this
  have h := hpos.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul] at h
  linarith

/-- If the quadratic forms of two symmetric matrices differ by at most `c`, so do their lowest
eigenvalues. -/
theorem abs_lowestEigenvalue_sub_le {M' : Matrix ι ι ℝ} (hM : M.IsSymm) (hM' : M'.IsSymm)
    {c : ℝ} (h : ∀ v : ι → ℝ, |v ⬝ᵥ (M *ᵥ v) - v ⬝ᵥ (M' *ᵥ v)| ≤ c * (v ⬝ᵥ v)) :
    |lowestEigenvalue M - lowestEigenvalue M'| ≤ c := by
  have key : ∀ A B : Matrix ι ι ℝ, A.IsSymm → B.IsSymm →
      (∀ v : ι → ℝ, v ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v)) →
      lowestEigenvalue B - lowestEigenvalue A ≤ c := by
    intro A B hA hB hAB
    obtain ⟨v, hv, hAv⟩ := exists_eigenvector_lowestEigenvalue hA
    have hpos : 0 < v ⬝ᵥ v := by
      have := dotProduct_star_self_pos_iff.mpr hv
      rwa [star_trivial] at this
    have h1 := lowestEigenvalue_mul_dotProduct_le hB v
    have h2 := hAB v
    rw [hAv, dotProduct_smul, smul_eq_mul] at h2
    have h3 : (lowestEigenvalue B - lowestEigenvalue A) * (v ⬝ᵥ v) ≤ c * (v ⬝ᵥ v) := by
      linarith
    exact le_of_mul_le_mul_right h3 hpos
  rw [abs_sub_le_iff]
  exact ⟨key M' M hM' hM fun v => (le_abs_self _).trans (h v),
    key M M' hM hM' fun v => (le_abs_self _).trans (abs_sub_comm (v ⬝ᵥ (M *ᵥ v)) _ ▸ h v)⟩

omit [Nonempty ι] in
/-- **The spectrum from a complex eigenbasis**: if the complex matrix of `M` has a basis of
eigenvectors with real eigenvalues, these are the eigenvalues of `M`. -/
theorem spectrum_eq_range_of_complex_basis {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℂ (ι → ℂ)) (l : κ → ℝ)
    (h : ∀ k, M.map Complex.ofReal *ᵥ b k = (l k : ℂ) • b k) :
    spectrum ℝ M = Set.range l := by
  have := Fintype.ofFinite κ
  ext E
  rw [mem_spectrum_iff_exists_mulVec]
  have hre : ∀ (w : ι → ℂ) i, ((M.map Complex.ofReal *ᵥ w) i).re
      = (M *ᵥ fun j => (w j).re) i := by
    intro w i
    simp [mulVec, dotProduct, Complex.re_sum]
  have him : ∀ (w : ι → ℂ) i, ((M.map Complex.ofReal *ᵥ w) i).im
      = (M *ᵥ fun j => (w j).im) i := by
    intro w i
    simp [mulVec, dotProduct, Complex.im_sum]
  constructor
  · rintro ⟨v, hv, hMv⟩
    set w : ι → ℂ := fun i => (v i : ℂ) with hw
    have hMw : M.map Complex.ofReal *ᵥ w = (E : ℂ) • w := by
      funext i
      have := congrArg (fun x : ℝ => (x : ℂ)) (congrFun hMv i)
      simpa [hw, mulVec, dotProduct] using this
    by_contra hE
    have hzero : ∀ k, b.repr w k = 0 := by
      intro k
      have h1 : M.map Complex.ofReal *ᵥ w = ∑ k, (b.repr w k * (l k : ℂ)) • b k := by
        conv_lhs => rw [← b.sum_repr w]
        rw [← Matrix.mulVecLin_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, Matrix.mulVecLin_apply, h, smul_smul]
      have h2 : (E : ℂ) • w = ∑ k, ((E : ℂ) * b.repr w k) • b k := by
        conv_lhs => rw [← b.sum_repr w]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
      have h3 : b.repr (M.map Complex.ofReal *ᵥ w) k = b.repr ((E : ℂ) • w) k := by rw [hMw]
      rw [h1, b.repr_sum_self] at h3
      rw [h2, b.repr_sum_self] at h3
      have h4 : b.repr w k * ((l k : ℂ) - E) = 0 := by linear_combination h3
      refine (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr fun h5 => ?_)
      exact hE ⟨k, Complex.ofReal_injective h5⟩
    have hw0 : w = 0 := by
      rw [← b.sum_repr w]
      exact Finset.sum_eq_zero fun k _ => by rw [hzero, zero_smul]
    exact hv (funext fun i => Complex.ofReal_eq_zero.mp (congrFun hw0 i))
  · rintro ⟨k, rfl⟩
    have h1 : (M *ᵥ fun j => (b k j).re) = l k • fun j => (b k j).re := by
      funext i
      rw [← hre, h]
      simp
    have h2 : (M *ᵥ fun j => (b k j).im) = l k • fun j => (b k j).im := by
      funext i
      rw [← him, h]
      simp
    by_cases h0 : (fun j => (b k j).re) = 0
    · refine ⟨_, fun h0' => b.ne_zero k (funext fun j => ?_), h2⟩
      exact Complex.ext (congrFun h0 j) (congrFun h0' j)
    · exact ⟨_, h0, h1⟩

end PhysicsMath.Mathematics
