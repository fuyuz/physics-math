module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import PhysicsMath.Mathematics.PosSemidefMatrix
public import PhysicsMath.Mathematics.PurityGap

/-!
# Unique ground states of finite systems

## Physical assumptions
None. A ground state is an eigenvector of the Hamiltonian matrix with the smallest eigenvalue.

## Main definitions
- `IsUniqueGroundState H E ψ`: `E` is the smallest eigenvalue of `H`, and `ψ` spans its
  eigenspace and is normalized

## Main results
- `IsUniqueGroundState.exists_level_le`: a state orthogonal to the ground state with the mean
  energy `c` shows that there is an energy level in `(E, c]`
- `isUniqueGroundState_iff_exists_gap`: for a Hermitian matrix, a ground state is unique exactly
  if there is a gap above it (`IsGroundStateWithGap`)
- `exists_isUniqueGroundState_of_forall_le`: a unique ground state from the eigenvectors with
  energies of at most `E`

## References
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
open PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.QuantumSpins

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ψ` is the **unique ground state** of the Hamiltonian matrix `H`, with the energy `E`. -/
structure IsUniqueGroundState (H : Matrix ι ι ℂ) (E : ℝ) (ψ : ι → ℂ) : Prop where
  /-- The state is normalized. -/
  normalized : star ψ ⬝ᵥ ψ = 1
  /-- The state has the energy `E`. -/
  eigen : H *ᵥ ψ = (E : ℂ) • ψ
  /-- No state has a smaller energy. -/
  lowest : (H - (E : ℂ) • 1).PosSemidef
  /-- Every state of energy `E` is a multiple of `ψ`. -/
  unique : ∀ v, H *ᵥ v = (E : ℂ) • v → ∃ c : ℂ, v = c • ψ

/-- **The variational bound of the gap**: a normalized state orthogonal to the unique ground state
with the mean energy at most `c` shows that there is an energy level above `E` and not above
`c`. -/
theorem IsUniqueGroundState.exists_level_le {H : Matrix ι ι ℂ} {E c : ℝ} {ψ φ : ι → ℂ}
    (hψ : IsUniqueGroundState H E ψ) (hH : H.IsHermitian) (hφ : star φ ⬝ᵥ φ = 1)
    (horth : star ψ ⬝ᵥ φ = 0) (hc : (star φ ⬝ᵥ (H *ᵥ φ)).re ≤ c) :
    ∃ E' : ℝ, E < E' ∧ E' ≤ c ∧ ∃ v : ι → ℂ, v ≠ 0 ∧ H *ᵥ v = (E' : ℂ) • v := by
  set v : ι → ι → ℂ := fun i => (hH.eigenvectorBasis i).ofLp with hv
  set a : ι → ℂ := fun i => star (v i) ⬝ᵥ φ with ha
  have hinner : ∀ x y : ι → ℂ, inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = star x ⬝ᵥ y :=
    fun x y => by rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hparseval : ∀ y : ι → ℂ, ∑ i, (star φ ⬝ᵥ v i) * (star (v i) ⬝ᵥ y) = star φ ⬝ᵥ y := by
    intro y
    have h := hH.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 φ) (WithLp.toLp 2 y)
    simpa only [← hinner, hv, WithLp.toLp_ofLp] using h
  have heig : ∀ i, H *ᵥ v i = (hH.eigenvalues i : ℂ) • v i := fun i => by
    rw [Complex.coe_smul]
    exact hH.mulVec_eigenvectorBasis i
  have hv0 : ∀ i, v i ≠ 0 := fun i h0 =>
    hH.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).1 h0)
  have hconj : ∀ i, star φ ⬝ᵥ v i = star (a i) := fun i => star_dotProduct _ _
  have hsum : ∑ i, ‖a i‖ ^ 2 = 1 := by
    have h := hparseval φ
    simp only [hconj, hφ] at h
    change ∑ i, star (a i) * a i = 1 at h
    simp only [Complex.star_def, Complex.conj_mul'] at h
    exact_mod_cast h
  have hmean : (star φ ⬝ᵥ (H *ᵥ φ)).re = ∑ i, hH.eigenvalues i * ‖a i‖ ^ 2 := by
    have h : ∀ i, star (v i) ⬝ᵥ (H *ᵥ φ) = (hH.eigenvalues i : ℂ) * a i := by
      intro i
      have h' : star (v i) ⬝ᵥ (H *ᵥ φ) = star (H *ᵥ v i) ⬝ᵥ φ := by
        rw [dotProduct_mulVec, star_mulVec, hH.eq]
      rw [h', heig, star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal,
        smul_eq_mul]
    rw [← hparseval, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hconj, h, mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlow : ∀ i, E ≤ hH.eigenvalues i := by
    intro i
    have h := (Complex.nonneg_iff.1 (hψ.lowest.dotProduct_mulVec_nonneg (v i))).1
    have h1 : star (v i) ⬝ᵥ v i = 1 := by
      rw [← hinner, hv, WithLp.toLp_ofLp, inner_self_eq_norm_sq_to_K,
        hH.eigenvectorBasis.orthonormal.1 i]
      simp
    rw [sub_mulVec, heig, smul_mulVec, one_mulVec, ← sub_smul, dotProduct_smul, h1,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h
    linarith
  -- the eigenvectors of energy `E` are orthogonal to `φ`
  have hground : ∀ i, hH.eigenvalues i = E → a i = 0 := by
    intro i hi
    obtain ⟨z, hz⟩ := hψ.unique (v i) (by rw [heig, hi])
    change star (v i) ⬝ᵥ φ = 0
    rw [hz, star_smul, smul_dotProduct, horth, smul_zero]
  by_contra hcon
  have hbig : ∀ i, a i ≠ 0 → c < hH.eigenvalues i := by
    intro i hi
    have hlt : E < hH.eigenvalues i := (hlow i).lt_of_ne fun h => hi (hground i h.symm)
    by_contra hle
    exact hcon ⟨_, hlt, not_lt.1 hle, v i, hv0 i, heig i⟩
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hsum
  have hstrict : ∑ j, c * ‖a j‖ ^ 2 < ∑ j, hH.eigenvalues j * ‖a j‖ ^ 2 := by
    refine sum_lt_sum (fun j _ => ?_)
      ⟨i, mem_univ _, mul_lt_mul_of_pos_right (hbig i hi) (pow_pos (norm_pos_iff.2 hi) 2)⟩
    rcases eq_or_ne (a j) 0 with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hbig j h).le (sq_nonneg _)
  rw [← mul_sum, hsum, mul_one, ← hmean] at hstrict
  exact hstrict.not_ge hc

/-- A ground state with a gap `γ > 0` is a unique ground state. -/
theorem _root_.PhysicsMath.Mathematics.IsGroundStateWithGap.isUniqueGroundState
    {H : Matrix ι ι ℂ} {E γ : ℝ} {ψ : ι → ℂ} (h : IsGroundStateWithGap H E γ ψ)
    (hH : H.IsHermitian) (hγ : 0 < γ) : IsUniqueGroundState H E ψ :=
  ⟨h.normalized, h.eigen, h.posSemidef hH hγ.le, fun _ hv => h.eq_smul hH hγ hv⟩

/-- **Criterion for a unique ground state**: if every eigenvector with an energy of at most `E`
has the energy `E` and is a multiple of the eigenvector `ψ`, then `ψ`, normalized, is the unique
ground state. -/
theorem exists_isUniqueGroundState_of_forall_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {E : ℝ}
    {ψ : ι → ℂ} (hψ0 : ψ ≠ 0) (hψ : H *ᵥ ψ = (E : ℂ) • ψ)
    (key : ∀ (E' : ℝ) (v : ι → ℂ), v ≠ 0 → E' ≤ E → H *ᵥ v = (E' : ℂ) • v →
      E' = E ∧ ∃ c : ℂ, v = c • ψ) :
    ∃ r : ℝ, 0 < r ∧ IsUniqueGroundState H E ((r : ℂ) • ψ) := by
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ (r : ℂ) * r * (star ψ ⬝ᵥ ψ) = 1 := by
    obtain ⟨t, ht, hψt⟩ := exists_pos_star_dotProduct_self hψ0
    refine ⟨(√t)⁻¹, inv_pos.2 (Real.sqrt_pos.2 ht), ?_⟩
    rw [hψt, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ht.le,
      inv_mul_cancel₀ ht.ne', Complex.ofReal_one]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨r, hr, ⟨?_, ?_, ?_, fun v hv => ?_⟩⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, hr2]
  · rw [mulVec_smul, hψ, smul_comm]
  · have hHerm : (H - (E : ℂ) • 1).IsHermitian :=
      hH.sub (isHermitian_one.smul (Complex.conj_ofReal _))
    refine posSemidef_of_forall_eigenvalue_nonneg hHerm fun μ v hv h => ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add, ← add_smul,
      ← Complex.ofReal_add] at h
    by_contra hμ
    have := (key (μ + E) v hv (by linarith [not_le.1 hμ]) h).1
    exact hμ (by linarith)
  · rcases eq_or_ne v 0 with h0 | h0
    · exact ⟨0, by rw [h0, zero_smul]⟩
    obtain ⟨-, c, hc⟩ := key E v h0 le_rfl hv
    exact ⟨c / r, by rw [hc, smul_smul, div_mul_cancel₀ _ hrc]⟩

/-- A unique ground state of a finite system has a gap above it. -/
theorem IsUniqueGroundState.exists_gap {H : Matrix ι ι ℂ} {E : ℝ} {ψ : ι → ℂ}
    (h : IsUniqueGroundState H E ψ) (hH : H.IsHermitian) :
    ∃ γ > 0, IsGroundStateWithGap H E γ ψ := by
  -- the smallest distance of an energy level above `E`, or `1` if there is none
  set s : Finset ℝ :=
    insert 1 ((univ.image fun i => hH.eigenvalues i - E).filter (0 < ·)) with hs
  have hne : s.Nonempty := insert_nonempty _ _
  have hpos : 0 < s.min' hne := (lt_min'_iff _ _).2 fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact one_pos
    · exact (mem_filter.1 hx).2
  refine ⟨s.min' hne, hpos, h.normalized, h.eigen, fun v hv => ?_⟩
  by_contra hlt
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hlt
  set r : ℝ := (star v ⬝ᵥ v).re with hr
  have hr0 : 0 < r := (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv0)).1
  have hnorm : star ((√r)⁻¹ • v) ⬝ᵥ ((√r)⁻¹ • v) = 1 := by
    have hvv : star v ⬝ᵥ v = (r : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg v)).2.symm
    rw [← Complex.coe_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, hvv,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne',
      Complex.ofReal_one]
  have horth : star ψ ⬝ᵥ ((√r)⁻¹ • v) = 0 := by rw [dotProduct_smul, hv, smul_zero]
  have hmean : (star ((√r)⁻¹ • v) ⬝ᵥ (H *ᵥ ((√r)⁻¹ • v))).re
      = (star v ⬝ᵥ (H *ᵥ v)).re / r := by
    rw [← Complex.coe_smul, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_eq_div]
  have hc : (star v ⬝ᵥ (H *ᵥ v)).re / r < E + s.min' hne :=
    (div_lt_iff₀ hr0).2 (not_le.1 hlt)
  obtain ⟨F, hEF, hF, w, hw0, hw⟩ := h.exists_level_le hH hnorm horth hmean.le
  obtain ⟨i, hi⟩ : ∃ i, hH.eigenvalues i = F := by
    have : F ∈ spectrum ℝ H := by
      rw [← spectrum.algebraMap_mem_iff ℂ, ← Matrix.spectrum_mulVecLin]
      refine Module.End.HasEigenvalue.mem_spectrum
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hw0⟩)
      rw [Matrix.mulVecLin_apply, hw]
      rfl
    rwa [hH.spectrum_real_eq_range_eigenvalues] at this
  have : s.min' hne ≤ F - E := by
    refine min'_le _ _ (mem_insert_of_mem (mem_filter.2 ⟨mem_image.2 ⟨i, mem_univ _, ?_⟩, ?_⟩))
    · rw [hi]
    · exact sub_pos.2 hEF
  linarith

/-- **A ground state is unique exactly if there is a gap above it**, for a finite system. -/
theorem isUniqueGroundState_iff_exists_gap {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {E : ℝ}
    {ψ : ι → ℂ} : IsUniqueGroundState H E ψ ↔ ∃ γ > 0, IsGroundStateWithGap H E γ ψ :=
  ⟨fun h => h.exists_gap hH, fun ⟨_, hγ, h⟩ => h.isUniqueGroundState hH hγ⟩

end PhysicsMath.CondensedMatter.QuantumSpins
