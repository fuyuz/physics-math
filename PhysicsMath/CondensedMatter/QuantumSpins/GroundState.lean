module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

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

## References
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 2
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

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

end PhysicsMath.CondensedMatter.QuantumSpins
