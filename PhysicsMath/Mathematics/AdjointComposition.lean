module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# `A†A` and `AA†` have the same spectrum

For an operator `A` on a finite-dimensional Hilbert space, `A† A` and `A A†` have eigenbases with
the same family of eigenvalues, multiplicities included. Pure linear algebra; no physical
assumption is used.

## Main results
- `exists_eigenbases_adjoint_comp`: the two eigenbases

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.1.10 (singular
  value decomposition)
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- **`A† A` and `A A†` have the same eigenvalues**, counted with multiplicity: there are
orthonormal bases `b` and `c` and nonnegative numbers `w i` with `A† A (b i) = w i • b i` and
`A A† (c i) = w i • c i`. -/
theorem exists_eigenbases_adjoint_comp (A : H →L[ℂ] H) :
    ∃ (b c : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) (w : Fin (Module.finrank ℂ H) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, (star A * A) (b i) = (w i : ℂ) • b i) ∧
        ∀ i, (A * star A) (c i) = (w i : ℂ) • c i := by
  classical
  have hT : (star A * A).IsPositive := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self A
  set b := hT.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ H) rfl with hb
  set w := hT.isSymmetric.eigenvalues (n := Module.finrank ℂ H) rfl with hw
  have heig : ∀ i, (star A * A) (b i) = (w i : ℂ) • b i := fun i =>
    hT.isSymmetric.apply_eigenvectorBasis rfl i
  have hinner : ∀ i j, ⟪A (b i), A (b j)⟫_ℂ = (w j : ℂ) * ⟪b i, b j⟫_ℂ := fun i j => by
    rw [← ContinuousLinearMap.adjoint_inner_right A, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, heig, inner_smul_right]
  have hself : ∀ i, w i = ‖A (b i)‖ ^ 2 := fun i => by
    have h := hinner i i
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, b.norm_eq_one] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    simpa using h.symm
  have hnonneg : ∀ i, 0 ≤ w i := fun i => by
    rw [hself]
    exact sq_nonneg _
  set v : Fin (Module.finrank ℂ H) → H := fun i => ((√(w i) : ℝ) : ℂ)⁻¹ • A (b i) with hv
  set s : Set (Fin (Module.finrank ℂ H)) := {i | w i ≠ 0} with hs
  have hsqrt : ∀ i ∈ s, ((√(w i) : ℝ) : ℂ) ≠ 0 := fun i hi =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ((hnonneg i).lt_of_ne' hi))
  have horth : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change ⟪v i, v j⟫_ℂ = _
    simp only [hv, inner_smul_left, inner_smul_right, hinner, Subtype.mk.injEq]
    rw [b.inner_eq_ite]
    split_ifs with h
    · subst h
      have hsq : ((√(w i) : ℝ) : ℂ) * ((√(w i) : ℝ) : ℂ) = (w i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg i)]
      have hne := hsqrt i hi
      rw [map_inv₀, Complex.conj_ofReal, mul_one, ← hsq]
      field_simp
    · simp
  obtain ⟨c, hc⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin])
  refine ⟨b, c, w, hnonneg, heig, fun i => ?_⟩
  by_cases hi : i ∈ s
  · rw [hc i hi]
    simp only [hv, map_smul]
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp (star A), heig, map_smul, smul_comm]
  · have h0 : w i = 0 := by simpa [hs] using hi
    have hker : star A (c i) = 0 := by
      refine b.repr.injective (PiLp.ext fun j => ?_)
      rw [b.repr_apply_apply, map_zero, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      change _ = (0 : ℂ)
      by_cases hj : j ∈ s
      · have hAb : A (b j) = ((√(w j) : ℝ) : ℂ) • c j := by
          rw [hc j hj]
          simp only [hv]
          rw [smul_inv_smul₀ (hsqrt j hj)]
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        rw [hAb, inner_smul_left, c.inner_eq_zero hne, mul_zero]
      · have h0j : w j = 0 := by simpa [hs] using hj
        have : A (b j) = 0 := by
          have h := hself j
          rw [h0j] at h
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
        rw [this, inner_zero_left]
    rw [mul_apply_eq_comp, hker, map_zero, h0, Complex.ofReal_zero, zero_smul]

end PhysicsMath.Mathematics
