module

public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# Chiral symmetry

A Hamiltonian `H` has a **chiral** (or sublattice) symmetry `Γ` if `Γ² = 1` and `Γ H Γ = -H`. This
is a property that a Hamiltonian may have, not a law of nature: each model that is said to have it
is proved to have it. `Γ` anticommutes with `H`, so the symmetry is not a symmetry in the sense of
a conserved quantity.

## Main definitions
- `IsChiralSymmetry Γ H`: `Γ² = 1` and `Γ H Γ = -H`

## Main results
- `IsChiralSymmetry.spectrum_neg`: the spectrum is symmetric about zero
- `IsChiralSymmetry.apply_eigenvector`: `Γ` maps the eigenvalue `E` to `-E`
- `IsChiralSymmetry.sublattice_zero_modes`: the parts `ψ ± Γψ` of a zero mode are zero modes

## References
- J. K. Asbóth, L. Oroszlány, A. Pályi, *A Short Course on Topological Insulators*, §1.4
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TopologicalChains

open scoped Pointwise

/-- `Γ` is a **chiral symmetry** of `H`: `Γ² = 1` and `Γ H Γ = -H`. -/
structure IsChiralSymmetry {A : Type*} [Ring A] (Γ H : A) : Prop where
  /-- `Γ` is an involution. -/
  mul_self : Γ * Γ = 1
  /-- `Γ` reverses the sign of the Hamiltonian. -/
  conj_eq_neg : Γ * H * Γ = -H

namespace IsChiralSymmetry

variable {A : Type*} [Ring A] {Γ H : A}

/-- `H` anticommutes with its chiral symmetry. -/
theorem mul_eq_neg_mul (h : IsChiralSymmetry Γ H) : H * Γ = -(Γ * H) := by
  have := congrArg (Γ * ·) h.conj_eq_neg
  simpa only [← mul_assoc, h.mul_self, one_mul, mul_neg] using this

/-- **The spectrum of a chiral Hamiltonian is symmetric about zero.** -/
theorem spectrum_neg {R : Type*} [CommRing R] [Algebra R A] (h : IsChiralSymmetry Γ H) :
    -spectrum R H = spectrum R H := by
  let u : Aˣ := ⟨Γ, Γ, h.mul_self, h.mul_self⟩
  rw [spectrum.neg_eq, ← h.conj_eq_neg]
  exact spectrum.units_conjugate (R := R) (a := H) (u := u)

/-- A chiral symmetry is preserved by ring homomorphisms; this turns operators and matrices into
linear maps, to which the statements about eigenvectors apply. -/
theorem map {B : Type*} [Ring B] (h : IsChiralSymmetry Γ H) (f : A →+* B) :
    IsChiralSymmetry (f Γ) (f H) where
  mul_self := by rw [← map_mul, h.mul_self, map_one]
  conj_eq_neg := by rw [← map_mul, ← map_mul, h.conj_eq_neg, map_neg]

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {G K : Module.End R M}

/-- If `ψ` is an eigenvector with the eigenvalue `E`, then `Γψ` is one with the eigenvalue `-E`. -/
theorem apply_eigenvector (h : IsChiralSymmetry G K) {E : R} {ψ : M} (hψ : K ψ = E • ψ) :
    K (G ψ) = (-E) • G ψ := by
  have := LinearMap.congr_fun h.mul_eq_neg_mul ψ
  simp only [mul_apply_eq_comp, LinearMap.neg_apply] at this
  rw [this, hψ, map_smul, neg_smul]

/-- **Zero modes can be chosen on one sublattice**: if `H ψ = 0`, then the parts `ψ + Γψ` and
`ψ - Γψ`, on which `Γ` is `1` and `-1`, are zero modes too. -/
theorem sublattice_zero_modes (h : IsChiralSymmetry G K) {ψ : M} (hψ : K ψ = 0) :
    K (ψ + G ψ) = 0 ∧ K (ψ - G ψ) = 0 ∧ G (ψ + G ψ) = ψ + G ψ ∧
      G (ψ - G ψ) = -(ψ - G ψ) := by
  have hG : K (G ψ) = 0 := by
    have := h.apply_eigenvector (E := 0) (ψ := ψ) (by simp [hψ])
    simpa using this
  have hGG : G (G ψ) = ψ := by
    have := LinearMap.congr_fun h.mul_self ψ
    simpa using this
  refine ⟨by simp [hψ, hG], by simp [hψ, hG], ?_, ?_⟩
  · rw [map_add, hGG, add_comm]
  · rw [map_sub, hGG, neg_sub]

end IsChiralSymmetry

end PhysicsMath.CondensedMatter.TopologicalChains
