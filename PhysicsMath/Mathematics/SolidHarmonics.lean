module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import PhysicsMath.Mathematics.RadialLaplacian

/-!
# The dimension of the space of solid harmonics

The homogeneous harmonic polynomials of degree `l` in three variables form a space of dimension at
least `2l + 1` (in fact exactly `2l + 1`, which is not proved here): the Laplacian maps the
polynomials of degree `l`, of dimension `(l + 2 choose 2)`, to those of degree `l - 2`. Pure
mathematics; no physical assumption is used.

## Main definitions
- `solidHarmonics l`: the space of solid harmonics of degree `l`

## Main results
- `two_mul_add_one_le_finrank_solidHarmonics`

## References
- E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Ch. IV
-/

@[expose] public section

open MvPolynomial Module

namespace PhysicsMath.Mathematics

/-- The Laplacian of polynomials in three variables. -/
noncomputable def polyLaplacian :
    MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
  ∑ i : Fin 3, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

theorem polyLaplacian_apply (p : MvPolynomial (Fin 3) ℂ) :
    polyLaplacian p = ∑ i, pderiv i (pderiv i p) := by
  rw [polyLaplacian, LinearMap.sum_apply]
  rfl

/-- The space of solid harmonics of degree `l`. -/
noncomputable def solidHarmonics (l : ℕ) : Submodule ℂ (MvPolynomial (Fin 3) ℂ) :=
  homogeneousSubmodule (Fin 3) ℂ l ⊓ LinearMap.ker polyLaplacian

theorem mem_solidHarmonics {l : ℕ} {p : MvPolynomial (Fin 3) ℂ} :
    p ∈ solidHarmonics l ↔ IsSolidHarmonic l p := by
  rw [solidHarmonics, Submodule.mem_inf, mem_homogeneousSubmodule, LinearMap.mem_ker,
    polyLaplacian_apply]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The homogeneous polynomials of degree `l` in three variables have dimension `l + 2 choose 2`. -/
theorem finrank_homogeneousSubmodule_three (l : ℕ) :
    finrank ℂ (homogeneousSubmodule (Fin 3) ℂ l) = (l + 2).choose 2 := by
  have hs : {d : Fin 3 →₀ ℕ | d.degree = l}
      = ((Finset.univ : Finset (Fin 3)).finsuppAntidiag l : Set (Fin 3 →₀ ℕ)) := by
    ext d
    simp [Finsupp.degree_eq_sum]
  have h : homogeneousSubmodule (Fin 3) ℂ l
      = restrictSupport ℂ ((Finset.univ : Finset (Fin 3)).finsuppAntidiag l
        : Set (Fin 3 →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, hs]
    rfl
  rw [h, finrank_eq_nat_card_basis (basisRestrictSupport ℂ _), Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_fin, show 3 + l - 1 = l + 2 by omega,
    ← Nat.choose_symm (Nat.le_add_left 2 l), Nat.add_sub_cancel]

instance (l : ℕ) : Module.Finite ℂ (homogeneousSubmodule (Fin 3) ℂ l) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) ℂ l)

instance (l : ℕ) : Module.Finite ℂ (solidHarmonics l) :=
  Submodule.finiteDimensional_of_le (S₂ := homogeneousSubmodule (Fin 3) ℂ l) inf_le_left

/-- **There are at least `2l + 1` independent solid harmonics of degree `l`**. -/
theorem two_mul_add_one_le_finrank_solidHarmonics (l : ℕ) :
    2 * l + 1 ≤ finrank ℂ (solidHarmonics l) := by
  have hmap : ∀ p ∈ homogeneousSubmodule (Fin 3) ℂ l,
      polyLaplacian p ∈ homogeneousSubmodule (Fin 3) ℂ (l - 1 - 1) := fun p hp => by
    rw [polyLaplacian_apply]
    exact Submodule.sum_mem _ fun i _ =>
      (IsHomogeneous.pderiv (IsHomogeneous.pderiv hp))
  set f := polyLaplacian.restrict hmap with hf
  have hker : finrank ℂ (LinearMap.ker f) = finrank ℂ (solidHarmonics l) := by
    refine LinearEquiv.finrank_eq ?_
    refine
      { toFun := fun p => ⟨p.1.1, p.1.2, ?_⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p => ⟨⟨p.1, p.2.1⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · exact congrArg Subtype.val (LinearMap.mem_ker.mp p.2)
    · exact LinearMap.mem_ker.mpr (Subtype.ext p.2.2)
  have hrn := f.finrank_range_add_finrank_ker
  rw [hker, finrank_homogeneousSubmodule_three] at hrn
  have hr : finrank ℂ (LinearMap.range f) ≤ l.choose 2 := by
    rcases lt_or_ge l 2 with hl | hl
    · have h0 : f = 0 := by
        refine LinearMap.ext fun p => Subtype.ext ?_
        change polyLaplacian p.1 = 0
        rw [polyLaplacian_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : (pderiv i p.1).IsHomogeneous (l - 1) := IsHomogeneous.pderiv p.2
        rw [show l - 1 = 0 by omega, ← totalDegree_zero_iff_isHomogeneous,
          totalDegree_eq_zero_iff_eq_C] at h1
        rw [h1, pderiv_C]
      rw [h0, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _
    · refine (Submodule.finrank_le _).trans_eq ?_
      rw [finrank_homogeneousSubmodule_three]
      congr 1
      omega
  have hc : (l + 2).choose 2 = l.choose 2 + (2 * l + 1) := by
    rw [Nat.choose_succ_succ' (l + 1) 1, Nat.choose_succ_succ' l 1, Nat.choose_one_right,
      Nat.choose_one_right, show l.choose (1 + 1) = l.choose 2 from rfl]
    omega
  omega

end PhysicsMath.Mathematics
