module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The symmetrization of a multilinear map is determined by its diagonal

For a multilinear map `f` of `n` variables, the sum of `f` over all orders of the arguments
`w₁, …, wₙ` is the alternating sum of the values of `v ↦ f (v, …, v)` at the sums of the `wᵢ`
(the polarization formula).

## Main results
- `sum_perm_eq_sum_diagonal`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {n : ℕ}

/-- The sign sum over the sets that contain `T` vanishes unless `T` is everything. -/
private theorem sum_neg_one_pow_superset (T : Finset (Fin n)) :
    ∑ S with T ⊆ S, (-1 : ℤ) ^ (n - S.card) = if T = univ then 1 else 0 := by
  have h : ∑ S with T ⊆ S, (-1 : ℤ) ^ (n - S.card) = ∑ U ∈ Tᶜ.powerset, (-1 : ℤ) ^ U.card := by
    refine sum_nbij' (fun S => Sᶜ) (fun U => Uᶜ) (fun S hS => ?_) (fun U hU => ?_)
      (fun S _ => compl_compl S) (fun U _ => compl_compl U) (fun S _ => ?_)
    · rw [mem_filter] at hS
      exact mem_powerset.2 (compl_subset_compl.2 hS.2)
    · rw [mem_powerset] at hU
      exact mem_filter.2 ⟨mem_univ _, subset_compl_comm.1 hU⟩
    · rw [card_compl, Fintype.card_fin]
  rw [h, sum_powerset_neg_one_pow_card]
  simp only [compl_eq_empty_iff]

/-- **Polarization**: the sum of a multilinear map over all orders of its arguments depends only on
its values on the diagonal. -/
theorem sum_perm_eq_sum_diagonal (f : (Fin n → M) →ₘₗ[R] N)
    (w : Fin n → M) :
    ∑ σ : Equiv.Perm (Fin n), f (w ∘ σ)
      = ∑ S : Finset (Fin n), (-1 : ℤ) ^ (n - S.card) • f (fun _ => ∑ i ∈ S, w i) := by
  have h1 : ∀ S : Finset (Fin n), f (fun _ => ∑ i ∈ S, w i)
      = ∑ r : Fin n → Fin n with univ.image r ⊆ S, f (w ∘ r) := by
    intro S
    rw [f.map_sum_finset (fun _ i => w i) fun _ => S]
    refine sum_congr ?_ fun r _ => rfl
    ext r
    simp [image_subset_iff]
  have h2 : ∑ S : Finset (Fin n), (-1 : ℤ) ^ (n - S.card) • f (fun _ => ∑ i ∈ S, w i)
      = ∑ r : Fin n → Fin n, (if univ.image r = univ then 1 else 0 : ℤ) • f (w ∘ r) := by
    simp only [h1, smul_sum]
    rw [sum_comm' (t' := univ) (s' := fun r => univ.filter fun S => univ.image r ⊆ S)
      (fun S r => by simp)]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_smul, sum_neg_one_pow_superset]
  rw [h2]
  simp only [ite_smul, one_smul, zero_smul]
  rw [← sum_filter]
  refine sum_bij (fun σ _ => ⇑σ) (fun σ _ => ?_) (fun σ _ τ _ h => DFunLike.coe_injective h)
    (fun r hr => ?_) (fun σ _ => rfl)
  · exact mem_filter.2 ⟨mem_univ _, image_univ_of_surjective σ.surjective⟩
  · have hs : Function.Surjective r := fun y => by
      have hy : y ∈ univ.image r := by rw [(mem_filter.1 hr).2]; exact mem_univ y
      simpa using hy
    exact ⟨Equiv.ofBijective r (Finite.surjective_iff_bijective.1 hs), mem_univ _, rfl⟩

end PhysicsMath.Mathematics
