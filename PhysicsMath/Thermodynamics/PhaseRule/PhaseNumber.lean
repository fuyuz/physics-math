module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import PhysicsMath.Mathematics.ConicCaratheodory
public import PhysicsMath.Thermodynamics.Equilibrium.Postulates

/-!
# Gibbs' phase rule: never more phases than extensive variables are needed

A system whose extensive quantities form a vector in a space of the dimension `d` (for `r`
substances `U`, `V`, `N₁, …, N_r`, so `d = r + 2`) is split into any finite number of phases, each
with its own entropy. Then there is a splitting into at most `d` phases, each a multiple of one of
the given ones, with the same totals and at least the same entropy. So the maximum of the entropy
never requires more than `r + 2` coexisting phases. No derivative and no concavity is used.

## Physical assumptions
- **The possible values form an open convex cone** (`IsStateCone`) and every entropy is
  **extensive** (`IsExtensive`), from `Equilibrium/Postulates.lean`. Only the closure under
  multiplication by positive numbers is used.
- Some linear function of the extensive quantities, such as the volume, is positive on every phase.
- Interfaces between the phases cost nothing: the entropies of the phases add.

## Main results
- `exists_decomposition_card_le`

## Not covered
That a maximum exists, that it is unique, and which phases occur in it.

## References
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
-/

@[expose] public section

open Finset Module

namespace PhysicsMath.Thermodynamics.PhaseRule

open Equilibrium Mathematics

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Set E}

/-- **Gibbs' bound on the number of phases**: a decomposition `∑ X α` into phases with the
entropies `S α` can be replaced by one into at most `dim E` phases `c α • X α`, linearly
independent and with positive `c α`, which has the same total and at least the same entropy. -/
theorem exists_decomposition_card_le (hD : IsStateCone D) {S : ι → E → ℝ}
    (hS : ∀ α, IsExtensive D (S α)) (t : Finset ι) {X : ι → E} (hX : ∀ α ∈ t, X α ∈ D)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ α ∈ t, 0 < ℓ (X α)) :
    ∃ u ⊆ t, ∃ c : ι → ℝ, (∀ α ∈ u, 0 < c α) ∧ (∀ α ∈ u, c α • X α ∈ D)
      ∧ ∑ α ∈ u, c α • X α = ∑ α ∈ t, X α
      ∧ ∑ α ∈ t, S α (X α) ≤ ∑ α ∈ u, S α (c α • X α)
      ∧ LinearIndependent ℝ (fun α : u => c α • X α) ∧ u.card ≤ finrank ℝ E := by
  obtain ⟨u, hu, c, hc, hsum, hval, hind⟩ := exists_linearIndepOn_sum_smul_eq t X
    (fun α => S α (X α)) (fun _ => 1) ℓ hℓ fun _ _ => zero_le_one
  have hind' : LinearIndependent ℝ (fun α : u => X α) := hind
  have hind'' : LinearIndependent ℝ (fun α : u => c α • X α) :=
    hind'.units_smul fun α => Units.mk0 (c α) (hc α α.2).ne'
  refine ⟨u, hu, c, hc, fun α hα => hD.smul_mem _ (hc α hα) _ (hX α (hu hα)), ?_, ?_, hind'', ?_⟩
  · simpa only [one_smul] using hsum
  · simp only [one_mul] at hval
    exact hval.trans_eq
      (sum_congr rfl fun α hα => (hS α _ (hc α hα) _ (hX α (hu hα))).symm)
  · simpa using hind''.fintype_card_le_finrank

end PhysicsMath.Thermodynamics.PhaseRule
