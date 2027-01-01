module

public import Mathlib.Analysis.Convex.Function
public import PhysicsMath.Thermodynamics.AdiabaticAccessibility.Entropy

/-!
# Concavity of the entropy

For one kind of matter whose states form a convex set `K` of extensive quantities per unit, the
convex combination axiom A7 (`AllowsMixing`) holds exactly if the entropy is concave.

## Main results
- `IsEntropy.allowsMixing_iff_concaveOn`
- `exists_concaveOn_entropy`: with A7, there is a concave entropy

## References
- E. H. Lieb, J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Phys.
  Rep. 310 (1999) 1, §2
-/

@[expose] public section

open scoped NNReal

namespace PhysicsMath.Thermodynamics.AdiabaticAccessibility

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
  {R : (K →₀ ℝ≥0) → (K →₀ ℝ≥0) → Prop}

/-- **Concavity of entropy**: uniting two parts adiabatically is possible if and only if the entropy
is a concave function of the extensive quantities. -/
theorem IsEntropy.allowsMixing_iff_concaveOn (hK : Convex ℝ K) {S : E → ℝ}
    (hS : IsEntropy (fun _ : K => ()) R (fun x => S x)) :
    AllowsMixing R ↔ ConcaveOn ℝ K S := by
  have key : ∀ (x y z : K) (a b : ℝ≥0), a + b = 1 →
      (R (Finsupp.single x a + Finsupp.single y b) (Finsupp.single z 1)
        ↔ (a : ℝ) * S x + (b : ℝ) * S y ≤ S z) := by
    intro x y z a b hab
    rw [hS _ _ (by rw [amounts_add, amounts_single, amounts_single, amounts_single,
      ← Finsupp.single_add, hab])]
    simp [entropy_add]
  constructor
  · intro h
    refine ⟨hK, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := hK hx hy ha hb hab
    have hab' : a.toNNReal + b.toNNReal = 1 := by
      rw [← Real.toNNReal_add ha hb, hab, Real.toNNReal_one]
    have := (key ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, hz⟩ _ _ hab').mp
      (h _ _ _ _ _ hab' (by simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]))
    simpa [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] using this
  · intro h x y z a b hab hz
    rw [key x y z a b hab, hz]
    exact h.2 x.2 y.2 a.2 b.2 (by exact_mod_cast hab)

/-- **Existence of a concave entropy** for one kind of matter, from the postulates with convex
combination. -/
theorem exists_concaveOn_entropy (hK : Convex ℝ K) (h : IsAdiabatic (fun _ : K => ()) R)
    (hc : HasComparison (fun _ : K => ()) R) (hm : AllowsMixing R) :
    ∃ S : E → ℝ, ConcaveOn ℝ K S ∧ IsEntropy (fun _ : K => ()) R (fun x => S x) := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_isEntropy h hc
  set S : E → ℝ := fun x => if hx : x ∈ K then S₀ ⟨x, hx⟩ else 0
  have hS : (fun x : K => S x) = S₀ := funext fun x => dite_eq_left x.2
  have hS' : IsEntropy (fun _ : K => ()) R (fun x => S x) := by rwa [hS]
  exact ⟨S, (hS'.allowsMixing_iff_concaveOn hK).mp hm, hS'⟩

end PhysicsMath.Thermodynamics.AdiabaticAccessibility
