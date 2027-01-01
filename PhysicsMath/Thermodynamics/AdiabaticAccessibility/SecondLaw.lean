module

public import PhysicsMath.Thermodynamics.AdiabaticAccessibility.Entropy

/-!
# The second law

Consequences of the existence of entropy. Additivity and extensivity of the entropy of compound
states are `entropy_add` and `entropy_smul`.

## Main results
- `IsEntropy.second_law`: an adiabatic process is possible exactly if entropy does not decrease
- `IsEntropy.reversible_iff`, `IsEntropy.irreversible_iff`: reversible processes keep the entropy,
  irreversible ones increase it
- `IsEntropy.exists_ne_of_irreversible`: if some process is irreversible, the entropy is not
  constant on the states of some kind
- `second_law`: the statement from the postulates

## References
- E. H. Lieb, J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Phys.
  Rep. 310 (1999) 1, §2
-/

@[expose] public section

open scoped NNReal

namespace PhysicsMath.Thermodynamics.AdiabaticAccessibility

variable {Γ ι : Type*} {kind : Γ → ι} {R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop} {S : Γ → ℝ}
  {X Y : Γ →₀ ℝ≥0}

/-- **Second law**: an adiabatic process from `X` to `Y` is possible if and only if the amounts of
matter agree and the entropy does not decrease. -/
theorem IsEntropy.second_law (hS : IsEntropy kind R S) (hc : IsConserving kind R) :
    R X Y ↔ amounts kind X = amounts kind Y ∧ entropy S X ≤ entropy S Y := by
  rw [hS.eq_entropyOrder hc]
  rfl

/-- **Second law from the postulates**: there is an entropy such that an adiabatic process is
possible if and only if matter is conserved and the entropy does not decrease. -/
theorem second_law (h : IsAdiabatic kind R) (hc : HasComparison kind R) :
    ∃ S : Γ → ℝ, ∀ X Y, R X Y ↔ amounts kind X = amounts kind Y ∧ entropy S X ≤ entropy S Y :=
  let ⟨S, hS⟩ := exists_isEntropy h hc
  ⟨S, fun _ _ => hS.second_law h.conserving⟩

/-- **Reversible processes**: a process can be undone if and only if the entropy stays the same. -/
theorem IsEntropy.reversible_iff (hS : IsEntropy kind R S) (hc : IsConserving kind R) :
    R X Y ∧ R Y X ↔ amounts kind X = amounts kind Y ∧ entropy S X = entropy S Y := by
  rw [hS.second_law hc, hS.second_law hc, le_antisymm_iff (a := entropy S X)]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1.symm, h.2.2⟩⟩

/-- **Irreversible processes** are those that increase the entropy. -/
theorem IsEntropy.irreversible_iff (hS : IsEntropy kind R S) (hc : IsConserving kind R) :
    R X Y ∧ ¬R Y X ↔ amounts kind X = amounts kind Y ∧ entropy S X < entropy S Y := by
  rw [hS.second_law hc, hS.second_law hc, lt_iff_le_not_ge]
  exact ⟨fun h => ⟨h.1.1, h.1.2, fun hle => h.2 ⟨h.1.1.symm, hle⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h.2.2 h'.2⟩⟩

/-- If some process is irreversible, then there are two states of the same kind with different
entropy. -/
theorem IsEntropy.exists_ne_of_irreversible (hS : IsEntropy kind R S) (hc : IsConserving kind R)
    (h : R X Y) (h' : ¬R Y X) : ∃ γ δ, kind γ = kind δ ∧ S γ ≠ S δ := by
  by_contra hcon
  have const : ∀ γ δ, kind γ = kind δ → S γ = S δ := fun γ δ hk =>
    by_contra fun hne => hcon ⟨γ, δ, hk, hne⟩
  classical
  set b : ι → ℝ := fun k => if hk : ∃ γ, kind γ = k then S hk.choose else 0 with hb
  have hSb : S = b ∘ kind := by
    funext γ
    have hk : ∃ δ, kind δ = kind γ := ⟨γ, rfl⟩
    simp only [hb, Function.comp_apply, dite_eq_left hk]
    exact const _ _ hk.choose_spec.symm
  have key : ∀ Z : Γ →₀ ℝ≥0, entropy S Z = entropy b (amounts kind Z) := by
    intro Z
    rw [entropy, entropy, ← mapDomain_toVec, Finsupp.linearCombination_mapDomain, ← hSb]
  have hlt := ((hS.irreversible_iff hc).mp ⟨h, h'⟩).2
  rw [key, key, hc X Y h] at hlt
  exact lt_irrefl _ hlt

end PhysicsMath.Thermodynamics.AdiabaticAccessibility
