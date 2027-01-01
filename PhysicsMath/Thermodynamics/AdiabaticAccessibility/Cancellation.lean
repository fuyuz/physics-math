module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Module
public import PhysicsMath.Thermodynamics.AdiabaticAccessibility.Postulates

/-!
# The cancellation law

A part that is returned unchanged can be left out: if `X + Z ≺ Y + Z`, then `X ≺ Y`. The proof
replaces `X` by `Y` in steps of size `1/n`, each time using `Z` as a catalyst, and then lets `n`
tend
to infinity by stability.

## Main results
- `HasComparison.refl`: reflexivity (A1) follows from comparison
- `IsAdiabatic.cancel`: the cancellation law

## References
- E. H. Lieb, J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Phys.
  Rep. 310 (1999) 1, Theorem 2.1
-/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace PhysicsMath.Thermodynamics.AdiabaticAccessibility

variable {Γ ι : Type*} {kind : Γ → ι} {R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop}

/-- **Reflexivity** (A1) follows from comparison. -/
theorem HasComparison.refl (h : HasComparison kind R) (X : Γ →₀ ℝ≥0) : R X X :=
  (h X X rfl).elim id id

/-- **Cancellation law**: a part `Z` that is returned in its initial state can be left out. -/
theorem IsAdiabatic.cancel (h : IsAdiabatic kind R) (refl : ∀ X, R X X) {X Y Z : Γ →₀ ℝ≥0}
    (hXY : R (X + Z) (Y + Z)) : R X Y := by
  have step : ∀ n : ℕ, R (X + (1 / (n + 1) : ℝ≥0) • Z) (Y + (1 / (n + 1) : ℝ≥0) • Z) := by
    intro n
    set ε : ℝ≥0 := 1 / (n + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hn : ((n + 1 : ℕ) : ℝ≥0) * ε = 1 := by
      rw [hε]
      push_cast
      field_simp
    -- `k` of the `n + 1` pieces have been turned from `X` into `Y`.
    have chain : ∀ k m : ℕ, k + m = n + 1 →
        R (X + ε • Z) (((m : ℝ≥0) * ε) • X + ((k : ℝ≥0) * ε) • Y + ε • Z) := by
      intro k
      induction k with
      | zero =>
        intro m hm
        obtain rfl : m = n + 1 := by omega
        rw [hn, one_smul, Nat.cast_zero, zero_mul, zero_smul, add_zero]
        exact refl _
      | succ k ih =>
        intro m hm
        refine h.transitive _ _ _ (ih (m + 1) (by omega)) ?_
        have := h.consistent _ _ _ _ (refl (((m : ℝ≥0) * ε) • X + ((k : ℝ≥0) * ε) • Y))
          (h.scalable _ _ ε hε0 hXY)
        have e1 : (((m + 1 : ℕ) : ℝ≥0) * ε) • X + ((k : ℝ≥0) * ε) • Y + ε • Z
            = ((m : ℝ≥0) * ε) • X + ((k : ℝ≥0) * ε) • Y + ε • (X + Z) := by
          push_cast
          module
        have e2 : ((m : ℝ≥0) * ε) • X + (((k + 1 : ℕ) : ℝ≥0) * ε) • Y + ε • Z
            = ((m : ℝ≥0) * ε) • X + ((k : ℝ≥0) * ε) • Y + ε • (Y + Z) := by
          push_cast
          module
        rwa [e1, e2]
    have := chain (n + 1) 0 (by omega)
    rwa [Nat.cast_zero, zero_mul, zero_smul, zero_add, hn, one_smul] at this
  refine h.stable X Y Z Z (fun n => 1 / (n + 1)) (fun n => by positivity) ?_ step
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end PhysicsMath.Thermodynamics.AdiabaticAccessibility
