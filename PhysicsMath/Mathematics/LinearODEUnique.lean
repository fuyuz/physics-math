module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Uniqueness for linear differential equations

A linear equation `y' = A(t) y` with continuous `A` has at most one solution with a given initial
value. Pure analysis; no physical assumption is used.

## Main results
- `eq_of_hasDerivAt_linear`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniqueness for `y' = A(t) y`** with continuous `A`. -/
theorem eq_of_hasDerivAt_linear {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (A t (f t)) t) (hg : ∀ t, HasDerivAt g (A t (g t)) t)
    (h0 : f 0 = g 0) : f = g := by
  funext t
  have hT : (0 : ℝ) < |t| + 1 := by positivity
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn
    hA.continuousOn
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  refine ODE_solution_unique_of_mem_Icc (v := fun s y => A s y) (s := fun _ => univ)
    (K := M.toNNReal) (a := -(|t| + 1)) (b := |t| + 1) (t₀ := 0) (fun s hs => ?_)
    ⟨neg_neg_of_pos hT, hT⟩ hfc.continuousOn (fun s _ => hf s) (fun _ _ => trivial)
    hgc.continuousOn (fun s _ => hg s) (fun _ _ => trivial) h0
    (abs_le.1 (le_add_of_nonneg_right zero_le_one))
  refine ((A s).lipschitzWith.weaken ?_).lipschitzOnWith
  rw [← norm_toNNReal]
  exact Real.toNNReal_le_toNNReal (hM s (Ioo_subset_Icc_self hs))

end PhysicsMath.Mathematics
