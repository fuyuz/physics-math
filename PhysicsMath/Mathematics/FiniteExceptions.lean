module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Order.Monotone.Union

/-!
# Monotonicity with finitely many points without derivative

A continuous function on an interval whose derivative is nonpositive (nonnegative) except at
finitely many points is antitone (monotone). Pure analysis; no physical assumption is used.

## Main results
- `antitoneOn_of_hasDerivAt_nonpos_off_finite`, `monotoneOn_of_hasDerivAt_nonneg_off_finite`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- A nonpositive derivative off a finite set gives an antitone function. -/
theorem antitoneOn_of_hasDerivAt_nonpos_off_finite {f f' : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite)
    {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, x ∉ S → f' x ≤ 0) : AntitoneOn f (Icc a b) := by
  induction S, hS using Set.Finite.induction_on generalizing a b with
  | empty =>
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b) hf
      (fun x hx => ?_) fun x hx => ?_
    all_goals rw [interior_Icc] at hx
    · exact (hd x hx (notMem_empty x)).hasDerivWithinAt
    · exact h x hx (notMem_empty x)
  | @insert s S _ _ ih =>
    by_cases hs : s ∈ Ioo a b
    · have key : ∀ c d : ℝ, a ≤ c → d ≤ b → s ∉ Ioo c d → AntitoneOn f (Icc c d) := by
        intro c d hac hdb hsc
        have hsub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac hdb
        have hnot : ∀ x ∈ Ioo c d, x ∉ S → x ∉ insert s S := fun x hx hxS hxi =>
          (mem_insert_iff.1 hxi).elim (fun e => hsc (e ▸ hx)) hxS
        exact ih (hf.mono (Icc_subset_Icc hac hdb))
          (fun x hx hxS => hd x (hsub hx) (hnot x hx hxS))
          fun x hx hxS => h x (hsub hx) (hnot x hx hxS)
      have h1 := key a s le_rfl hs.2.le fun h => h.2.false
      have h2 := key s b hs.1.le le_rfl fun h => h.1.false
      have := h1.union_right h2 (isGreatest_Icc hs.1.le) (isLeast_Icc hs.2.le)
      rwa [Icc_union_Icc_eq_Icc hs.1.le hs.2.le] at this
    · have hnot : ∀ x ∈ Ioo a b, x ∉ S → x ∉ insert s S := fun x hx hxS hxi =>
        (mem_insert_iff.1 hxi).elim (fun e => hs (e ▸ hx)) hxS
      exact ih hf (fun x hx hxS => hd x hx (hnot x hx hxS)) fun x hx hxS => h x hx (hnot x hx hxS)

/-- A nonnegative derivative off a finite set gives a monotone function. -/
theorem monotoneOn_of_hasDerivAt_nonneg_off_finite {f f' : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite)
    {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, x ∉ S → 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  have := antitoneOn_of_hasDerivAt_nonpos_off_finite (f := fun x => -f x) (f' := fun x => -f' x) hS
    hf.neg (fun x hx hxS => (hd x hx hxS).neg) fun x hx hxS => neg_nonpos.2 (h x hx hxS)
  exact fun x hx y hy hxy => neg_le_neg_iff.1 (this hx hy hxy)

end PhysicsMath.Mathematics
