module

public import PhysicsMath.Mathematics.CooperativeSystem

/-!
# Positivity of cooperative linear systems with a source

A solution of `q' = K q + s(t)` with a matrix whose off-diagonal entries are nonnegative and a
continuous nonnegative source stays nonnegative if it starts so: a discrete maximum principle.
Pure analysis; no physical assumption is used.

## Main results
- `nonneg_of_cooperative_source`

## References
- H. L. Smith, *Monotone Dynamical Systems* (1995), Ch. 4
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- **A cooperative linear system with a nonnegative source preserves nonnegativity.** -/
theorem nonneg_of_cooperative_source {K : ι → ι → ℝ} {s q : ℝ → ι → ℝ} {τ : ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ K i j) (hs : ∀ i, ContinuousOn (fun t => s t i) (Icc 0 τ))
    (hs0 : ∀ t ∈ Icc 0 τ, ∀ i, 0 ≤ s t i)
    (hq : ∀ t ∈ Icc 0 τ, ∀ i,
      HasDerivWithinAt (fun u => q u i) (∑ j, K i j * q t j + s t i) (Icc 0 τ) t)
    (h0 : ∀ i, 0 ≤ q 0 i) : ∀ t ∈ Icc 0 τ, ∀ i, 0 ≤ q t i := by
  -- the source is the coupling to an additional component that stays equal to `1`
  set K' : ℝ → Option ι → Option ι → ℝ := fun t a b =>
    a.elim 0 fun i => b.elim (s t i) (K i) with hK'
  set q' : ℝ → Option ι → ℝ := fun t a => a.elim 1 (q t) with hq'
  have h := nonneg_of_cooperative (K := K') (q := q') (τ := τ) ?_ ?_ ?_ ?_
  · exact fun t ht i => h t ht (some i)
  · rintro (_ | i) (_ | j)
    · exact continuousOn_const
    · exact continuousOn_const
    · exact hs i
    · exact continuousOn_const
  · rintro t ht (_ | i) (_ | j) hne
    · exact le_rfl
    · exact le_rfl
    · exact hs0 t ht i
    · exact hoff i j fun h => hne (congrArg some h)
  · rintro t ht (_ | i)
    · simp only [hK', hq', Option.elim_none, zero_mul, Finset.sum_const_zero]
      exact hasDerivWithinAt_const _ _ _
    · simp only [hK', hq', Fintype.sum_option, Option.elim_none, Option.elim_some, mul_one]
      rw [add_comm]
      exact hq t ht i
  · rintro (_ | i)
    · exact zero_le_one
    · exact h0 i

end PhysicsMath.Mathematics
