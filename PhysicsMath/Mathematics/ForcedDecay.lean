module

public import PhysicsMath.Mathematics.ForcedLinearDecay

/-!
# A linear equation with a source that has a limit

A solution of `y' = -k y + f(t)` with `k > 0` and `f(t) → l` tends to `l/k`: the real case of
`ForcedLinearDecay.lean`, shifted by the limit. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_of_hasDerivWithinAt_forced`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **A damped quantity follows its source**: if `y' = -k y + f` with `k > 0` and `f → l`, then
`y → l/k`. -/
theorem tendsto_of_hasDerivWithinAt_forced {y f : ℝ → ℝ} {k l : ℝ} (hk : 0 < k)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (-k * y t + f t) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 l)) : Tendsto y atTop (𝓝 (l / k)) := by
  -- the difference from the limit is a forced complex equation
  have hf0 : Tendsto (fun t => ((f t - l : ℝ) : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' _ _ Complex.ofReal_zero).comp
      (tendsto_sub_nhds_zero_iff.2 hf)
  have h := tendsto_zero_of_forced (z := -k) (by simpa using hk)
    (w := fun t => ((y t - l / k : ℝ) : ℂ)) (f := fun t => ((f t - l : ℝ) : ℂ))
    (fun t ht => ((hy t ht).sub_const (l / k)).ofReal_comp.congr_deriv (by
      have := Complex.ofReal_ne_zero.2 hk.ne'
      push_cast
      field_simp
      ring)) hf0
  have h' := (Complex.continuous_re.tendsto' _ _ Complex.zero_re).comp h
  exact tendsto_sub_nhds_zero_iff.1 (h'.congr fun t => Complex.ofReal_re _)

end PhysicsMath.Mathematics
