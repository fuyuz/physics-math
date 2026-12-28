module

public import PhysicsMath.ClassicalMechanics.Chaos.Logistic

/-!
# The logistic map: the first period doubling

For `r > 3` the logistic map has exactly one orbit of period two,
`x_± = (r + 1 ± √((r+1)(r-3)))/(2r)`. It attracts for `r < 1 + √6` and repels for
`r > 1 + √6`.

## Physical assumptions
The map is a model (`Logistic`), not derived. Time is discrete.

## Main definitions
- `logisticPeriodPlus`, `logisticPeriodMinus`

## Main results
- `isPeriodTwo_logistic_iff`: the only points of period two
- `multiplier_logistic_periodTwo`: the multiplier `4 + 2r - r²`
- `eventually_tendsto_logistic_periodTwo`, `not_tendsto_logistic_periodTwo`: stability of the
  orbit of period two

## Not covered
The further period doublings, Feigenbaum's constants, and the stability at `r = 1 + √6`.

## References
- R. M. May, *Simple mathematical models with very complicated dynamics*, Nature **261**, 459
  (1976)
- M. J. Feigenbaum, *Quantitative universality for a class of nonlinear transformations*, J.
  Stat. Phys. **19**, 25 (1978)
-/

@[expose] public section

open Filter Function Set Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Chaos

variable {r x : ℝ}

/-- The larger point of the orbit of period two. -/
noncomputable def logisticPeriodPlus (r : ℝ) : ℝ := (r + 1 + √((r + 1) * (r - 3))) / (2 * r)

/-- The smaller point of the orbit of period two. -/
noncomputable def logisticPeriodMinus (r : ℝ) : ℝ := (r + 1 - √((r + 1) * (r - 3))) / (2 * r)

private theorem periodTwo_sum_prod (hr : 3 < r) :
    r * (logisticPeriodPlus r + logisticPeriodMinus r) = r + 1
      ∧ r ^ 2 * (logisticPeriodPlus r * logisticPeriodMinus r) = r + 1 := by
  have hr0 : r ≠ 0 := by linarith
  have hs : √((r + 1) * (r - 3)) ^ 2 = (r + 1) * (r - 3) :=
    sq_sqrt (mul_nonneg (by linarith) (by linarith))
  unfold logisticPeriodPlus logisticPeriodMinus
  refine ⟨by field_simp; ring, ?_⟩
  field_simp
  linear_combination -hs

private theorem periodTwo_quadratic (hr : 3 < r) (x : ℝ) :
    r ^ 2 * x ^ 2 - r * (r + 1) * x + (r + 1)
      = r ^ 2 * ((x - logisticPeriodPlus r) * (x - logisticPeriodMinus r)) := by
  obtain ⟨h1, h2⟩ := periodTwo_sum_prod hr
  linear_combination r * x * h1 - h2

/-- The two points are exchanged by the map. -/
theorem logistic_logisticPeriodPlus (hr : 3 < r) :
    logistic r (logisticPeriodPlus r) = logisticPeriodMinus r := by
  have hr0 : r ≠ 0 := by linarith
  obtain ⟨h1, _⟩ := periodTwo_sum_prod hr
  have hq := periodTwo_quadratic hr (logisticPeriodPlus r)
  rw [sub_self, zero_mul, mul_zero] at hq
  refine mul_left_cancel₀ hr0 ?_
  unfold logistic
  linear_combination -hq - h1

theorem logistic_logisticPeriodMinus (hr : 3 < r) :
    logistic r (logisticPeriodMinus r) = logisticPeriodPlus r := by
  have hr0 : r ≠ 0 := by linarith
  obtain ⟨h1, _⟩ := periodTwo_sum_prod hr
  have hq := periodTwo_quadratic hr (logisticPeriodMinus r)
  rw [sub_self, mul_zero, mul_zero] at hq
  refine mul_left_cancel₀ hr0 ?_
  unfold logistic
  linear_combination -hq - h1

theorem logisticPeriodMinus_lt_plus (hr : 3 < r) :
    logisticPeriodMinus r < logisticPeriodPlus r := by
  have h : 0 < √((r + 1) * (r - 3)) := sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  unfold logisticPeriodPlus logisticPeriodMinus
  gcongr
  linarith

/-- **Period doubling**: for `r > 3` the points of period two that are not fixed are exactly the
two points `x_±`. -/
theorem isPeriodTwo_logistic_iff (hr : 3 < r) :
    logistic r (logistic r x) = x ∧ logistic r x ≠ x
      ↔ x = logisticPeriodPlus r ∨ x = logisticPeriodMinus r := by
  have hr0 : r ≠ 0 := by linarith
  have hlt := logisticPeriodMinus_lt_plus hr
  constructor
  · rintro ⟨h2, h1⟩
    have h : -x * (r * x - (r - 1)) * (r ^ 2 * x ^ 2 - r * (r + 1) * x + (r + 1)) = 0 := by
      rw [← logistic_logistic_sub, h2, sub_self]
    have hfix : -x * (r * x - (r - 1)) = logistic r x - x := by
      unfold logistic
      ring
    rw [hfix, periodTwo_quadratic hr] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 hr0)) with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  · rintro (rfl | rfl)
    · rw [logistic_logisticPeriodPlus hr, logistic_logisticPeriodMinus hr]
      exact ⟨rfl, hlt.ne⟩
    · rw [logistic_logisticPeriodMinus hr, logistic_logisticPeriodPlus hr]
      exact ⟨rfl, hlt.ne'⟩

/-- **The multiplier of the orbit of period two** is `4 + 2r - r²`: the derivative of the second
iterate at both of its points. -/
theorem multiplier_logistic_periodTwo (hr : 3 < r) :
    HasDerivAt (logistic r)^[2] (4 + 2 * r - r ^ 2) (logisticPeriodPlus r)
      ∧ HasDerivAt (logistic r)^[2] (4 + 2 * r - r ^ 2) (logisticPeriodMinus r) := by
  obtain ⟨h1, h2⟩ := periodTwo_sum_prod hr
  have hm : r * (1 - 2 * logisticPeriodPlus r) * (r * (1 - 2 * logisticPeriodMinus r))
      = 4 + 2 * r - r ^ 2 := by
    linear_combination -2 * r * h1 + 4 * h2
  have h : ∀ a b : ℝ, logistic r a = b →
      HasDerivAt (logistic r)^[2] (r * (1 - 2 * b) * (r * (1 - 2 * a))) a := by
    intro a b hab
    have h' : HasDerivAt (logistic r ∘ logistic r)
        (r * (1 - 2 * b) * (r * (1 - 2 * a))) a :=
      HasDerivAt.comp a (hab ▸ hasDerivAt_logistic r (logistic r a)) (hasDerivAt_logistic r a)
    exact h'
  constructor
  · exact (h _ _ (logistic_logisticPeriodPlus hr)).congr_deriv (by rw [mul_comm, hm])
  · exact (h _ _ (logistic_logisticPeriodMinus hr)).congr_deriv hm

private theorem isFixedPt_iterate_two_periodTwo (hr : 3 < r) {a : ℝ}
    (ha : a = logisticPeriodPlus r ∨ a = logisticPeriodMinus r) :
    (logistic r)^[2] a = a :=
  ((isPeriodTwo_logistic_iff hr).2 ha).1

/-- **The orbit of period two attracts** for `3 < r < 1 + √6`: every orbit that starts near one of
its points approaches the orbit. -/
theorem eventually_tendsto_logistic_periodTwo (hr : 3 < r) (hr6 : r < 1 + √6) {a : ℝ}
    (ha : a = logisticPeriodPlus r ∨ a = logisticPeriodMinus r) :
    ∀ᶠ x in 𝓝 a, Tendsto (fun n => (logistic r)^[2 * n] x) atTop (𝓝 a) := by
  have hd : HasDerivAt (logistic r)^[2] (4 + 2 * r - r ^ 2) a := by
    rcases ha with rfl | rfl
    · exact (multiplier_logistic_periodTwo hr).1
    · exact (multiplier_logistic_periodTwo hr).2
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have hm : |4 + 2 * r - r ^ 2| < 1 := by
    have h1 : (r - 1) ^ 2 < 6 := by
      rw [← h6]
      exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    rw [abs_lt]
    constructor <;> nlinarith
  simp only [iterate_mul]
  exact eventually_tendsto_iterate_of_abs_deriv_lt_one
    (isFixedPt_iterate_two_periodTwo hr ha) hd hm

/-- **The orbit of period two repels** for `r > 1 + √6`: an orbit tends to it only by hitting
it. -/
theorem not_tendsto_logistic_periodTwo (hr : 1 + √6 < r) {a : ℝ}
    (ha : a = logisticPeriodPlus r ∨ a = logisticPeriodMinus r)
    (hx : Tendsto (fun n => (logistic r)^[2 * n] x) atTop (𝓝 a)) :
    ∃ n, (logistic r)^[2 * n] x = a := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h2 : 2 < √6 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have hr3 : 3 < r := by linarith
  have hd : HasDerivAt (logistic r)^[2] (4 + 2 * r - r ^ 2) a := by
    rcases ha with rfl | rfl
    · exact (multiplier_logistic_periodTwo hr3).1
    · exact (multiplier_logistic_periodTwo hr3).2
  have hm : 1 < |4 + 2 * r - r ^ 2| := by
    have h1 : 6 < (r - 1) ^ 2 := by
      rw [← h6]
      exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    rw [lt_abs]
    right
    nlinarith
  simp only [iterate_mul] at hx ⊢
  exact exists_iterate_eq_of_tendsto_of_one_lt_abs_deriv
    (isFixedPt_iterate_two_periodTwo hr3 ha) hd hm hx

end PhysicsMath.ClassicalMechanics.Chaos
