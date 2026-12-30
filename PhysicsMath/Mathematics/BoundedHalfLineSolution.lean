module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The bounded solutions of `u'' + c u' - u = 0` on a half line

The characteristic polynomial `l² + c l - 1` has one positive and one negative root, and the only
solutions that stay bounded as `t → ∞` are the multiples of the decaying exponential. Pure
mathematics; no physical assumption is used.

## Main results
- `eq_mul_exp_of_bounded`: `u t = u 0 e^{l t}` and `u' 0 = l u 0` with the negative root `l`
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

/-- The negative root `(-c - √(c² + 4)) / 2` of `l² + c l - 1`. -/
noncomputable def decayRoot (c : ℝ) : ℝ := (-c - √(c ^ 2 + 4)) / 2

theorem decayRoot_neg (c : ℝ) : decayRoot c < 0 := by
  have h : |c| < √(c ^ 2 + 4) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg c) (lt_add_of_pos_right _ four_pos)
  have h2 := neg_abs_le c
  unfold decayRoot
  linarith

theorem decayRoot_sq (c : ℝ) : decayRoot c ^ 2 + c * decayRoot c - 1 = 0 := by
  have h := sq_sqrt (show (0 : ℝ) ≤ c ^ 2 + 4 by positivity)
  unfold decayRoot
  linear_combination h / 4

/-- **A bounded solution on a half line decays**: if `u'' + c u' - u = 0` for `t > 0`, with `u` and
`u'` continuous at `0`, and `u` is bounded, then `u t = u 0 e^{l t}` with the negative root `l`,
and `u' 0 = l u 0`. -/
theorem eq_mul_exp_of_bounded {c M : ℝ} {u u' : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hu' : ContinuousOn u' (Ici 0)) (h1 : ∀ t, 0 < t → HasDerivAt u (u' t) t)
    (h2 : ∀ t, 0 < t → HasDerivAt u' (u t - c * u' t) t) (hM : ∀ t, 0 ≤ t → |u t| ≤ M) :
    (∀ t, 0 ≤ t → u t = u 0 * exp (decayRoot c * t)) ∧ u' 0 = decayRoot c * u 0 := by
  set l := decayRoot c with hl
  have hl0 : l < 0 := decayRoot_neg c
  have hroot : l ^ 2 + c * l - 1 = 0 := decayRoot_sq c
  set k := -c - l with hk
  have hk0 : 0 < k := by
    have : l * k = -1 := by
      rw [hk]
      linear_combination -hroot
    by_contra h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hl0.le (not_lt.1 h)]
  have hexp : ∀ a t : ℝ, HasDerivAt (fun t => exp (a * t)) (exp (a * t) * a) t := fun a t => by
    simpa using ((hasDerivAt_id t).const_mul a).exp
  -- a function with derivative zero on `(0, ∞)` and continuous on `[0, ∞)` is constant
  have hconst : ∀ g : ℝ → ℝ, ContinuousOn g (Ici 0) → (∀ t, 0 < t → HasDerivAt g 0 t) →
      ∀ t, 0 ≤ t → g t = g 0 := by
    intro g hg hd t ht
    rcases ht.eq_or_lt with rfl | ht
    · rfl
    obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) ht
      (hg.mono Icc_subset_Ici_self) fun s hs => hd s hs.1
    rw [eq_comm, div_eq_zero_iff, sub_zero] at e
    exact sub_eq_zero.1 (e.resolve_right ht.ne')
  set q : ℝ → ℝ := fun t => u' t - l * u t with hq
  have hqsol : ∀ t, 0 ≤ t → q t = q 0 * exp (k * t) := by
    intro t ht
    have h := hconst (fun t => q t * exp (-k * t))
      ((hu'.sub (continuousOn_const.mul hu)).mul (by fun_prop)) (fun s hs => by
        refine (((h2 s hs).sub ((h1 s hs).const_mul l)).mul (hexp (-k) s)).congr_deriv ?_
        simp only [Pi.sub_apply, hk]
        linear_combination u s * exp (-(-c - l) * s) * (-hroot)) t ht
    simp only [mul_zero, exp_zero, mul_one] at h
    rw [← h, mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
  have hkl : 0 < k - l := by linarith
  have husol : ∀ t, 0 ≤ t →
      u t = (u 0 - q 0 / (k - l)) * exp (l * t) + q 0 / (k - l) * exp (k * t) := by
    intro t ht
    have h := hconst (fun t => u t * exp (-l * t) - q 0 / (k - l) * exp ((k - l) * t))
      ((hu.mul (by fun_prop)).sub (by fun_prop)) (fun s hs => by
        refine (((h1 s hs).mul (hexp (-l) s)).sub
          ((hexp (k - l) s).const_mul (q 0 / (k - l)))).congr_deriv ?_
        have hs' := hqsol s hs.le
        have e : exp ((k - l) * s) = exp (k * s) * exp (-l * s) := by
          rw [← exp_add]
          ring_nf
        have hB : q 0 / (k - l) * (k - l) = q 0 := div_mul_cancel₀ _ hkl.ne'
        have hs'' : u' s - l * u s = q 0 * exp (k * s) := hs'
        rw [e]
        linear_combination exp (-l * s) * hs'' - exp (k * s) * exp (-l * s) * hB) t ht
    simp only [mul_zero, exp_zero, mul_one] at h
    have e : exp (-l * t) * exp (l * t) = 1 := by
      rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
    have e' : exp ((k - l) * t) * exp (l * t) = exp (k * t) := by
      rw [← exp_add]
      ring_nf
    linear_combination exp (l * t) * h - u t * e + q 0 / (k - l) * e'
  have hq0 : q 0 = 0 := by
    by_contra hne
    set B := q 0 / (k - l) with hB
    have hB0 : B ≠ 0 := div_ne_zero hne hkl.ne'
    -- the growing exponential would make `u` unbounded
    obtain ⟨t, ht, htM⟩ : ∃ t, 0 ≤ t ∧ M + |u 0 - B| < |B| * exp (k * t) := by
      have h := (tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hk0)).const_mul_atTop
        (abs_pos.2 hB0)
      obtain ⟨t, h1, h2⟩ := ((h.eventually_gt_atTop (M + |u 0 - B|)).and
        (Filter.eventually_ge_atTop 0)).exists
      exact ⟨t, h2, h1⟩
    have hle : exp (l * t) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hl0.le ht)
    have h3 : |B * exp (k * t)| ≤ |u t| + |(u 0 - B) * exp (l * t)| := by
      have e : B * exp (k * t) = u t - (u 0 - B) * exp (l * t) := by
        rw [husol t ht]
        ring
      rw [e]
      exact abs_sub _ _
    have h4 : |(u 0 - B) * exp (l * t)| ≤ |u 0 - B| := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) hle
    rw [abs_mul, abs_of_pos (exp_pos _)] at h3
    linarith [hM t ht]
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [husol t ht, hq0, zero_div, sub_zero, zero_mul, add_zero]
  · simpa [hq, sub_eq_zero] using hq0

end PhysicsMath.Mathematics
