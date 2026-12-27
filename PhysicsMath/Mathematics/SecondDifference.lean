module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor

/-!
# The symmetric second difference

`g (h) + g (-h) - 2 g (0)` approximates `h² g''(0)`. Pure analysis; no physical assumption is used.

## Main results
- `abs_second_difference_sub_le`: the error is at most `M h⁴ / 12` if `|g''''| ≤ M`
- `tendsto_second_difference`: for `C²` functions the difference quotient tends to `g''(0)`
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace PhysicsMath.Mathematics

/-- A function with `f 0 = 0` and `f' ≥ 0`-bounds: if `|f'| ≤ C h^n` on `h ≥ 0`, then
`|f h| ≤ C h^(n+1) / (n+1)`. -/
theorem abs_le_of_abs_deriv_le_pow {f f' : ℝ → ℝ} {C : ℝ} {n : ℕ} (hf : ∀ h, HasDerivAt f (f' h) h)
    (h0 : f 0 = 0) (hb : ∀ h, 0 ≤ h → |f' h| ≤ C * h ^ n) {h : ℝ} (hh : 0 ≤ h) :
    |f h| ≤ C * h ^ (n + 1) / (n + 1) := by
  have hpow : ∀ t : ℝ, HasDerivAt (fun s => C * s ^ (n + 1) / (n + 1)) (C * t ^ n) t := by
    intro t
    have h := ((hasDerivAt_pow (n + 1) t).const_mul C).div_const (n + 1 : ℝ)
    have e : C * (((n + 1 : ℕ) : ℝ) * t ^ (n + 1 - 1)) / (n + 1) = C * t ^ n := by
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    rwa [e] at h
  have hmono : ∀ ε : ℝ, |ε| = 1 →
      MonotoneOn (fun t => C * t ^ (n + 1) / (n + 1) - ε * f t) (Ici 0) := by
    intro ε hε
    have hd : ∀ t, HasDerivAt (fun s => C * s ^ (n + 1) / (n + 1) - ε * f s)
        (C * t ^ n - ε * f' t) t := fun t => (hpow t).sub ((hf t).const_mul ε)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have h1 : ε * f' t ≤ C * t ^ n := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hε, one_mul]
      exact hb t ht.le
    linarith
  have key : ∀ ε : ℝ, |ε| = 1 → ε * f h ≤ C * h ^ (n + 1) / (n + 1) := by
    intro ε hε
    have := hmono ε hε (self_mem_Ici (a := (0 : ℝ))) hh hh
    simp only [h0, mul_zero, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div] at this
    linarith
  rw [abs_le]
  constructor
  · have := key (-1) (by simp)
    linarith
  · have := key 1 abs_one
    linarith

/-- The symmetric second difference of a `C²` function and its derivative. -/
theorem hasDerivAt_add_neg {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (h : ℝ) :
    HasDerivAt (fun s => g s + g (-s)) (g' h - g' (-h)) h := by
  have h2 := (hg (-h)).comp h (hasDerivAt_neg h)
  rw [mul_neg_one] at h2
  exact (hg h).add h2

/-- `|g h + g (-h) - 2 g 0| ≤ M h²` if the second derivative is bounded by `M`. -/
theorem abs_second_difference_le {g g₁ g₂ : ℝ → ℝ} {M h : ℝ} (hg : ∀ x, HasDerivAt g (g₁ x) x)
    (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x) (hM : ∀ x, |g₂ x| ≤ M) (hh : 0 ≤ h) :
    |g h + g (-h) - 2 * g 0| ≤ M * h ^ 2 := by
  have d : ∀ s, HasDerivAt (fun s => g s + g (-s) - 2 * g 0) (g₁ s - g₁ (-s)) s := fun s =>
    (hasDerivAt_add_neg hg s).sub_const _
  have d₁ : ∀ s, HasDerivAt (fun s => g₁ s - g₁ (-s)) (g₂ s + g₂ (-s)) s := by
    intro s
    have h := (hg₁ s).sub ((hg₁ (-s)).comp s (hasDerivAt_neg s))
    rw [mul_neg_one, sub_neg_eq_add] at h
    exact h
  have b₁ : ∀ s, 0 ≤ s → |g₁ s - g₁ (-s)| ≤ 2 * M * s ^ 1 := by
    intro s hs
    have h := abs_le_of_abs_deriv_le_pow (C := 2 * M) (n := 0) d₁ (by simp) (fun t _ => by
      rw [pow_zero, mul_one, two_mul]
      exact (abs_add_le _ _).trans (add_le_add (hM t) (hM (-t)))) hs
    simpa using h
  have key := abs_le_of_abs_deriv_le_pow d (by simp [two_mul]) b₁ hh
  have e : 2 * M * h ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) = M * h ^ 2 := by
    push_cast
    ring
  rwa [e] at key

/-- If `g` has the derivatives `g₁` and `g₂` and `|g₂ h + g₂ (-h) - 2 g₂ 0| ≤ C h^n`, then the
symmetric second difference of `g` differs from `h² g₂ 0` by at most `C h^(n+2) / ((n+1)(n+2))`. -/
theorem abs_second_difference_sub_le_of_deriv {g g₁ g₂ : ℝ → ℝ} {C : ℝ} {n : ℕ}
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hb : ∀ h, 0 ≤ h → |g₂ h + g₂ (-h) - 2 * g₂ 0| ≤ C * h ^ n) (h : ℝ) :
    |g h + g (-h) - 2 * g 0 - h ^ 2 * g₂ 0| ≤ C * |h| ^ (n + 2) / ((n + 1) * (n + 2)) := by
  -- the left-hand side is even in `h`
  wlog hh : 0 ≤ h generalizing h with H
  · have := H (-h) (by linarith)
    rw [neg_neg, abs_neg, neg_sq, add_comm (g (-h))] at this
    exact this
  rw [abs_of_nonneg hh]
  set F : ℝ → ℝ := fun s => g s + g (-s) - 2 * g 0 - s ^ 2 * g₂ 0 with hF
  set F₁ : ℝ → ℝ := fun s => g₁ s - g₁ (-s) - 2 * s * g₂ 0 with hF₁
  have d : ∀ s, HasDerivAt F (F₁ s) s := by
    intro s
    have h := ((hasDerivAt_add_neg hg s).sub_const (2 * g 0)).sub
      ((hasDerivAt_pow 2 s).mul_const (g₂ 0))
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact h
  have d₁ : ∀ s, HasDerivAt F₁ (g₂ s + g₂ (-s) - 2 * g₂ 0) s := by
    intro s
    have h1 := (hg₁ (-s)).comp s (hasDerivAt_neg s)
    have h := ((hg₁ s).sub h1).sub (((hasDerivAt_id s).const_mul 2).mul_const (g₂ 0))
    have e : g₂ s - g₂ (-s) * -1 - 2 * 1 * g₂ 0 = g₂ s + g₂ (-s) - 2 * g₂ 0 := by ring
    rw [e] at h
    exact h
  have b₁ : ∀ s, 0 ≤ s → |F₁ s| ≤ C / (n + 1) * s ^ (n + 1) := by
    intro s hs
    have h := abs_le_of_abs_deriv_le_pow d₁ (by simp [hF₁]) hb hs
    rwa [div_mul_eq_mul_div]
  have hF' := abs_le_of_abs_deriv_le_pow d (by simp [hF, two_mul]) b₁ hh
  have e : C / (n + 1) * h ^ (n + 1 + 1) / ((n + 1 : ℕ) + 1)
      = C * h ^ (n + 2) / ((n + 1) * (n + 2)) := by
    push_cast
    field_simp
    ring
  rwa [e] at hF'

/-- **Error of the symmetric second difference**: `|g h + g (-h) - 2 g 0 - h² g''(0)| ≤ M h⁴ / 12`
for a `C⁴` function with `|g''''| ≤ M`. -/
theorem abs_second_difference_sub_le {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 4 g)
    (hM : ∀ s, |iteratedDeriv 4 g s| ≤ M) (h : ℝ) :
    |g h + g (-h) - 2 * g 0 - h ^ 2 * iteratedDeriv 2 g 0| ≤ M * h ^ 4 / 12 := by
  have d : ∀ k : ℕ, k < 4 → ∀ x, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
    intro k hk x
    have h := (hg.differentiable_iteratedDeriv k (by exact_mod_cast hk)) x
    rw [iteratedDeriv_succ]
    exact h.hasDerivAt
  have d0 : ∀ x, HasDerivAt g (iteratedDeriv 1 g x) x := by
    simpa only [iteratedDeriv_zero] using d 0 (by norm_num)
  have h4 : ∀ h, 0 ≤ h → |iteratedDeriv 2 g h + iteratedDeriv 2 g (-h)
      - 2 * iteratedDeriv 2 g 0| ≤ M * h ^ 2 := fun h hh =>
    abs_second_difference_le (d 2 (by norm_num)) (d 3 (by norm_num)) hM hh
  have key := abs_second_difference_sub_le_of_deriv d0 (d 1 (by norm_num)) h4 h
  have e : M * |h| ^ (2 + 2) / (((2 : ℕ) + 1) * ((2 : ℕ) + 2)) = M * h ^ 4 / 12 := by
    have : |h| ^ 4 = h ^ 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [show 2 + 2 = 4 from rfl, this]
    push_cast
    ring
  rwa [e] at key

/-- For a `C²` function the symmetric second difference divided by `h²` tends to `g''(0)`. -/
theorem tendsto_second_difference {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Tendsto (fun h => (g h + g (-h) - 2 * g 0) / h ^ 2) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 g 0)) := by
  have hT := taylor_isLittleO_univ (f := g) (x₀ := 0) (n := 2) (by exact_mod_cast hg)
  have hpoly : ∀ x : ℝ, taylorWithinEval g 2 univ 0 x
      = g 0 + x * iteratedDeriv 1 g 0 + x ^ 2 / 2 * iteratedDeriv 2 g 0 := by
    intro x
    rw [taylor_within_apply]
    simp only [iteratedDerivWithin_univ, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial, sub_zero, iteratedDeriv_zero, smul_eq_mul]
    push_cast
    ring
  simp only [hpoly, sub_zero] at hT
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hT' := hT.comp_tendsto hneg
  have hsum := hT.add (hT'.congr_right fun x => by simp)
  have h0 := hsum.tendsto_div_nhds_zero
  have h1 := (h0.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).add_const (iteratedDeriv 2 g 0)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  simp only [Function.comp_apply]
  field_simp
  ring

end PhysicsMath.Mathematics
