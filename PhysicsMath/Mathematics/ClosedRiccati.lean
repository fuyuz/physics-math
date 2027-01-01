module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Order.Compact

/-!
# Closed solutions of a Riccati equation in the upper half-plane

Let `k > 0` and `M > 0` be functions on `[0, ℓ]`. The logarithmic derivative `r = v/u` of a solution
of `u' = k v`, `v' = -k v + z M u` solves the equation of Riccati `r' = z M - k (r + r²)`. This file
is about its solutions with values in the upper half-plane that return to their initial value,
`r ℓ = r 0`, for an exponent `z` in the upper half-plane.

For two exponents the solutions satisfy the inequality of Schwarz and Pick at every point:
`|r₁ - r₂|² Im z₁ Im z₂ ≤ |z₁ - z₂|² Im r₁ Im r₂`. So there is at most one solution for every `z`.
The proof looks at the maximum of `|r₁ - r₂|² / (Im r₁ Im r₂)` on the interval. The same argument
gives Julia's inequality `|r|² Im z ≤ c |z|² Im r` if `M ≤ c k`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `IsClosedRiccati ℓ k M z r`

## Main results
- `normSq_le_of_closed`: **a closed solution of `E' = h - b E` is bounded by a closed solution of
  `Y' = g - 2 Re b Y`**
- `IsClosedRiccati.normSq_sub_mul_im_le`: **the inequality of Schwarz and Pick**
- `IsClosedRiccati.unique`: there is at most one solution
- `IsClosedRiccati.normSq_mul_im_le`: Julia's inequality at `z = 0`
-/

@[expose] public section

open Complex Set Filter
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

/-- At a maximum over `[0, ℓ]` that is not at the left end the derivative is not negative. -/
private theorem deriv_nonneg_of_max {f : ℝ → ℝ} {f' ℓ x₀ : ℝ} (h0 : 0 < x₀) (h1 : x₀ ≤ ℓ)
    (hf : HasDerivAt f f' x₀) (hm : ∀ x ∈ Icc 0 ℓ, f x ≤ f x₀) : 0 ≤ f' := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono x₀ fun x (hx : x ∈ Iio x₀) => ne_of_lt hx)
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT h0] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (hm x ⟨hx.1.le, hx.2.le.trans h1⟩))
    (sub_nonpos.2 hx.2.le)

private theorem hasDerivAt_re {r : ℝ → ℂ} {r' : ℂ} {x : ℝ} (h : HasDerivAt r r' x) :
    HasDerivAt (fun y => (r y).re) r'.re x :=
  reCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_im {r : ℝ → ℂ} {r' : ℂ} {x : ℝ} (h : HasDerivAt r r' x) :
    HasDerivAt (fun y => (r y).im) r'.im x :=
  imCLM.hasFDerivAt.comp_hasDerivAt x h

/-- A differentiable function on `[0, ℓ]` with equal values at the two ends attains its maximum at
a point where its derivative is not negative. -/
private theorem exists_max_deriv_nonneg {f f' : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hf : ∀ x ∈ Icc 0 ℓ, HasDerivAt f (f' x) x) (hc : f ℓ = f 0) :
    ∃ x₀ ∈ Icc 0 ℓ, 0 ≤ f' x₀ ∧ ∀ x ∈ Icc 0 ℓ, f x ≤ f x₀ := by
  obtain ⟨x₁, hx₁, hm₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hℓ.le)
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  -- the maximum is not only at the left end
  obtain ⟨x₀, h0, h1, hm⟩ : ∃ x₀, 0 < x₀ ∧ x₀ ≤ ℓ ∧ ∀ x ∈ Icc 0 ℓ, f x ≤ f x₀ := by
    rcases hx₁.1.eq_or_lt with h2 | h2
    · refine ⟨ℓ, hℓ, le_rfl, fun x hx => (hm₁ hx).trans_eq ?_⟩
      rw [← h2, hc]
    · exact ⟨x₁, h2, hx₁.2, fun x hx => hm₁ hx⟩
  exact ⟨x₀, ⟨h0.le, h1⟩, deriv_nonneg_of_max h0 h1 (hf x₀ ⟨h0.le, h1⟩) hm, hm⟩

/-- The algebra at the maximum: `|e|² γ ≤ 2 Re (ē η) y` and `4 |η|² y ≤ C γ²` give
`|e|² ≤ C y`. -/
private theorem normSq_le_of_mul_le {e η : ℂ} {y γ C : ℝ} (hy : 0 < y) (hγ : 0 < γ)
    (h₁ : normSq e * γ ≤ 2 * (e.re * η.re + e.im * η.im) * y)
    (h₂ : 4 * normSq η * y ≤ C * γ ^ 2) : normSq e ≤ C * y := by
  set n := normSq e with hn
  have h6 : (e.re * η.re + e.im * η.im) ^ 2 ≤ n * normSq η := by
    rw [hn, normSq_apply, normSq_apply]
    nlinarith [sq_nonneg (e.re * η.im - e.im * η.re)]
  have hn0 : 0 ≤ n := normSq_nonneg e
  have hC : 0 ≤ C * γ ^ 2 := le_trans (by have := normSq_nonneg η; positivity) h₂
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ 2
  rcases hn0.eq_or_lt with h7 | h7
  · rw [← h7]
    exact mul_nonneg (nonneg_of_mul_nonneg_left hC hγ2) hy.le
  · have h8 : (n * γ) ^ 2 ≤ n * (C * y) * γ ^ 2 :=
      calc (n * γ) ^ 2 ≤ (2 * (e.re * η.re + e.im * η.im) * y) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h₁ 2
        _ = 4 * y ^ 2 * (e.re * η.re + e.im * η.im) ^ 2 := by ring
        _ ≤ 4 * y ^ 2 * (n * normSq η) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = n * y * (4 * normSq η * y) := by ring
        _ ≤ n * y * (C * γ ^ 2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = n * (C * y) * γ ^ 2 := by ring
    rw [mul_pow] at h8
    have h9 := le_of_mul_le_mul_right h8 hγ2
    rw [pow_two] at h9
    exact le_of_mul_le_mul_left h9 h7

/-- **A comparison of closed solutions.** Let `E' = h - b E` and `Y' = g - 2 Re b Y` with `Y > 0`
and `g > 0` on `[0, ℓ]`, and let both functions return to their initial values. If
`4 |h|² Y ≤ C g²`, then `|E|² ≤ C Y`. -/
theorem normSq_le_of_closed {E h b : ℝ → ℂ} {Y g : ℝ → ℝ} {ℓ C : ℝ} (hℓ : 0 < ℓ)
    (hE : ∀ x ∈ Icc 0 ℓ, HasDerivAt E (h x - b x * E x) x)
    (hY : ∀ x ∈ Icc 0 ℓ, HasDerivAt Y (g x - 2 * (b x).re * Y x) x)
    (hY0 : ∀ x ∈ Icc 0 ℓ, 0 < Y x) (hg : ∀ x ∈ Icc 0 ℓ, 0 < g x)
    (hEc : E ℓ = E 0) (hYc : Y ℓ = Y 0)
    (hh : ∀ x ∈ Icc 0 ℓ, 4 * normSq (h x) * Y x ≤ C * g x ^ 2) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    normSq (E x) ≤ C * Y x := by
  have hN : ∀ x ∈ Icc 0 ℓ, HasDerivAt (fun x => normSq (E x))
      (2 * ((E x).re * (h x - b x * E x).re + (E x).im * (h x - b x * E x).im)) x := fun x hx => by
    have h1 := hasDerivAt_re (hE x hx)
    have h2 := hasDerivAt_im (hE x hx)
    simp only [normSq_apply]
    exact ((h1.mul h1).add (h2.mul h2)).congr_deriv (by ring)
  obtain ⟨x₀, hx₀, h2, hm⟩ := exists_max_deriv_nonneg hℓ
    (fun x hx => (hN x hx).div (hY x hx) (hY0 x hx).ne')
    (show normSq (E ℓ) / Y ℓ = normSq (E 0) / Y 0 by rw [hEc, hYc])
  have hY1 := hY0 x₀ hx₀
  have h4 := (le_div_iff₀ (pow_pos hY1 2)).1 h2
  rw [zero_mul] at h4
  suffices h5 : normSq (E x₀) ≤ C * Y x₀ from
    (div_le_iff₀ (hY0 x hx)).1 ((hm x hx).trans ((div_le_iff₀ hY1).2 h5))
  refine normSq_le_of_mul_le hY1 (hg x₀ hx₀) ?_ (hh x₀ hx₀)
  have h6 := normSq_apply (E x₀)
  simp only [sub_re, sub_im, mul_re, mul_im] at h4
  rw [h6] at h4 ⊢
  linarith

/-- **A closed solution of the Riccati equation** `r' = z M - k (r + r²)` on `[0, ℓ]` with values in
the upper half-plane. -/
structure IsClosedRiccati (ℓ : ℝ) (k M : ℝ → ℝ) (z : ℂ) (r : ℝ → ℂ) : Prop where
  im_pos : ∀ x ∈ Icc 0 ℓ, 0 < (r x).im
  hasDerivAt : ∀ x ∈ Icc 0 ℓ, HasDerivAt r (z * M x - k x * (r x + r x ^ 2)) x
  closed : r ℓ = r 0

namespace IsClosedRiccati

variable {ℓ : ℝ} {k M : ℝ → ℝ} {z z₁ z₂ : ℂ} {r r₁ r₂ : ℝ → ℂ}

theorem continuousOn (h : IsClosedRiccati ℓ k M z r) : ContinuousOn r (Icc 0 ℓ) := fun x hx =>
  (h.hasDerivAt x hx).continuousAt.continuousWithinAt

/-- The imaginary part of the equation. -/
theorem hasDerivAt_im (h : IsClosedRiccati ℓ k M z r) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    HasDerivAt (fun x => (r x).im) (z.im * M x - k x * (1 + 2 * (r x).re) * (r x).im) x := by
  refine (Mathematics.hasDerivAt_im (h.hasDerivAt x hx)).congr_deriv ?_
  simp only [sub_im, mul_im, add_im, ofReal_re, ofReal_im, mul_zero, zero_add, zero_mul, add_zero,
    pow_two]
  ring

/-- The product of the imaginary parts of two solutions. -/
theorem hasDerivAt_im_mul_im (h₁ : IsClosedRiccati ℓ k M z₁ r₁) (h₂ : IsClosedRiccati ℓ k M z₂ r₂)
    {x : ℝ} (hx : x ∈ Icc 0 ℓ) : HasDerivAt (fun x => (r₁ x).im * (r₂ x).im)
      (M x * (z₁.im * (r₂ x).im + z₂.im * (r₁ x).im)
        - 2 * (k x * (1 + r₁ x + r₂ x)).re * ((r₁ x).im * (r₂ x).im)) x := by
  refine ((h₁.hasDerivAt_im hx).mul (h₂.hasDerivAt_im hx)).congr_deriv ?_
  simp only [re_ofReal_mul, add_re, one_re]
  ring

/-- **The comparison with the product of the imaginary parts of two solutions**: if
`E' = h - k (1 + r₁ + r₂) E` and `|h|² ≤ C Im z₁ Im z₂ M²`, then `|E|² ≤ C Im r₁ Im r₂`. -/
theorem normSq_le_mul (h₁ : IsClosedRiccati ℓ k M z₁ r₁) (h₂ : IsClosedRiccati ℓ k M z₂ r₂)
    (hℓ : 0 < ℓ) (hM : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) {E h : ℝ → ℂ}
    {C : ℝ} (hE : ∀ x ∈ Icc 0 ℓ, HasDerivAt E (h x - k x * (1 + r₁ x + r₂ x) * E x) x)
    (hEc : E ℓ = E 0) (hh : ∀ x ∈ Icc 0 ℓ, normSq (h x) ≤ C * (z₁.im * z₂.im) * M x ^ 2) {x : ℝ}
    (hx : x ∈ Icc 0 ℓ) : normSq (E x) ≤ C * ((r₁ x).im * (r₂ x).im) := by
  refine normSq_le_of_closed hℓ hE (fun x hx => h₁.hasDerivAt_im_mul_im h₂ hx)
    (fun x hx => mul_pos (h₁.im_pos x hx) (h₂.im_pos x hx)) (fun x hx => ?_) hEc
    (by rw [h₁.closed, h₂.closed]) (fun x hx => ?_) hx
  · have := hM x hx
    have := h₁.im_pos x hx
    have := h₂.im_pos x hx
    positivity
  · have h3 := hM x hx
    have h4 := h₁.im_pos x hx
    have h5 := h₂.im_pos x hx
    have h6 : 0 ≤ C := nonneg_of_mul_nonneg_left (b := z₁.im * z₂.im * M x ^ 2)
      (by rw [← mul_assoc]; exact (normSq_nonneg _).trans (hh x hx)) (by positivity)
    calc 4 * normSq (h x) * ((r₁ x).im * (r₂ x).im)
        ≤ 4 * (C * (z₁.im * z₂.im) * M x ^ 2) * ((r₁ x).im * (r₂ x).im) := by
          gcongr
          exact hh x hx
      _ = C * M x ^ 2 * (4 * (z₁.im * (r₂ x).im) * (z₂.im * (r₁ x).im)) := by ring
      _ ≤ C * M x ^ 2 * (z₁.im * (r₂ x).im + z₂.im * (r₁ x).im) ^ 2 :=
          mul_le_mul_of_nonneg_left (four_mul_le_sq_add _ _) (by positivity)
      _ = _ := by ring

/-- **The inequality of Schwarz and Pick** for the closed solutions, at every point. -/
theorem normSq_sub_mul_im_le (h₁ : IsClosedRiccati ℓ k M z₁ r₁) (h₂ : IsClosedRiccati ℓ k M z₂ r₂)
    (hℓ : 0 < ℓ) (hM : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) {x : ℝ}
    (hx : x ∈ Icc 0 ℓ) :
    normSq (r₁ x - r₂ x) * (z₁.im * z₂.im) ≤ normSq (z₁ - z₂) * ((r₁ x).im * (r₂ x).im) := by
  have hzz := mul_pos hz₁ hz₂
  have h3 := h₁.normSq_le_mul h₂ hℓ hM hz₁ hz₂ (E := fun x => r₁ x - r₂ x)
    (h := fun x => (z₁ - z₂) * M x) (C := normSq (z₁ - z₂) / (z₁.im * z₂.im))
    (fun x hx => ((h₁.hasDerivAt x hx).sub (h₂.hasDerivAt x hx)).congr_deriv (by ring))
    (by rw [h₁.closed, h₂.closed]) (fun x _ => by
      rw [div_mul_cancel₀ _ hzz.ne', normSq_mul, normSq_ofReal, ← pow_two]) hx
  rwa [div_mul_eq_mul_div, le_div_iff₀ hzz] at h3

/-- The inequality of Schwarz and Pick with bounds of the heights of the two solutions and of the
product of the heights of the two exponents. -/
theorem normSq_sub_le (h₁ : IsClosedRiccati ℓ k M z₁ r₁) (h₂ : IsClosedRiccati ℓ k M z₂ r₂)
    (hℓ : 0 < ℓ) (hM : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    {c Y₁ Y₂ x : ℝ} (hx : x ∈ Icc 0 ℓ) (hc : 0 < c) (hcz : c ≤ z₁.im * z₂.im)
    (hY₁ : (r₁ x).im ≤ Y₁) (hY₂ : (r₂ x).im ≤ Y₂) :
    normSq (r₁ x - r₂ x) ≤ normSq (z₁ - z₂) * (Y₁ * Y₂) / c := by
  rw [le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left hcz (normSq_nonneg _)).trans
    ((h₁.normSq_sub_mul_im_le h₂ hℓ hM hz₁ hz₂ hx).trans
      (mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _)))
  exact mul_le_mul hY₁ hY₂ (h₂.im_pos x hx).le ((h₁.im_pos x hx).le.trans hY₁)

/-- **There is at most one closed solution.** -/
theorem unique (h₁ : IsClosedRiccati ℓ k M z r₁) (h₂ : IsClosedRiccati ℓ k M z r₂) (hℓ : 0 < ℓ)
    (hM : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hz : 0 < z.im) {x : ℝ} (hx : x ∈ Icc 0 ℓ) : r₁ x = r₂ x := by
  have h3 := h₁.normSq_sub_mul_im_le h₂ hℓ hM hz hz hx
  rw [sub_self, normSq_zero, zero_mul] at h3
  exact sub_eq_zero.1 (normSq_eq_zero.1
    (le_antisymm (nonpos_of_mul_nonpos_left h3 (mul_pos hz hz)) (normSq_nonneg _)))

/-- **Julia's inequality** at `z = 0`, where the closed solution is `0`. -/
theorem normSq_mul_im_le (h : IsClosedRiccati ℓ k M z r) (hℓ : 0 < ℓ)
    (hM : ∀ x ∈ Icc 0 ℓ, 0 < M x) (hk : ∀ x ∈ Icc 0 ℓ, 0 < k x) (hz : 0 < z.im) {c : ℝ}
    (hc : ∀ x ∈ Icc 0 ℓ, M x ≤ c * k x) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    normSq (r x) * z.im ≤ c * normSq z * (r x).im := by
  have h1 := normSq_le_of_closed (E := r) (h := fun x => z * M x) (b := fun x => k x * (1 + r x))
    (Y := fun x => (r x).im) (g := fun x => z.im * M x + k x * (r x).im)
    (C := c * normSq z / z.im) hℓ
    (fun x hx => (h.hasDerivAt x hx).congr_deriv (by ring))
    (fun x hx => (h.hasDerivAt_im hx).congr_deriv (by
      simp only [re_ofReal_mul, add_re, one_re]
      ring)) h.im_pos (fun x hx => ?_) h.closed (by rw [h.closed]) (fun x hx => ?_) hx
  · rwa [div_mul_eq_mul_div, le_div_iff₀ hz] at h1
  · have := hM x hx
    have := hk x hx
    have := h.im_pos x hx
    positivity
  · have h3 := hM x hx
    have h4 := hk x hx
    have h5 := h.im_pos x hx
    have h6 := normSq_nonneg z
    have h7 : 0 < c := pos_of_mul_pos_left (h3.trans_le (hc x hx)) h4.le
    rw [normSq_mul, normSq_ofReal]
    calc 4 * (normSq z * (M x * M x)) * (r x).im
        ≤ 4 * (normSq z * (M x * (c * k x))) * (r x).im := by
          gcongr
          exact hc x hx
      _ = c * normSq z / z.im * (4 * (z.im * M x) * (k x * (r x).im)) := by
          field_simp
      _ ≤ c * normSq z / z.im * (z.im * M x + k x * (r x).im) ^ 2 :=
          mul_le_mul_of_nonneg_left (four_mul_le_sq_add _ _) (by positivity)

end IsClosedRiccati

end PhysicsMath.Mathematics
