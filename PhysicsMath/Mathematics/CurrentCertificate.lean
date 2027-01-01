module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.SlopeCycle

/-!
# A certificate for the cost of turning

A curve `u` in the plane that turns around the origin has at every moment an angular velocity
`Ω > 0`. In the variables `w > 0` and `t = w / Ω` of `SlopeCycle.lean` the angle `θ` is a parameter,
and `dw/dθ = (1 + ρ²) w/t - t (1 + w)`, `dt/dθ ≤ Q(t) = (t - ρ)² + 1`. Here are a function
`V(w, t)` that decreases with `t`, and the inequality that bounds its derivative along every such
curve from below. For a closed curve it gives `Θ² ≤ ρ Λ A`, where `Θ` is the total angle, `A` the
duration and `Λ` the sum of all jumps of `w/t`; see `SlopeCycleCurrent.lean` for polygons. Pure
mathematics; no physical assumption is used.

The function is, up to the factor `1/(1 + ρ²)`,
`V = ρ² w₀ log w - w + ρ (ρ - t) G(w)`, where `G(w) = w - w₀ - w₀ log (w/w₀)` for `w ≥ w₀` and
`G(w) = 0` for `w ≤ w₀`. It depends on the ratio `s ≤ 1` between `Θ/A` and `ρ` through the
number `w₀` and a multiplier `κ`. For `s = 1` these are `w₀ = 1` and `κ = 0`.

## Main definitions
- `excess w₀ w`: the function `G`
- `turnCost ρ s μ w t`: the integrand
- `turnValue ρ w₀ w t`: the function `V`

## Main results
- `hasDerivAt_excess`
- `exists_turn_parameters`: suitable numbers `w₀` and `κ` exist for `0 < ρ ≤ 1` and `0 < s ≤ 1`
- `turnCost_add_nonneg`: **the certificate**
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

/-- The function `w - w₀ - w₀ log (w / w₀)` for `w ≥ w₀`, continued by zero. -/
noncomputable def excess (w₀ w : ℝ) : ℝ := if w ≤ w₀ then 0 else w - w₀ - w₀ * log (w / w₀)

theorem excess_of_le {w₀ w : ℝ} (h : w ≤ w₀) : excess w₀ w = 0 := ite_eq_left h

theorem excess_of_ge {w₀ w : ℝ} (h0 : 0 < w₀) (h : w₀ ≤ w) :
    excess w₀ w = w - w₀ - w₀ * log (w / w₀) := by
  rcases h.eq_or_lt with rfl | h
  · rw [excess_of_le le_rfl, div_self h0.ne', log_one]
    ring
  · exact ite_eq_right h.not_ge

theorem excess_nonneg {w₀ w : ℝ} (h0 : 0 < w₀) : 0 ≤ excess w₀ w := by
  rcases le_total w w₀ with h | h
  · exact (excess_of_le h).ge
  · rw [excess_of_ge h0 h]
    have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (h0.trans_le h) h0)) h0.le
    have h2 : w₀ * (w / w₀ - 1) = w - w₀ := by field_simp
    linarith

theorem hasDerivAt_excess {w₀ w : ℝ} (h0 : 0 < w₀) (hw : 0 < w) :
    HasDerivAt (excess w₀) (max (w - w₀) 0 / w) w := by
  have hr : HasDerivAt (fun x => x - w₀ - w₀ * log (x / w₀)) ((w - w₀) / w) w := by
    refine (((hasDerivAt_id w).sub_const w₀).sub
      ((((hasDerivAt_id w).div_const w₀).log (div_pos hw h0).ne').const_mul w₀)).congr_deriv ?_
    simp only [id_eq]
    field_simp
  have hl : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 w := hasDerivAt_const w 0
  rcases lt_trichotomy w w₀ with h | rfl | h
  · rw [max_eq_right (by linarith), zero_div]
    exact hl.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun x hx => excess_of_le hx.le)
  · rw [sub_self, max_self, zero_div]
    rw [sub_self, zero_div] at hr
    have h1 := (hl.hasDerivWithinAt (s := Iic w)).congr (fun x hx => excess_of_le hx)
      (excess_of_le le_rfl)
    have h2 := (hr.hasDerivWithinAt (s := Ici w)).congr (fun x hx => excess_of_ge h0 hx)
      (excess_of_ge h0 le_rfl)
    have h3 := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3
  · rw [max_eq_left (by linarith)]
    exact hr.congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun x hx => excess_of_ge h0 hx.le)

/-- The estimate for small `s`, with `v = (1 + y) s²/2`. -/
private theorem sq_sub_div_add_le {y v s : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hs : 0 < s)
    (hs1 : s ≤ 1) (hv : v = (1 + y) * s ^ 2 / 2) (hvy : v ≤ y) :
    (y - v) ^ 2 / (y + v) ≤ (1 + y) * (1 - s) ^ 2 := by
  have hv0 : 0 < v := by rw [hv]; positivity
  rw [div_le_iff₀ (by positivity)]
  have h9 : 0 ≤ (1 + y) * (1 - s ^ 2) / 2 - (y - v) := by
    rw [hv]
    linarith
  have h10 : 0 ≤ y - v := sub_nonneg.2 hvy
  have h11 := mul_nonneg h10 h9
  have hs2 := sub_nonneg.2 hs1
  have h12 : 0 ≤ (1 + y) ^ 2 * (1 - s) ^ 2 * s ^ 2
      + (y - v) * ((1 + y) * (1 - s)) * (1 - 3 * s) / 2 := by
    rcases le_total (3 * s) 1 with h13 | h13
    · have := sub_nonneg.2 h13
      positivity
    · have h14 := mul_nonneg (mul_nonneg h9 (by positivity : 0 ≤ (1 + y) * (1 - s)))
        (sub_nonneg.2 h13)
      have h15 : 0 ≤ (1 + y) ^ 2 * (1 - s) ^ 4 := by positivity
      linarith
  have h13 : y + v = y - v + (1 + y) * s ^ 2 := by
    rw [hv]
    ring
  rw [h13]
  linarith

/-- The first condition of the certificate for small `s`. -/
private theorem small_log_bound {y v s w : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hs : 0 < s)
    (hs1 : s ≤ 1) (hv : v = (1 + y) * s ^ 2 / 2) (hvy : v ≤ y) (hw : v ≤ w) :
    0 ≤ (1 + y) * (1 - s) ^ 2 + v * log (w / v) - y * (1 - v / w) := by
  have hv0 : 0 < v := by rw [hv]; positivity
  have hw0 := hv0.trans_le hw
  have e1 : log (w / v) = log (y / v) + log (w / y) := by
    rw [log_div hw0.ne' hv0.ne', log_div hy.ne' hv0.ne', log_div hw0.ne' hy.ne']
    ring
  have h2 := one_sub_inv_le_log_of_pos (div_pos hw0 hy)
  have h3 := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_div hv0).2 hvy))
  rw [add_sub_cancel] at h3
  have h4 : v * (1 - (w / y)⁻¹) = v - y * (v / w) := by
    rw [inv_div]
    ring
  have h5 : v * (2 * (y / v - 1) / (y / v - 1 + 2)) = 2 * v * (y - v) / (y + v) := by
    field_simp
    ring
  have h6 := mul_le_mul_of_nonneg_left h2 hv0.le
  have h7 := mul_le_mul_of_nonneg_left h3 hv0.le
  have h8 := sq_sub_div_add_le hy hy1 hs hs1 hv hvy
  have h9 : 2 * v * (y - v) / (y + v) = y - v - (y - v) ^ 2 / (y + v) := by
    field_simp
    ring
  rw [e1]
  rw [h4] at h6
  rw [h5, h9] at h7
  linarith

/-- **The parameters of the certificate.** -/
theorem exists_turn_parameters {ρ s : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ w₀ κ : ℝ, 0 < w₀ ∧ 0 ≤ κ
      ∧ (∀ w, w₀ ≤ w → 0 ≤ (1 + ρ ^ 2) * κ + w₀ * log (w / w₀) - ρ ^ 2 * (1 - w₀ / w))
      ∧ 2 * ρ ^ 2 * w₀ ≤ (1 + ρ ^ 2) * (1 - κ - 2 * s + 2 * w₀)
      ∧ ∀ w, 0 < w → w ≤ w₀ → 0 ≤ w ^ 2 + w * (1 + w₀ - (1 + ρ ^ 2) * (κ + 2 * s))
        + ρ ^ 2 * ((1 + ρ ^ 2) * s ^ 2 - w₀) := by
  have hy : 0 < ρ ^ 2 := pow_pos hρ 2
  have hy1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  generalize ρ ^ 2 = y at *
  have hlog : ∀ {w₀ w : ℝ}, 0 < w₀ → w₀ ≤ w → 1 - w₀ / w ≤ log (w / w₀) := fun h0 h => by
    have h1 := one_sub_inv_le_log_of_pos (div_pos (h0.trans_le h) h0)
    rwa [inv_div] at h1
  have hnn : ∀ {w₀ w : ℝ}, 0 < w₀ → w₀ ≤ w → 0 ≤ 1 - w₀ / w := fun h0 h =>
    sub_nonneg.2 ((div_le_one (h0.trans_le h)).2 h)
  rcases le_total ((1 + y) * s ^ 2) (2 * y) with h1 | h1
  · -- small `s`
    obtain ⟨v, hv⟩ : ∃ v, v = (1 + y) * s ^ 2 / 2 := ⟨_, rfl⟩
    have hv0 : 0 < v := by rw [hv]; positivity
    have hvy : v ≤ y := by rw [hv]; linarith
    refine ⟨v, (1 - s) ^ 2, hv0, sq_nonneg _, fun w hw => ?_, ?_, fun w hw0 hw => ?_⟩
    · exact small_log_bound hy hy1 hs hs1 hv hvy hw
    · rw [hv]
      exact le_of_eq (by ring)
    · have h2 := mul_nonneg (sub_nonneg.2 (hw.trans hvy)) (sub_nonneg.2 hw)
      refine h2.trans_eq ?_
      rw [hv]
      ring
  rcases le_total y (2 * s - 1) with h2 | h2
  · -- large `s`
    have hv0 : 0 < 2 * s - 1 := by linarith
    refine ⟨2 * s - 1, 0, hv0, le_rfl, fun w hw => ?_, ?_, fun w hw0 hw => ?_⟩
    · have h3 := mul_le_mul_of_nonneg_left (hlog hv0 hw) hv0.le
      have h4 := mul_le_mul_of_nonneg_right h2 (hnn hv0 hw)
      linarith
    · have h3 := mul_nonneg hv0.le (sub_nonneg.2 hy1)
      linarith
    · have h3 : 0 ≤ (w - y * s) ^ 2 + y * (1 - s) ^ 2 := by positivity
      refine h3.trans_eq ?_
      ring
  · -- between them
    refine ⟨y, 0, hy, le_rfl, fun w hw => ?_, ?_, fun w hw0 hw => ?_⟩
    · have h3 := mul_le_mul_of_nonneg_left (hlog hy hw) hy.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + y)
      have h4 := mul_nonneg hy.le (sub_nonneg.2 hy1)
      linarith
    · have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ w * (1 + y))
      have h4 := mul_le_mul_of_nonneg_left h1 hy.le
      have h5 := mul_nonneg (mul_nonneg hw0.le hy.le) (sub_nonneg.2 hy1)
      linarith [sq_nonneg (w - y)]

/-- The integrand of the cost of turning, with respect to the angle. Up to total derivatives it is
`(Ω - s ρ)² - a²` with respect to the time, where `Ω = w/t` and `a = w (t - ρ)/t`. -/
noncomputable def turnCost (ρ s μ w t : ℝ) : ℝ :=
  w * (1 - ρ ^ 2) / t - w * t + 2 * ρ * w - 2 * (s * ρ) + (s * ρ) ^ 2 * t / w - μ * (t - ρ)

/-- The function `V` of the certificate. -/
noncomputable def turnValue (ρ w₀ w t : ℝ) : ℝ :=
  (ρ ^ 2 * w₀ * log w - w + ρ * (ρ - t) * excess w₀ w) / (1 + ρ ^ 2)

/-- The derivative of `turnValue` with respect to the weight. -/
noncomputable def turnValueDeriv (ρ w₀ w t : ℝ) : ℝ :=
  (ρ ^ 2 * w₀ / w - 1 + ρ * (ρ - t) * (max (w - w₀) 0 / w)) / (1 + ρ ^ 2)

/-- **The certificate.** Along every curve the integrand plus the derivative of `V` is not
negative. -/
theorem turnCost_add_nonneg {ρ s w₀ κ w t : ℝ} (hρ : 0 < ρ) (h0 : 0 < w₀) (hκ : 0 ≤ κ)
    (h1 : ∀ w, w₀ ≤ w → 0 ≤ (1 + ρ ^ 2) * κ + w₀ * log (w / w₀) - ρ ^ 2 * (1 - w₀ / w))
    (h2 : 2 * ρ ^ 2 * w₀ ≤ (1 + ρ ^ 2) * (1 - κ - 2 * s + 2 * w₀))
    (h3 : ∀ w, 0 < w → w ≤ w₀ → 0 ≤ w ^ 2 + w * (1 + w₀ - (1 + ρ ^ 2) * (κ + 2 * s))
        + ρ ^ 2 * ((1 + ρ ^ 2) * s ^ 2 - w₀)) (hw : 0 < w) (ht : 0 < t) :
    0 ≤ turnCost ρ s (κ + 2 * s - 2 * w₀) w t
      + turnValueDeriv ρ w₀ w t * ((1 + ρ ^ 2) * w / t - t * (1 + w))
      - ρ * excess w₀ w / (1 + ρ ^ 2) * slopeQuad ρ t := by
  rcases le_total w w₀ with h | h
  · have h4 := div_nonneg (h3 w hw h) (by positivity : 0 ≤ (1 + ρ ^ 2) * w)
    have h5 : 0 ≤ (w₀ - w) * (t - ρ) ^ 2 / t + ρ * κ + t * ((w ^ 2 + w * (1 + w₀
        - (1 + ρ ^ 2) * (κ + 2 * s)) + ρ ^ 2 * ((1 + ρ ^ 2) * s ^ 2 - w₀))
          / ((1 + ρ ^ 2) * w)) :=
      add_nonneg (add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.2 h) (sq_nonneg _)) ht.le)
        (mul_nonneg hρ.le hκ)) (mul_nonneg ht.le h4)
    refine h5.trans_eq ?_
    rw [excess_of_le h, turnCost, turnValueDeriv, max_eq_right (by linarith)]
    field_simp
    ring
  · have h4 := h1 w h
    have h5 : 0 ≤ (w - w₀) / w + w₀ * log (w / w₀) :=
      add_nonneg (div_nonneg (sub_nonneg.2 h) hw.le)
        (mul_nonneg h0.le (log_nonneg ((one_le_div h0).2 h)))
    have h6 : 0 ≤ w * ((1 + ρ ^ 2) * (1 - κ - 2 * s + 2 * w₀) - 2 * ρ ^ 2 * w₀)
        - 2 * ρ ^ 2 * w₀ + ρ ^ 2 * (1 + ρ ^ 2) * s ^ 2 := by
      have h7 := mul_le_mul_of_nonneg_right h (sub_nonneg.2 h2)
      linarith [h3 w₀ h0 le_rfl]
    have h7 : 0 ≤ ρ * ((1 + ρ ^ 2) * κ + w₀ * log (w / w₀) - ρ ^ 2 * (1 - w₀ / w)) / (1 + ρ ^ 2)
        + ρ * (t - ρ) ^ 2 * ((w - w₀) / w + w₀ * log (w / w₀)) / (1 + ρ ^ 2)
        + t * (w * ((1 + ρ ^ 2) * (1 - κ - 2 * s + 2 * w₀) - 2 * ρ ^ 2 * w₀)
          - 2 * ρ ^ 2 * w₀ + ρ ^ 2 * (1 + ρ ^ 2) * s ^ 2) / ((1 + ρ ^ 2) * w) := by
      positivity
    refine h7.trans_eq ?_
    rw [excess_of_ge h0 h, turnCost, turnValueDeriv, max_eq_left (by linarith), slopeQuad]
    generalize log (w / w₀) = L
    field_simp
    ring

end PhysicsMath.Mathematics
