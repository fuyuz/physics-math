module

public import PhysicsMath.ClassicalMechanics.ThreeBodies.LagrangePoints

/-!
# The radius of Hill

For a small second mass `μ` the two collinear points of Lagrange next to it
(`LagrangePoints.lean`) have the distance `(μ/3)^(1/3)` from it.

## Physical assumptions
Those of `Restricted.lean`: the restricted three-body problem in the plane, with circular motion of
the two bodies.

## Main results
- `tendsto_hill_inner`, `tendsto_hill_outer`: the distance of the two points next to the second
  body from it is `(μ/3)^(1/3) (1 + o(1))`
-/

@[expose] public section

open Real Set Filter Topology

namespace PhysicsMath.ClassicalMechanics.ThreeBodies

/-! ### The radius of Hill -/

/-- `ρ/(μ/3)^(1/3) → 1` if `ρ → 0` and `ρ³/μ → 1/3`. -/
private theorem tendsto_div_rpow {l : Filter ℝ} {ρ g : ℝ → ℝ} (hg : Tendsto g l (𝓝 3))
    (h : ∀ᶠ μ in l, 0 < μ ∧ 0 < ρ μ ∧ μ = ρ μ ^ 3 * g μ) :
    Tendsto (fun μ => ρ μ / (μ / 3) ^ (1 / 3 : ℝ)) l (𝓝 1) := by
  have h3 : Tendsto (fun μ => (3 / g μ) ^ (1 / 3 : ℝ)) l (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (3 : ℝ))).div hg three_ne_zero).rpow_const
      (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
    simpa using this
  refine h3.congr' ?_
  filter_upwards [h] with μ ⟨hμ, hρ, e⟩
  have hg0 : 0 < g μ := pos_of_mul_pos_right (e ▸ hμ) (pow_nonneg hρ.le 3)
  have c : (ρ μ ^ 3) ^ (1 / 3 : ℝ) = ρ μ := by
    rw [one_div]
    exact_mod_cast pow_rpow_inv_natCast hρ.le three_ne_zero
  have e' : μ / 3 = ρ μ ^ 3 / (3 / g μ) := by
    conv_lhs => rw [e]
    field_simp
  rw [e', div_rpow (pow_nonneg hρ.le 3) (div_nonneg zero_le_three hg0.le), c,
    div_div_cancel₀ hρ.ne']

private theorem tendsto_zero_of_cube_le {ρ : ℝ → ℝ} {k : ℝ}
    (h : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < ρ μ ∧ ρ μ ^ 3 ≤ k * μ) : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun μ : ℝ => (k * μ) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun μ : ℝ => k * μ) (𝓝[>] 0) (𝓝 (k * 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul k
    rw [mul_zero] at this
    simpa using this.rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
  refine squeeze_zero' (h.mono fun μ h => h.1.le) (h.mono fun μ ⟨hρ, hc⟩ => ?_) h1
  have c : (ρ μ ^ 3) ^ (1 / 3 : ℝ) = ρ μ := by
    rw [one_div]
    exact_mod_cast pow_rpow_inv_natCast hρ.le three_ne_zero
  calc ρ μ = (ρ μ ^ 3) ^ (1 / 3 : ℝ) := c.symm
    _ ≤ (k * μ) ^ (1 / 3 : ℝ) := rpow_le_rpow (pow_nonneg hρ.le 3) hc (by norm_num)

/-- **The radius of Hill**, inner point: a family of equilibria between the bodies, at the
distance `ρ` from the second body, has `ρ = (μ/3)^(1/3) (1 + o(1))` for `μ → 0`. -/
theorem tendsto_hill_inner {ρ : ℝ → ℝ}
    (h : ∀ᶠ μ in 𝓝[>] 0, ρ μ ∈ Ioo 0 1 ∧ IsEquilibrium μ ((1 - μ - ρ μ : ℝ) : ℂ)) :
    Tendsto (fun μ => ρ μ / (μ / 3) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  set D : ℝ → ℝ := fun r => (1 - r) ^ 2 + r ^ 2 - r ^ 2 * (1 - r) ^ 2 with hD
  set N : ℝ → ℝ := fun r => 3 - 3 * r + r ^ 2 with hN
  have bounds : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < D r ∧ D r ≤ 1 ∧ 1 ≤ N r := fun r hr => by
    have h1 : 0 < 1 - r := sub_pos.2 hr.2
    refine ⟨?_, ?_, ?_⟩
    · have : r ^ 2 * (1 - r) ^ 2 < (1 - r) ^ 2 :=
        mul_lt_of_lt_one_left (pow_pos h1 2) (pow_lt_one₀ hr.1.le hr.2 two_ne_zero)
      simp only [hD]
      linarith [sq_nonneg r]
    · simp only [hD]
      nlinarith [mul_pos hr.1 h1, sq_nonneg (r * (1 - r))]
    · simp only [hN]
      nlinarith [mul_pos hr.1 h1]
  have key : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ ρ μ ∈ Ioo 0 1 ∧ μ * D (ρ μ) = ρ μ ^ 3 * N (ρ μ) := by
    filter_upwards [h, self_mem_nhdsWithin] with μ ⟨hr, he⟩ (hμ : 0 < μ)
    refine ⟨hμ, hr, ?_⟩
    have f := (isEquilibrium_ofReal_iff.1 he).2.2
    have h1 : 0 < 1 - ρ μ := sub_pos.2 hr.2
    have e1 : 1 - μ - ρ μ + μ = 1 - ρ μ := by ring
    have e2 : 1 - μ - ρ μ - (1 - μ) = -ρ μ := by ring
    rw [lineForce, e1, e2, abs_neg, abs_of_pos h1, abs_of_pos hr.1] at f
    have := h1.ne'
    have := hr.1.ne'
    field_simp at f
    simp only [hD, hN]
    linear_combination f
  have h0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_of_cube_le (k := 1) (key.mono fun μ ⟨hμ, hr, e⟩ => ⟨hr.1, ?_⟩)
    have b := bounds _ hr
    calc ρ μ ^ 3 ≤ ρ μ ^ 3 * N (ρ μ) := le_mul_of_one_le_right (pow_nonneg hr.1.le 3) b.2.2
      _ = μ * D (ρ μ) := e.symm
      _ ≤ 1 * μ := by rw [one_mul]; exact mul_le_of_le_one_right hμ.le b.2.1
  refine tendsto_div_rpow (g := fun μ => N (ρ μ) / D (ρ μ)) ?_
    (key.mono fun μ ⟨hμ, hr, e⟩ => ⟨hμ, hr.1, ?_⟩)
  · have cN : Continuous N := by fun_prop
    have cD : Continuous D := by fun_prop
    have := ((cN.tendsto 0).comp h0).div ((cD.tendsto 0).comp h0) (by simp [hD])
    simpa [hN, hD, Function.comp_def, Pi.div_def] using this
  · rw [← mul_div_assoc, ← e, mul_div_cancel_right₀ _ (bounds _ hr).1.ne']

/-- **The radius of Hill**, outer point: the same for a family of equilibria beyond the second
body. -/
theorem tendsto_hill_outer {ρ : ℝ → ℝ}
    (h : ∀ᶠ μ in 𝓝[>] 0, 0 < ρ μ ∧ IsEquilibrium μ ((1 - μ + ρ μ : ℝ) : ℂ)) :
    Tendsto (fun μ => ρ μ / (μ / 3) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  set D : ℝ → ℝ := fun r => (1 + r) ^ 2 * (1 + r ^ 2) - r ^ 2 with hD
  set N : ℝ → ℝ := fun r => 3 + 3 * r + r ^ 2 with hN
  have key : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ 0 < ρ μ ∧ μ * D (ρ μ) = ρ μ ^ 3 * N (ρ μ) := by
    filter_upwards [h, self_mem_nhdsWithin] with μ ⟨hr, he⟩ (hμ : 0 < μ)
    refine ⟨hμ, hr, ?_⟩
    have f := (isEquilibrium_ofReal_iff.1 he).2.2
    have h1 : 0 < 1 + ρ μ := by linarith
    have e1 : 1 - μ + ρ μ + μ = 1 + ρ μ := by ring
    have e2 : 1 - μ + ρ μ - (1 - μ) = ρ μ := by ring
    rw [lineForce, e1, e2, abs_of_pos h1, abs_of_pos hr] at f
    have := h1.ne'
    have := hr.ne'
    field_simp at f
    simp only [hD, hN]
    linear_combination -f
  have small : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < 1 / 3 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have h0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_of_cube_le (k := 3) ((key.and small).mono fun μ ⟨⟨hμ, hr, e⟩, hs⟩ =>
      ⟨hr, ?_⟩)
    have lt1 : ρ μ < 1 := by
      by_contra hc
      push Not at hc
      have h1 : D (ρ μ) ≤ ρ μ * D (ρ μ) := le_mul_of_one_le_left (by
        simp only [hD]
        nlinarith [sq_nonneg (ρ μ), sq_nonneg (1 + ρ μ)]) hc
      have h2 : D (ρ μ) / 3 < ρ μ ^ 3 * N (ρ μ) := by
        have r2 : 1 ≤ ρ μ ^ 2 := one_le_pow₀ hc
        have r3 : ρ μ ^ 2 ≤ ρ μ ^ 3 := pow_le_pow_right₀ hc (by norm_num)
        have r4 : ρ μ ^ 3 ≤ ρ μ ^ 4 := pow_le_pow_right₀ hc (by norm_num)
        have r5 : ρ μ ^ 4 ≤ ρ μ ^ 5 := pow_le_pow_right₀ hc (by norm_num)
        have r1 : ρ μ ≤ ρ μ ^ 2 := le_self_pow₀ hc two_ne_zero
        simp only [hD, hN]
        nlinarith
      have h3 : μ * D (ρ μ) ≤ 1 / 3 * D (ρ μ) := mul_le_mul_of_nonneg_right hs.le (by
        simp only [hD]
        nlinarith [sq_nonneg (ρ μ), sq_nonneg (1 + ρ μ)])
      linarith
    have D9 : D (ρ μ) ≤ 8 := by
      have a : (1 + ρ μ) ^ 2 ≤ 4 := by nlinarith
      have b : 1 + ρ μ ^ 2 ≤ 2 := by nlinarith
      have := mul_le_mul a b (by positivity) (by norm_num)
      simp only [hD]
      nlinarith [sq_nonneg (ρ μ)]
    have N3 : 3 ≤ N (ρ μ) := by
      simp only [hN]
      nlinarith
    have q1 := mul_le_mul_of_nonneg_left N3 (pow_nonneg hr.le 3)
    have q2 := mul_le_mul_of_nonneg_left D9 hμ.le
    linarith
  have Dpos : ∀ r : ℝ, 0 < r → 0 < D r := fun r hr => by
    simp only [hD]
    nlinarith [mul_pos hr hr, sq_nonneg (r ^ 2), pow_pos hr 3]
  refine tendsto_div_rpow (g := fun μ => N (ρ μ) / D (ρ μ)) ?_
    (key.mono fun μ ⟨hμ, hr, e⟩ => ⟨hμ, hr, ?_⟩)
  · have cN : Continuous N := by fun_prop
    have cD : Continuous D := by fun_prop
    have := ((cN.tendsto 0).comp h0).div ((cD.tendsto 0).comp h0) (by simp [hD])
    simpa [hN, hD, Function.comp_def, Pi.div_def] using this
  · rw [← mul_div_assoc, ← e, mul_div_cancel_right₀ _ (Dpos _ hr).ne']

end PhysicsMath.ClassicalMechanics.ThreeBodies
