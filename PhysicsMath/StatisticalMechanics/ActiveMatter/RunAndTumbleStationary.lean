module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.StatisticalMechanics.ActiveMatter.RunAndTumble

/-!
# Run and tumble: stationary states in a potential and in slow regions

Stationary densities of right and left movers on an interval `(α, β)` with the velocities `a x > 0`
and `-b x < 0`. The total flux `a R - b L` does not depend on the place. Without flux through the
boundary it vanishes, and then the density is determined up to a constant factor:

`P(x) ∝ (1/a + 1/b) exp(-∫ γ (1/a - 1/b))`.

In a force field, `a = v + f`, `b = v - f` with `|f| < v`, this is
`P(x) ∝ (v² - f²)⁻¹ exp(2γ ∫ f/(v² - f²))`. It is not the Boltzmann factor of the potential; in
the limit of very fast running and tumbling at fixed `D = v²/(2γ)` it becomes `e^{-U/D}`. For a
speed `v(x)` that depends on the place and no force, `P ∝ 1/v(x)`: particles accumulate where they
are slow, although a passive particle with detailed balance and no potential has a constant density
(`BrownianMotion.eq_canonical_of_probabilityCurrent_eq_zero` with `V = 0`).

## Physical assumptions
The stationary equations of run and tumble (`IsStationaryRunAndTumble`); speeds, rate and force
are inputs.

## Main results
- `IsStationaryRunAndTumble.flux_eq`: the flux is constant
- `IsStationaryRunAndTumble.density_eq`: the density without flux
- `isStationaryRunAndTumble_of_noFlux`: it exists
- `IsStationaryRunAndTumble.density_eq_force`: the density in a force field
- `tendsto_runAndTumble_boltzmann`: the diffusive limit is the Boltzmann factor
- `IsStationaryRunAndTumble.density_mul_speed`: `P v` is constant (Schnitzer)

## References
- M. J. Schnitzer, *Theory of continuum random walks and application to chemotaxis*,
  Phys. Rev. E **48**, 2553 (1993)
- J. Tailleur, M. E. Cates, *Statistical Mechanics of Interacting Run-and-Tumble Bacteria*,
  Phys. Rev. Lett. **100**, 218103 (2008)
-/

@[expose] public section

open Real Set Filter
open scoped Topology Interval

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

variable {γ a b R L f v : ℝ → ℝ} {α β x x₀ : ℝ}

/-- **The flux `a R - b L` of a stationary state does not depend on the place.** -/
theorem IsStationaryRunAndTumble.flux_eq (h : IsStationaryRunAndTumble γ a b R L (Ioo α β))
    (hx : x ∈ Ioo α β) (hx₀ : x₀ ∈ Ioo α β) :
    a x * R x - b x * L x = a x₀ * R x₀ - b x₀ * L x₀ := by
  have hd : ∀ y ∈ Ioo α β, HasDerivAt (fun y => a y * R y - b y * L y) 0 y := fun y hy =>
    ((h.right y hy).sub (h.left y hy)).congr_deriv (sub_self _)
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hx hx₀

private theorem hasDerivAt_integral_Ioo {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo α β))
    (hx₀ : x₀ ∈ Ioo α β) (hx : x ∈ Ioo α β) :
    HasDerivAt (fun y => ∫ z in x₀..y, g z) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hg.mono (ordConnected_Ioo.uIcc_subset hx₀ hx)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hg.continuousAt (isOpen_Ioo.mem_nhds hx))

/-- **The stationary state without flux.** If `a R = b L` at one point (no flux through the
boundary), then everywhere `R + L = a(x₀) R(x₀) (1/a + 1/b) exp(-∫ γ (1/a - 1/b))`. -/
theorem IsStationaryRunAndTumble.density_eq (h : IsStationaryRunAndTumble γ a b R L (Ioo α β))
    (hγ : ContinuousOn γ (Ioo α β)) (hac : ContinuousOn a (Ioo α β))
    (hbc : ContinuousOn b (Ioo α β)) (ha : ∀ y ∈ Ioo α β, a y ≠ 0)
    (hb : ∀ y ∈ Ioo α β, b y ≠ 0) (hx₀ : x₀ ∈ Ioo α β) (h0 : a x₀ * R x₀ = b x₀ * L x₀)
    (hx : x ∈ Ioo α β) :
    R x + L x = a x₀ * R x₀ * (1 / a x + 1 / b x)
      * exp (-∫ y in x₀..x, γ y * (1 / a y - 1 / b y)) := by
  set g := fun y => γ y * (1 / a y - 1 / b y) with hg
  have hgc : ContinuousOn g (Ioo α β) :=
    hγ.mul ((continuousOn_const.div hac ha).sub (continuousOn_const.div hbc hb))
  have hflux : ∀ y ∈ Ioo α β, a y * R y = b y * L y := fun y hy => by
    have := h.flux_eq hy hx₀
    rw [h0, sub_self, sub_eq_zero] at this
    exact this
  have hR : ∀ y ∈ Ioo α β, R y = a y * R y / a y := fun y hy =>
    (mul_div_cancel_left₀ _ (ha y hy)).symm
  have hL : ∀ y ∈ Ioo α β, L y = a y * R y / b y := fun y hy => by
    rw [hflux y hy, mul_div_cancel_left₀ _ (hb y hy)]
  have hd : ∀ y ∈ Ioo α β,
      HasDerivAt (fun y => a y * R y * exp (∫ z in x₀..y, g z)) 0 y := fun y hy => by
    refine ((h.right y hy).mul (hasDerivAt_integral_Ioo hgc hx₀ hy).exp).congr_deriv ?_
    have e : R y - L y = a y * R y * (1 / a y - 1 / b y) := by
      conv_lhs => rw [hR y hy, hL y hy]
      ring
    rw [e, hg]
    ring
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hx hx₀
  rw [intervalIntegral.integral_same, exp_zero, mul_one] at hc
  have hj : a x * R x = a x₀ * R x₀ * exp (-∫ y in x₀..x, g y) := by
    rw [← hc, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  conv_lhs => rw [hR x hx, hL x hx, hj]
  ring

/-- **The density without flux exists**: for every constant `C`, the densities
`R = C e^{-∫γ(1/a - 1/b)}/a` and `L = C e^{-∫γ(1/a - 1/b)}/b` are stationary. -/
theorem isStationaryRunAndTumble_of_noFlux (hγ : ContinuousOn γ (Ioo α β))
    (hac : ContinuousOn a (Ioo α β)) (hbc : ContinuousOn b (Ioo α β))
    (ha : ∀ y ∈ Ioo α β, a y ≠ 0) (hb : ∀ y ∈ Ioo α β, b y ≠ 0) (hx₀ : x₀ ∈ Ioo α β) (C : ℝ) :
    IsStationaryRunAndTumble γ a b
      (fun x => C * exp (-∫ y in x₀..x, γ y * (1 / a y - 1 / b y)) / a x)
      (fun x => C * exp (-∫ y in x₀..x, γ y * (1 / a y - 1 / b y)) / b x) (Ioo α β) := by
  set g := fun y => γ y * (1 / a y - 1 / b y) with hg
  have hgc : ContinuousOn g (Ioo α β) :=
    hγ.mul ((continuousOn_const.div hac ha).sub (continuousOn_const.div hbc hb))
  set j := fun x => C * exp (-∫ y in x₀..x, g y) with hj
  have hjd : ∀ y ∈ Ioo α β, HasDerivAt j (-(γ y * (j y / a y - j y / b y))) y := fun y hy => by
    refine ((hasDerivAt_integral_Ioo hgc hx₀ hy).neg.exp.const_mul C).congr_deriv ?_
    simp only [hj, hg, Pi.neg_apply]
    ring
  have key : ∀ c : ℝ → ℝ, (∀ y ∈ Ioo α β, c y ≠ 0) → ContinuousOn c (Ioo α β) →
      ∀ y ∈ Ioo α β, HasDerivAt (fun y => c y * (j y / c y)) (-(γ y * (j y / a y - j y / b y))) y :=
    fun c hc hcc y hy => by
    refine (hjd y hy).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact mul_div_cancel₀ _ (hc z hz)
  exact ⟨key a ha hac, key b hb hbc⟩

/-! ### A force field -/

variable {g c : ℝ}

/-- **The stationary state in a force field** with `|f| < v` and without flux:
`P(x) = P(x₀) (v² - f(x₀)²)/(v² - f(x)²) exp(2γ ∫ f/(v² - f²))`. So it is unique up to a
constant factor. -/
theorem IsStationaryRunAndTumble.density_eq_force {v : ℝ}
    (h : IsStationaryRunAndTumble (fun _ => g) (fun y => f y + v) (fun y => v - f y) R L
      (Ioo α β))
    (hfc : ContinuousOn f (Ioo α β)) (hf : ∀ y ∈ Ioo α β, |f y| < v) (hx₀ : x₀ ∈ Ioo α β)
    (h0 : (f x₀ + v) * R x₀ = (v - f x₀) * L x₀) (hx : x ∈ Ioo α β) :
    R x + L x = (R x₀ + L x₀) * ((v ^ 2 - f x₀ ^ 2) / (v ^ 2 - f x ^ 2))
      * exp (2 * g * ∫ y in x₀..x, f y / (v ^ 2 - f y ^ 2)) := by
  have hpos : ∀ y ∈ Ioo α β, 0 < f y + v ∧ 0 < v - f y := fun y hy => by
    have := abs_lt.1 (hf y hy)
    exact ⟨by linarith, by linarith⟩
  have hsq : ∀ y ∈ Ioo α β, v ^ 2 - f y ^ 2 = (f y + v) * (v - f y) := fun y _ => by ring
  have ha : ∀ y ∈ Ioo α β, f y + v ≠ 0 := fun y hy => (hpos y hy).1.ne'
  have hb : ∀ y ∈ Ioo α β, v - f y ≠ 0 := fun y hy => (hpos y hy).2.ne'
  have hd := h.density_eq continuousOn_const (hfc.add continuousOn_const)
    (continuousOn_const.sub hfc) ha hb hx₀ h0 hx
  have hint : (-∫ y in x₀..x, g * (1 / (f y + v) - 1 / (v - f y)))
      = 2 * g * ∫ y in x₀..x, f y / (v ^ 2 - f y ^ 2) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy' := ordConnected_Ioo.uIcc_subset hx₀ hx hy
    have := ha y hy'
    have := hb y hy'
    simp only [hsq y hy']
    field_simp
    ring
  have hsum : ∀ y ∈ Ioo α β, 1 / (f y + v) + 1 / (v - f y) = 2 * v / (v ^ 2 - f y ^ 2) :=
    fun y hy => by
    have := ha y hy
    have := hb y hy
    rw [hsq y hy]
    field_simp
    ring
  have hx₀' : (R x₀ + L x₀) * (v ^ 2 - f x₀ ^ 2) = (f x₀ + v) * R x₀ * (2 * v) := by
    linear_combination (-(f x₀ + v)) * h0
  rw [hd, hint, hsum x hx, mul_div_assoc', ← hx₀']
  ring

/-- For a bounded force, `∫ f v²/(v² - f²) → ∫ f` as the speed `v` goes to infinity. -/
private theorem tendsto_integral_mul_sq_div {M : ℝ} (hfc : ContinuousOn f [[x₀, x]])
    (hM : ∀ y ∈ [[x₀, x]], |f y| ≤ M) :
    Tendsto (fun v => ∫ y in x₀..x, f y * (v ^ 2 / (v ^ 2 - f y ^ 2))) atTop
      (𝓝 (∫ y in x₀..x, f y)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ left_mem_uIcc)
  have hbound : Tendsto (fun v : ℝ => M ^ 3 * (v ^ 2 - M ^ 2)⁻¹ * |x - x₀|) atTop (𝓝 0) := by
    have : Tendsto (fun v : ℝ => (v ^ 2 - M ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-M ^ 2)
        (tendsto_pow_atTop two_ne_zero))
    simpa using (this.const_mul (M ^ 3)).mul_const |x - x₀|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [eventually_gt_atTop M] with v hv
  have hgap : 0 < v ^ 2 - M ^ 2 := by nlinarith
  have hden : ∀ y ∈ [[x₀, x]], v ^ 2 - M ^ 2 ≤ v ^ 2 - f y ^ 2 := fun y hy => by
    have := sq_le_sq.2 ((hM y hy).trans (le_abs_self M))
    linarith
  have hgi : IntervalIntegrable (fun y => f y * (v ^ 2 / (v ^ 2 - f y ^ 2)))
      MeasureTheory.volume x₀ x :=
    (hfc.mul (continuousOn_const.div (continuousOn_const.sub (hfc.pow 2)) fun y hy =>
      (hgap.trans_le (hden y hy)).ne')).intervalIntegrable
  rw [← intervalIntegral.integral_sub hgi hfc.intervalIntegrable]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
  have hy' := uIoc_subset_uIcc hy
  have hd := hgap.trans_le (hden y hy')
  have e : f y * (v ^ 2 / (v ^ 2 - f y ^ 2)) - f y = f y ^ 3 / (v ^ 2 - f y ^ 2) := by
    have := hd.ne'
    field_simp
    ring
  rw [e, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hd, ← div_eq_mul_inv]
  exact div_le_div₀ (pow_nonneg hM0 3) (pow_le_pow_left₀ (abs_nonneg _) (hM y hy') 3)
    hgap (hden y hy')

/-- **The diffusive limit.** Let the particle run faster and tumble more often, with
`γ = v²/(2D)`, in the force `f = -U'` of a potential. Then the ratio of the stationary densities
without flux at two places tends to that of the Boltzmann factor `e^{-U/D}`. -/
theorem tendsto_runAndTumble_boltzmann {D M : ℝ} {U : ℝ → ℝ} {R L : ℝ → ℝ → ℝ}
    (hU : ∀ y ∈ Ioo α β, HasDerivAt U (-f y) y) (hfc : ContinuousOn f (Ioo α β))
    (hM : ∀ y ∈ Ioo α β, |f y| ≤ M) (hx₀ : x₀ ∈ Ioo α β) (hx : x ∈ Ioo α β)
    (h : ∀ v, M < v → IsStationaryRunAndTumble (fun _ => v ^ 2 / (2 * D)) (fun y => f y + v)
      (fun y => v - f y) (R v) (L v) (Ioo α β))
    (h0 : ∀ v, M < v → (f x₀ + v) * R v x₀ = (v - f x₀) * L v x₀)
    (hne : ∀ v, M < v → R v x₀ + L v x₀ ≠ 0) :
    Tendsto (fun v => (R v x + L v x) / (R v x₀ + L v x₀)) atTop
      (𝓝 (exp (-(U x - U x₀) / D))) := by
  have hsub := ordConnected_Ioo.uIcc_subset hx₀ hx
  have hinv : Tendsto (fun v : ℝ => (v ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  -- the prefactor tends to `1`
  have hpre : ∀ y, Tendsto (fun v : ℝ => 1 - y ^ 2 * (v ^ 2)⁻¹) atTop (𝓝 1) := fun y => by
    simpa using (hinv.const_mul (y ^ 2)).const_sub 1
  have hratio : Tendsto (fun v => (v ^ 2 - f x₀ ^ 2) / (v ^ 2 - f x ^ 2)) atTop (𝓝 1) := by
    have := (hpre (f x₀)).div (hpre (f x)) one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv
    have hv2 : v ^ 2 ≠ 0 := (pow_pos hv 2).ne'
    simp only [Pi.div_apply]
    rw [← mul_div_mul_right (1 - f x₀ ^ 2 * (v ^ 2)⁻¹) (1 - f x ^ 2 * (v ^ 2)⁻¹) hv2,
      sub_mul, sub_mul, one_mul, inv_mul_cancel_right₀ hv2, inv_mul_cancel_right₀ hv2]
  -- the exponent tends to `∫ f / D`
  have hint := tendsto_integral_mul_sq_div (hfc.mono hsub) fun y hy => hM y (hsub hy)
  have hU' : ∫ y in x₀..x, f y = -(U x - U x₀) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hU y (hsub hy))
      (hfc.mono hsub).neg.intervalIntegrable
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hlim := hratio.mul ((hint.div_const D).rexp)
  rw [one_mul, hU'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop M] with v hv
  have hf : ∀ y ∈ Ioo α β, |f y| < v := fun y hy => (hM y hy).trans_lt hv
  rw [(h v hv).density_eq_force hfc hf hx₀ (h0 v hv) hx]
  have he : 2 * (v ^ 2 / (2 * D)) * ∫ y in x₀..x, f y / (v ^ 2 - f y ^ 2)
      = (∫ y in x₀..x, f y * (v ^ 2 / (v ^ 2 - f y ^ 2))) / D := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun y _ => by
      ring
  rw [he, mul_assoc, mul_div_cancel_left₀ _ (hne v hv)]

/-! ### Slow regions are crowded -/

/-- **Schnitzer's law**: without a force and without flux, the density times the speed is the same
everywhere, `P ∝ 1/v(x)`, whatever the tumbling rate. -/
theorem IsStationaryRunAndTumble.density_mul_speed
    (h : IsStationaryRunAndTumble γ v v R L (Ioo α β)) (hv : ∀ y ∈ Ioo α β, v y ≠ 0)
    (hx₀ : x₀ ∈ Ioo α β) (h0 : R x₀ = L x₀) (hx : x ∈ Ioo α β) :
    (R x + L x) * v x = (R x₀ + L x₀) * v x₀ := by
  have hRL : ∀ y ∈ Ioo α β, R y = L y := fun y hy => by
    have := h.flux_eq hy hx₀
    rw [h0, sub_self, sub_eq_zero] at this
    exact mul_left_cancel₀ (hv y hy) this
  have hd : ∀ y ∈ Ioo α β, HasDerivAt (fun y => v y * R y) 0 y := fun y hy => by
    refine (h.right y hy).congr_deriv ?_
    rw [hRL y hy, sub_self, mul_zero, neg_zero]
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hx hx₀
  rw [← hRL x hx, ← h0]
  linear_combination 2 * hc

end PhysicsMath.StatisticalMechanics.ActiveMatter
