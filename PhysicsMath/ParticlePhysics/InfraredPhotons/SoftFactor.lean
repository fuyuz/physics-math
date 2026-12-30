module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The function of the momentum transfer in the infrared divergences

In the scattering of an electron with momentum transfer `q`, the coefficient of every infrared
logarithm is `f(q²) = ∫₀¹ (m² - q²/2)/(m² - q² s (1 - s)) ds - 1`. With `w = p·p'/m²`
`= 1 - q²/(2m²)` it is `w arcosh(w)/√(w² - 1) - 1`. It appears in the form factor of the charge
(`FormFactor.lean`) and in the radiation of photons of low energy (`Emission.lean`).

## Physical assumptions
- None: this file only studies a function.

## Main definitions
- `infraredFunction m q2`: `f(q²)`

## Main results
- `infraredFunction_nonneg`, `infraredFunction_eq_zero_iff`
- `strictAntiOn_infraredFunction`: `f` grows strictly with `-q²`
- `tendsto_infraredFunction_div`: `f ≈ -q²/3m²` for small momentum transfer
- `tendsto_infraredFunction_sub_log`: `f ≈ log(-q²/m²) - 1` for large momentum transfer
- `infraredFunction_eq_arcosh`

## References
- D. R. Yennie, S. C. Frautschi, H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. 13, 379 (1961)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.4
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.InfraredPhotons

open MeasureTheory Set Filter
open scoped Real Topology

/-- `f(q²) = ∫₀¹ (m² - q²/2)/(m² - q² s (1 - s)) ds - 1`, for `q² ≤ 0`. -/
noncomputable def infraredFunction (m q2 : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, (m ^ 2 - q2 / 2) / (m ^ 2 - q2 * (s * (1 - s)))) - 1

variable {m q2 : ℝ}

private theorem mul_one_sub_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ s * (1 - s) ∧ s * (1 - s) ≤ 1 / 4 :=
  ⟨mul_nonneg hs.1 (sub_nonneg.2 hs.2), by linarith [sq_nonneg (s - 1 / 2)]⟩

/-- The denominator of the integrand is positive. -/
theorem infraredDenominator_pos (hm : 0 < m) (hq : q2 ≤ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < m ^ 2 - q2 * (s * (1 - s)) :=
  sub_pos.2 ((mul_nonpos_of_nonpos_of_nonneg hq (mul_one_sub_mem hs).1).trans_lt (pow_pos hm 2))

theorem intervalIntegrable_infraredDenominator_inv (hm : 0 < m) (hq : q2 ≤ 0) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun s => f s / (m ^ 2 - q2 * (s * (1 - s)))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact hf.continuousOn.div (by fun_prop) fun s hs => (infraredDenominator_pos hm hq hs).ne'

/-- `f` as the integral of a non-negative function. -/
theorem infraredFunction_eq_integral (hm : 0 < m) (hq : q2 ≤ 0) :
    infraredFunction m q2
      = ∫ s in (0 : ℝ)..1, -q2 * (1 / 2 - s * (1 - s)) / (m ^ 2 - q2 * (s * (1 - s))) := by
  have e : ∫ s in (0 : ℝ)..1, -q2 * (1 / 2 - s * (1 - s)) / (m ^ 2 - q2 * (s * (1 - s)))
      = ∫ s in (0 : ℝ)..1, ((m ^ 2 - q2 / 2) / (m ^ 2 - q2 * (s * (1 - s))) - 1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have := (infraredDenominator_pos hm hq hs).ne'
    rw [div_sub_one this]
    congr 1
    ring
  rw [infraredFunction, e, intervalIntegral.integral_sub
    (intervalIntegrable_infraredDenominator_inv hm hq continuous_const) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul]

private theorem integral_half_sub (c : ℝ) :
    ∫ s in (0 : ℝ)..1, c * (1 / 2 - s * (1 - s)) = c / 3 := by
  have h : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => c * (s / 2 - s ^ 2 / 2 + s ^ 3 / 3))
      (c * (1 / 2 - s * (1 - s))) s := by
    intro s _
    refine (((((hasDerivAt_id s).div_const 2).sub (((hasDerivAt_id s).pow 2).div_const 2)).add
      (((hasDerivAt_id s).pow 3).div_const 3)).const_mul c).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- `(Q/3)/(m² + Q/4) ≤ f ≤ Q/(3m²)` with `Q = -q²`. -/
theorem infraredFunction_bounds (hm : 0 < m) (hq : q2 ≤ 0) :
    -q2 / 3 / (m ^ 2 - q2 / 4) ≤ infraredFunction m q2
      ∧ infraredFunction m q2 ≤ -q2 / 3 / m ^ 2 := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hnum : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ -q2 * (1 / 2 - s * (1 - s)) := fun s hs =>
    mul_nonneg (neg_nonneg.2 hq) (by linarith [(mul_one_sub_mem hs).2])
  have hi : ∀ d : ℝ, IntervalIntegrable (fun s => -q2 * (1 / 2 - s * (1 - s)) / d)
      volume 0 1 := fun d => Continuous.intervalIntegrable (by fun_prop) _ _
  have hf := intervalIntegrable_infraredDenominator_inv hm hq
    (f := fun s => -q2 * (1 / 2 - s * (1 - s))) (by fun_prop)
  rw [infraredFunction_eq_integral hm hq, ← integral_half_sub (-q2),
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_div]
  refine ⟨intervalIntegral.integral_mono_on zero_le_one (hi _) hf fun s hs => ?_,
    intervalIntegral.integral_mono_on zero_le_one hf (hi _) fun s hs => ?_⟩
  · refine div_le_div_of_nonneg_left (hnum s hs) (infraredDenominator_pos hm hq hs) ?_
    have := mul_le_mul_of_nonneg_left (mul_one_sub_mem hs).2 (neg_nonneg.2 hq)
    linarith
  · refine div_le_div_of_nonneg_left (hnum s hs) hm2 ?_
    have := mul_nonpos_of_nonpos_of_nonneg hq (mul_one_sub_mem hs).1
    linarith

theorem infraredFunction_nonneg (hm : 0 < m) (hq : q2 ≤ 0) : 0 ≤ infraredFunction m q2 := by
  refine le_trans (div_nonneg (by linarith) ?_) (infraredFunction_bounds hm hq).1
  linarith [sq_nonneg m]

theorem infraredFunction_pos (hm : 0 < m) (hq : q2 < 0) : 0 < infraredFunction m q2 := by
  refine lt_of_lt_of_le (div_pos (by linarith) ?_) (infraredFunction_bounds hm hq.le).1
  linarith [sq_nonneg m]

theorem infraredFunction_zero (hm : 0 < m) : infraredFunction m 0 = 0 := by
  rw [infraredFunction_eq_integral hm le_rfl]
  simp

/-- **`f` vanishes only without momentum transfer.** -/
theorem infraredFunction_eq_zero_iff (hm : 0 < m) (hq : q2 ≤ 0) :
    infraredFunction m q2 = 0 ↔ q2 = 0 := by
  constructor
  · intro h
    by_contra h0
    exact (infraredFunction_pos hm (lt_of_le_of_ne hq h0)).ne' h
  · rintro rfl
    exact infraredFunction_zero hm

/-- **`f` grows strictly with `-q²`.** -/
theorem strictAntiOn_infraredFunction (hm : 0 < m) :
    StrictAntiOn (infraredFunction m) (Iic 0) := by
  intro a ha b hb hab
  have hi : ∀ q ∈ Iic (0 : ℝ), IntervalIntegrable
      (fun s => -q * (1 / 2 - s * (1 - s)) / (m ^ 2 - q * (s * (1 - s)))) volume 0 1 :=
    fun q hq => intervalIntegrable_infraredDenominator_inv hm hq (by fun_prop)
  rw [infraredFunction_eq_integral hm ha, infraredFunction_eq_integral hm hb, ← sub_pos,
    ← intervalIntegral.integral_sub (hi a ha) (hi b hb)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hi a ha).sub (hi b hb))
    (fun s hs => ?_) zero_lt_one
  have hs' := Ioo_subset_Icc_self hs
  have hda := infraredDenominator_pos hm ha hs'
  have hdb := infraredDenominator_pos hm hb hs'
  have e : -a * (1 / 2 - s * (1 - s)) / (m ^ 2 - a * (s * (1 - s)))
      - -b * (1 / 2 - s * (1 - s)) / (m ^ 2 - b * (s * (1 - s)))
      = m ^ 2 * (b - a) * (1 / 2 - s * (1 - s))
        / ((m ^ 2 - a * (s * (1 - s))) * (m ^ 2 - b * (s * (1 - s)))) := by
    rw [div_sub_div _ _ hda.ne' hdb.ne']
    ring
  rw [e]
  exact div_pos (mul_pos (mul_pos (pow_pos hm 2) (sub_pos.2 hab))
    (by linarith [(mul_one_sub_mem hs').2])) (mul_pos hda hdb)

/-- **Small momentum transfer**: `f/(-q²/3m²) → 1`. -/
theorem tendsto_infraredFunction_div (hm : 0 < m) :
    Tendsto (fun q2 => infraredFunction m q2 / (-q2 / (3 * m ^ 2))) (𝓝[<] 0) (𝓝 1) := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hlow : Tendsto (fun q2 : ℝ => m ^ 2 / (m ^ 2 - q2 / 4)) (𝓝[<] 0) (𝓝 1) := by
    have h : Tendsto (fun q2 : ℝ => m ^ 2 / (m ^ 2 - q2 / 4)) (𝓝 0)
        (𝓝 (m ^ 2 / (m ^ 2 - 0 / 4))) :=
      tendsto_const_nhds.div ((tendsto_id.div_const 4).const_sub _)
        (by simpa using hm2.ne')
    rw [zero_div, sub_zero, div_self hm2.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have key : ∀ q2 < (0 : ℝ), m ^ 2 / (m ^ 2 - q2 / 4)
        ≤ infraredFunction m q2 / (-q2 / (3 * m ^ 2))
      ∧ infraredFunction m q2 / (-q2 / (3 * m ^ 2)) ≤ 1 := by
    intro q2 hq
    have hQ : 0 < -q2 / (3 * m ^ 2) := div_pos (neg_pos.2 hq) (mul_pos three_pos hm2)
    obtain ⟨h1, h2⟩ := infraredFunction_bounds hm hq.le
    have hd : 0 < m ^ 2 - q2 / 4 := by linarith
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hQ]
      refine le_of_eq_of_le ?_ h1
      field_simp
    · rw [div_le_one hQ]
      refine h2.trans_eq ?_
      rw [div_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq using (key q hq).1
  · filter_upwards [self_mem_nhdsWithin] with q hq using (key q hq).2

/-! ### The closed form -/

/-- `∫₀¹ ds/(m² + Q s (1 - s)) = 2 log((β+1)/(β-1))/(Q β)` with `β = √(1 + 4m²/Q)`. -/
private theorem integral_inv_denominator (hm : 0 < m) {Q : ℝ} (hQ : 0 < Q) :
    ∫ s in (0 : ℝ)..1, (Q * (s * (1 - s)) + m ^ 2)⁻¹
      = 2 * Real.log ((√(1 + 4 * m ^ 2 / Q) + 1) / (√(1 + 4 * m ^ 2 / Q) - 1))
        / (Q * √(1 + 4 * m ^ 2 / Q)) := by
  set β := √(1 + 4 * m ^ 2 / Q) with hβ
  have h4 : 0 < 4 * m ^ 2 / Q := div_pos (mul_pos four_pos (pow_pos hm 2)) hQ
  have hβ2 : β ^ 2 = 1 + 4 * m ^ 2 / Q := Real.sq_sqrt (by linarith)
  have hβ1 : 1 < β := by
    rw [hβ, Real.lt_sqrt zero_le_one]
    linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hden : ∀ s : ℝ, Q * (s * (1 - s)) + m ^ 2
      = Q * ((β - 1 + 2 * s) * (β + 1 - 2 * s)) / 4 := by
    intro s
    have e : (β - 1 + 2 * s) * (β + 1 - 2 * s) = β ^ 2 - (1 - 2 * s) ^ 2 := by ring
    rw [e, hβ2]
    field_simp
    ring
  have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < β - 1 + 2 * s ∧ 0 < β + 1 - 2 * s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s => (Real.log (β - 1 + 2 * s) - Real.log (β + 1 - 2 * s)) / (Q * β))
      ((Q * (s * (1 - s)) + m ^ 2)⁻¹) s := by
    intro s hs
    obtain ⟨h1, h2⟩ := hpos s hs
    have d1 : HasDerivAt (fun s => β - 1 + 2 * s) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_add (β - 1)
    have d2 : HasDerivAt (fun s => β + 1 - 2 * s) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_sub (β + 1)
    refine (((d1.log h1.ne').sub (d2.log h2.ne')).div_const (Q * β)).congr_deriv ?_
    rw [hden]
    have := h1.ne'
    have := h2.ne'
    have := hQ.ne'
    have := hβ0.ne'
    field_simp
    ring
  have hc : ContinuousOn (fun s => (Q * (s * (1 - s)) + m ^ 2)⁻¹) (uIcc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
    obtain ⟨h1, h2⟩ := hpos s hs
    rw [hden]
    exact (div_pos (mul_pos hQ (mul_pos h1 h2)) four_pos).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have e1 : β - 1 + 2 * 1 = β + 1 := by ring
  have e2 : β + 1 - 2 * 1 = β - 1 := by ring
  rw [e1, e2, mul_zero, add_zero, sub_zero,
    Real.log_div (add_pos hβ0 one_pos).ne' (sub_pos.2 hβ1).ne']
  ring

/-- `f + 1 = (1 + 2m²/Q)/β log((β+1)/(β-1))`. -/
private theorem infraredFunction_eq_log (hm : 0 < m) {Q : ℝ} (hQ : 0 < Q) :
    infraredFunction m (-Q) = (1 + 2 * m ^ 2 / Q) / √(1 + 4 * m ^ 2 / Q)
      * Real.log ((√(1 + 4 * m ^ 2 / Q) + 1) / (√(1 + 4 * m ^ 2 / Q) - 1)) - 1 := by
  have e : ∀ s : ℝ, (m ^ 2 - -Q / 2) / (m ^ 2 - -Q * (s * (1 - s)))
      = (m ^ 2 + Q / 2) * (Q * (s * (1 - s)) + m ^ 2)⁻¹ := fun s => by
    rw [div_eq_mul_inv]
    ring
  simp only [infraredFunction, e]
  rw [intervalIntegral.integral_const_mul, integral_inv_denominator hm hQ]
  have h4 : 0 < 4 * m ^ 2 / Q := div_pos (mul_pos four_pos (pow_pos hm 2)) hQ
  have : √(1 + 4 * m ^ 2 / Q) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have := hQ.ne'
  field_simp
  ring

/-- **The closed form** `f = w arcosh(w)/√(w² - 1) - 1` with `w = 1 - q²/2m²`. -/
theorem infraredFunction_eq_arcosh (hm : 0 < m) (hq : q2 < 0) :
    infraredFunction m q2 = (1 - q2 / (2 * m ^ 2)) * Real.arcosh (1 - q2 / (2 * m ^ 2))
      / √((1 - q2 / (2 * m ^ 2)) ^ 2 - 1) - 1 := by
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q, 0 < Q ∧ q2 = -Q := ⟨-q2, neg_pos.2 hq, (neg_neg _).symm⟩
  rw [infraredFunction_eq_log hm hQ]
  set β := √(1 + 4 * m ^ 2 / Q) with hβ
  set w := 1 - -Q / (2 * m ^ 2) with hw
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have h4 : 0 < 4 * m ^ 2 / Q := div_pos (mul_pos four_pos hm2) hQ
  have hβ2 : β ^ 2 = 1 + 4 * m ^ 2 / Q := Real.sq_sqrt (by linarith)
  have hβ1 : 1 < β := by
    rw [hβ, Real.lt_sqrt zero_le_one]
    linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hsqrt : √(w ^ 2 - 1) = Q * β / (2 * m ^ 2) := by
    have e : w ^ 2 - 1 = (Q * β / (2 * m ^ 2)) ^ 2 := by
      rw [div_pow, mul_pow, hβ2, hw]
      have := hQ.ne'
      have := hm.ne'
      field_simp
      ring
    rw [e, Real.sqrt_sq (div_nonneg (mul_nonneg hQ.le hβ0.le) (by linarith))]
  have hsum : w + Q * β / (2 * m ^ 2) = (β + 1) / (β - 1) := by
    have h1 : β - 1 ≠ 0 := (sub_pos.2 hβ1).ne'
    have hQm : Q * (β ^ 2 - 1) = 4 * m ^ 2 := by
      rw [hβ2, add_sub_cancel_left, mul_div_cancel₀ _ hQ.ne']
    rw [eq_div_iff h1, hw]
    have := hm.ne'
    field_simp
    linear_combination hQm
  rw [Real.arcosh, hsqrt, hsum, hw]
  have := hQ.ne'
  have := hm.ne'
  have := hβ0.ne'
  field_simp
  ring

/-- **Large momentum transfer**: `f - (log(-q²/m²) - 1) → 0`. -/
theorem tendsto_infraredFunction_sub_log (hm : 0 < m) :
    Tendsto (fun q2 => infraredFunction m q2 - (Real.log (-q2 / m ^ 2) - 1)) atBot (𝓝 0) := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  suffices h : Tendsto (fun Q => infraredFunction m (-Q) - (Real.log (Q / m ^ 2) - 1)) atTop
      (𝓝 0) by
    refine (h.comp tendsto_neg_atBot_atTop).congr fun q => ?_
    simp only [Function.comp_apply, neg_neg]
  set β : ℝ → ℝ := fun Q => √(1 + 4 * m ^ 2 / Q) with hβ
  set c : ℝ → ℝ := fun Q => (1 + 2 * m ^ 2 / Q) / β Q with hc
  have h4 : Tendsto (fun Q : ℝ => 4 * m ^ 2 / Q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun Q : ℝ => 2 * m ^ 2 / Q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hβt : Tendsto β atTop (𝓝 1) := by
    have := (h4.const_add 1).sqrt
    rwa [add_zero, Real.sqrt_one] at this
  have hct : Tendsto c atTop (𝓝 1) := by
    have := (h2.const_add 1).div hβt one_ne_zero
    rwa [add_zero, div_one] at this
  have hlog : Tendsto (fun Q => Real.log ((β Q + 1) / 2)) atTop (𝓝 0) := by
    have h := ((hβt.add_const 1).div_const 2)
    rw [one_add_one_eq_two, div_self (two_ne_zero' ℝ)] at h
    have := h.log one_ne_zero
    rwa [Real.log_one] at this
  have hrem : Tendsto (fun Q => (c Q - 1) * Real.log (Q / m ^ 2)) atTop (𝓝 0) := by
    have hx : Tendsto (fun Q : ℝ => Q / m ^ 2) atTop atTop := tendsto_id.atTop_div_const hm2
    have hb : Tendsto (fun Q => 2 * (Real.log (Q / m ^ 2) / (Q / m ^ 2))) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hx
      simp only [Function.comp_def, pow_one, one_mul, add_zero] at this
      simpa using this.const_mul 2
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (m ^ 2), eventually_gt_atTop 0] with Q hQm hQ
    have hu : 0 < 2 * m ^ 2 / Q := div_pos (mul_pos two_pos hm2) hQ
    have h4' : 4 * m ^ 2 / Q = 2 * (2 * m ^ 2 / Q) := by ring
    have hβ1 : 1 ≤ β Q := by
      rw [hβ]
      refine Real.le_sqrt_of_sq_le ?_
      rw [h4']
      linarith
    have hβ2 : β Q ≤ 1 + 2 * m ^ 2 / Q := by
      rw [hβ]
      refine (Real.sqrt_le_left (by linarith)).2 ?_
      rw [h4']
      linarith [sq_nonneg (2 * m ^ 2 / Q)]
    have hc1 : 1 ≤ c Q := by
      rw [hc]
      exact (one_le_div (zero_lt_one.trans_le hβ1)).2 hβ2
    have hc2 : c Q - 1 ≤ 2 * m ^ 2 / Q := by
      have : c Q ≤ 1 + 2 * m ^ 2 / Q := div_le_self (by linarith) hβ1
      linarith
    have hL : 0 ≤ Real.log (Q / m ^ 2) := Real.log_nonneg ((one_le_div hm2).2 hQm)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hc1) hL)]
    refine (mul_le_mul_of_nonneg_right hc2 hL).trans_eq ?_
    field_simp
  have htot := hrem.add ((hct.mul hlog).const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Q hQ
  have h4Q : 0 < 4 * m ^ 2 / Q := div_pos (mul_pos four_pos hm2) hQ
  have hβ2 : β Q ^ 2 = 1 + 4 * m ^ 2 / Q := Real.sq_sqrt (by linarith)
  have hβ1 : 1 < β Q := by
    rw [hβ, Real.lt_sqrt zero_le_one]
    linarith
  have hb1 : 0 < β Q - 1 := sub_pos.2 hβ1
  have hb2 : 0 < (β Q + 1) / 2 := by linarith
  have e : (β Q + 1) / (β Q - 1) = Q / m ^ 2 * ((β Q + 1) / 2) ^ 2 := by
    have hQm : Q * (β Q ^ 2 - 1) = 4 * m ^ 2 := by
      rw [hβ2, add_sub_cancel_left, mul_div_cancel₀ _ hQ.ne']
    have := hm.ne'
    rw [div_eq_iff hb1.ne']
    field_simp
    linear_combination -hQm
  have hlogsplit : Real.log ((β Q + 1) / (β Q - 1))
      = Real.log (Q / m ^ 2) + 2 * Real.log ((β Q + 1) / 2) := by
    rw [e, Real.log_mul (div_pos hQ hm2).ne' (pow_ne_zero _ hb2.ne'), Real.log_pow,
      Nat.cast_ofNat]
  have e3 : √(1 + 4 * m ^ 2 / Q) = β Q := rfl
  have e4 : (1 + 2 * m ^ 2 / Q) / β Q = c Q := rfl
  rw [infraredFunction_eq_log hm hQ, e3, e4, hlogsplit]
  ring

end PhysicsMath.ParticlePhysics.InfraredPhotons
