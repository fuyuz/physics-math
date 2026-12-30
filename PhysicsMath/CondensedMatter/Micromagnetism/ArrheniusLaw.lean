module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.CondensedMatter.Micromagnetism.SwitchingTime

/-!
# The law of Arrhenius for thermal reversal

For an easy axis, `U = σ (1 - z²)` with `σ = K_v/T`, the mean time of `SwitchingTime.lean` from
the pole to the equator is asymptotically `√π e^σ/(4 D σ^{3/2})` for `σ → ∞`: the law of
Arrhenius with the barrier `K_v`, which is proportional to the volume of the particle. This is
why small magnetic grains lose their direction.

## Physical assumptions
Those of `SwitchingTime.lean`.

Not covered: fields, and energies without axial symmetry.

## Main results
- `isEquivalent_passageTime_barrier`

## References
- W. F. Brown, *Thermal Fluctuations of a Single-Domain Particle*, Phys. Rev. **130**, 1677 (1963)
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral
open scoped Topology Asymptotics

namespace PhysicsMath.CondensedMatter.Micromagnetism

variable {D : ℝ}

/-- `σ ∫_{-1}^0 e^{-σ(1 - x²)} → 1/2`. -/
private theorem tendsto_inner_total :
    Tendsto (fun σ : ℝ => σ * ∫ x in (-1 : ℝ)..0, exp (-(σ * (1 - x ^ 2)))) atTop (𝓝 (1 / 2)) := by
  have hsub : ∀ σ : ℝ, ∫ x in (-1 : ℝ)..0, exp (-(σ * (1 - x ^ 2)))
      = ∫ u in (0 : ℝ)..1, exp (-(σ * (2 * u - u ^ 2))) := by
    intro σ
    have h := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1)
      (fun x => exp (-(σ * (1 - x ^ 2)))) 1
    rw [zero_sub, sub_self] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    ring
  have hc : ∀ σ : ℝ, Continuous fun u : ℝ => exp (-(σ * (2 * u - u ^ 2))) := fun σ => by fun_prop
  have hfirst : ∀ σ : ℝ, 0 < σ → ∫ u in (0 : ℝ)..1, (1 - u) * exp (-(σ * (2 * u - u ^ 2)))
      = (1 - exp (-σ)) / (2 * σ) := by
    intro σ hσ
    have h : ∀ u : ℝ, HasDerivAt (fun u => -exp (-(σ * (2 * u - u ^ 2))) / (2 * σ))
        ((1 - u) * exp (-(σ * (2 * u - u ^ 2)))) u := fun u => by
      have h1 : HasDerivAt (fun u : ℝ => -(σ * (2 * u - u ^ 2))) (-(σ * (2 - 2 * u))) u := by
        simpa using ((((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_pow 2 u)).const_mul σ).fun_neg
      refine (h1.exp.fun_neg.div_const (2 * σ)).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have e1 : σ * (2 * 1 - 1 ^ 2) = σ := by ring
    have e0 : σ * (2 * 0 - (0 : ℝ) ^ 2) = 0 := by ring
    rw [e1, e0, neg_zero, exp_zero]
    ring
  -- the rest is at most `1/σ²`
  have hrest : ∀ σ : ℝ, 0 < σ → 0 ≤ (∫ u in (0 : ℝ)..1, u * exp (-(σ * (2 * u - u ^ 2)))) ∧
      (∫ u in (0 : ℝ)..1, u * exp (-(σ * (2 * u - u ^ 2)))) ≤ 1 / σ ^ 2 := by
    intro σ hσ
    refine ⟨intervalIntegral.integral_nonneg zero_le_one fun u hu =>
        mul_nonneg hu.1 (exp_pos _).le, ?_⟩
    have h : ∀ u : ℝ, HasDerivAt (fun u => -((u / σ + 1 / σ ^ 2) * exp (-(σ * u))))
        (u * exp (-(σ * u))) u := fun u => by
      have h1 : HasDerivAt (fun u : ℝ => -(σ * u)) (-σ) u := by
        simpa using ((hasDerivAt_id u).const_mul σ).fun_neg
      refine ((((hasDerivAt_id u).div_const σ).add_const (1 / σ ^ 2)).mul
        h1.exp).fun_neg.congr_deriv
        ?_
      simp only [id]
      field_simp
      ring
    have hle : ∫ u in (0 : ℝ)..1, u * exp (-(σ * (2 * u - u ^ 2)))
        ≤ ∫ u in (0 : ℝ)..1, u * exp (-(σ * u)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left ?_ hσ.le))) hu.1
      have : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.2 hu.2)
      linear_combination this
    refine hle.trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h2 : 0 ≤ (1 / σ + 1 / σ ^ 2) * exp (-(σ * 1)) := by positivity
    simp only [zero_div, zero_add, mul_zero, neg_zero, exp_zero, mul_one] at h2 ⊢
    linarith
  have h1 : Tendsto (fun σ : ℝ => (1 - exp (-σ)) / 2) atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.const_sub 1).div_const (2 : ℝ)
    rwa [sub_zero] at h
  have h2 : Tendsto (fun σ : ℝ => σ * ∫ u in (0 : ℝ)..1, u * exp (-(σ * (2 * u - u ^ 2))))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
      ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with σ hσ using mul_nonneg hσ.le (hrest σ hσ).1
    · filter_upwards [eventually_gt_atTop 0] with σ hσ
      refine (mul_le_mul_of_nonneg_left (hrest σ hσ).2 hσ.le).trans_eq ?_
      field_simp
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have e : ∫ u in (0 : ℝ)..1, exp (-(σ * (2 * u - u ^ 2)))
      = (∫ u in (0 : ℝ)..1, (1 - u) * exp (-(σ * (2 * u - u ^ 2))))
        + ∫ u in (0 : ℝ)..1, u * exp (-(σ * (2 * u - u ^ 2))) := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  rw [hsub, e, hfirst σ hσ]
  field_simp

/-- On `[-1/2, 0]` the weight `1 - y²` is at least `3/4`. -/
private theorem three_quarters_le {y : ℝ} (hy : y ∈ Icc (-(1 / 2) : ℝ) 0) : 3 / 4 ≤ 1 - y ^ 2 := by
  have h : 0 ≤ (1 / 2 + y) * (1 / 2 - y) := mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])
  linear_combination h

private theorem continuousOn_outer (σ : ℝ) :
    ContinuousOn (fun y : ℝ => exp (-(σ * y ^ 2)) / (1 - y ^ 2)) (uIcc (-(1 / 2)) 0) := by
  rw [uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 0)]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy =>
    (lt_of_lt_of_le (by norm_num) (three_quarters_le hy)).ne'

/-- `√σ ∫_{-1/2}^0 e^{-σy²} → √π/2`. -/
private theorem tendsto_sqrt_mul_integral_gaussian :
    Tendsto (fun σ : ℝ => √σ * ∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2))) atTop
      (𝓝 (√π / 2)) := by
  have hg : ∫ s in Ioi (0 : ℝ), exp (-1 * s ^ 2) = √π / 2 := by
    rw [integral_gaussian_Ioi, div_one]
  have hgi : IntegrableOn (fun s : ℝ => exp (-1 * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn
  -- the Gaussian part
  have hG : ∀ σ : ℝ, 0 < σ → √σ * ∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2))
      = ∫ s in (0 : ℝ)..(√σ / 2), exp (-1 * s ^ 2) := by
    intro σ hσ
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := 1 / 2)
      fun y : ℝ => exp (-(σ * y ^ 2))
    rw [neg_zero] at h1
    simp only [neg_sq] at h1
    have h2 := smul_integral_comp_mul_left (a := 0) (b := 1 / 2)
      (fun s : ℝ => exp (-1 * s ^ 2)) (√σ)
    rw [mul_zero, smul_eq_mul] at h2
    rw [← h1, show √σ / 2 = √σ * (1 / 2) by ring, ← h2]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [mul_pow, sq_sqrt hσ.le, neg_one_mul]
  have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 hgi
    (tendsto_sqrt_atTop.atTop_div_const (two_pos (α := ℝ)))
  rw [hg] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ using (hG σ hσ).symm

/-- The factor `1/(1 - y²)` changes the Gaussian integral by a term of the order `1/σ`. -/
private theorem sqrt_mul_integral_outer_sub_mem {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ √σ * (∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2)) / (1 - y ^ 2))
        - √σ * (∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2))) ∧
      √σ * (∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2)) / (1 - y ^ 2))
        - √σ * (∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2))) ≤ √σ * (4 / (3 * σ)) := by
  have hi : IntervalIntegrable (fun y : ℝ => exp (-(σ * y ^ 2))) volume (-(1 / 2)) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hiq := (continuousOn_outer σ).intervalIntegrable (μ := volume)
  rw [← mul_sub, ← intervalIntegral.integral_sub hiq hi]
  have hpt : ∀ y ∈ Icc (-(1 / 2) : ℝ) 0,
      0 ≤ exp (-(σ * y ^ 2)) / (1 - y ^ 2) - exp (-(σ * y ^ 2)) ∧
        exp (-(σ * y ^ 2)) / (1 - y ^ 2) - exp (-(σ * y ^ 2)) ≤ 4 / (3 * σ) * 2 := by
    intro y hy
    have h34 := three_quarters_le hy
    have h0 : 1 - y ^ 2 ≠ 0 := (lt_of_lt_of_le (by norm_num) h34).ne'
    have e : exp (-(σ * y ^ 2)) / (1 - y ^ 2) - exp (-(σ * y ^ 2))
        = y ^ 2 * exp (-(σ * y ^ 2)) / (1 - y ^ 2) := by
      field_simp
      ring
    have hy2 : y ^ 2 * exp (-(σ * y ^ 2)) ≤ 1 / σ := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hσ, one_mul, mul_comm]
      linarith [add_one_le_exp (σ * y ^ 2)]
    rw [e]
    refine ⟨div_nonneg (by positivity) (le_trans (by norm_num) h34), ?_⟩
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h34)]
    refine hy2.trans ?_
    have h5 : 4 / (3 * σ) * 2 * (3 / 4) = 2 / σ := by
      field_simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h34 (by positivity))
    rw [h5]
    exact div_le_div_of_nonneg_right one_le_two hσ.le
  refine ⟨mul_nonneg (sqrt_nonneg _) (intervalIntegral.integral_nonneg (by norm_num)
      fun y hy => (hpt y hy).1),
    mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)⟩
  refine (intervalIntegral.integral_mono_on (g := fun _ => 4 / (3 * σ) * 2) (by norm_num)
    (hiq.sub hi)
    intervalIntegrable_const fun y hy => (hpt y hy).2).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `√σ ∫_{-1/2}^0 e^{-σy²}/(1 - y²) → √π/2`. -/
private theorem tendsto_outer :
    Tendsto (fun σ : ℝ => √σ * ∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2)) / (1 - y ^ 2))
      atTop (𝓝 (√π / 2)) := by
  have h2 : Tendsto (fun σ : ℝ => √σ * (∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2)) / (1 - y ^ 2))
      - √σ * ∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun σ : ℝ => √σ * (4 / (3 * σ))) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul (4 / 3 : ℝ)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with σ hσ
      have h1 := (sqrt_pos.2 hσ).ne'
      have h2 := sq_sqrt hσ.le
      simp only [Function.comp_apply]
      field_simp
      rw [h2]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with σ hσ using (sqrt_mul_integral_outer_sub_mem hσ).1
    · filter_upwards [eventually_gt_atTop 0] with σ hσ using (sqrt_mul_integral_outer_sub_mem hσ).2
  have h := h2.add tendsto_sqrt_mul_integral_gaussian
  rw [zero_add] at h
  exact h.congr fun σ => sub_add_cancel _ _

/-- The integrand of the passage time, times `e^{-σ}`. -/
private theorem exp_neg_mul_passageIntegrand (σ y : ℝ) :
    exp (-σ) * passageIntegrand (fun z => σ * (1 - z ^ 2)) y
      = exp (-(σ * y ^ 2)) * (∫ x in (-1 : ℝ)..y, exp (-(σ * (1 - x ^ 2)))) / (1 - y ^ 2) := by
  have e : exp (-σ) * exp (σ * (1 - y ^ 2)) = exp (-(σ * y ^ 2)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [passageIntegrand, ← e]
  ring

/-- Near the pole, `-1 ≤ y ≤ -1/2`, the integrand is exponentially small. -/
private theorem abs_integral_near_pole_le {σ : ℝ} (hσ : 0 < σ) :
    |∫ y in (-1 : ℝ)..(-(1 / 2)), exp (-σ) * passageIntegrand (fun z => σ * (1 - z ^ 2)) y|
      ≤ exp (-(σ / 4)) := by
  have hw : Continuous fun x : ℝ => exp (-(σ * (1 - x ^ 2))) := by fun_prop
  set I : ℝ → ℝ := fun y => ∫ x in (-1 : ℝ)..y, exp (-(σ * (1 - x ^ 2))) with hI
  have hI0 : ∀ y : ℝ, -1 ≤ y → 0 ≤ I y := fun y hy =>
    intervalIntegral.integral_nonneg hy fun _ _ => (exp_pos _).le
  have h := norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := -(1 / 2))
    (C := exp (-(σ / 4)))
    (f := fun y => exp (-σ) * passageIntegrand (fun z => σ * (1 - z ^ 2)) y) fun y hy => by
    rw [uIoc_of_le (by norm_num)] at hy
    have hy0 : y ∈ Ioc (-1 : ℝ) 0 := ⟨hy.1, hy.2.trans (by norm_num)⟩
    have h1 := one_sub_sq_pos_of_mem hy0
    have hIle : I y ≤ 1 - y ^ 2 := by
      have h3 : I y ≤ y + 1 := by
        have h := intervalIntegral.integral_mono_on (g := fun _ => (1 : ℝ)) (μ := volume)
          hy.1.le
          (hw.intervalIntegrable _ _) intervalIntegrable_const fun x hx => by
            have hx1 : 0 ≤ (1 - x) * (1 + x) :=
              mul_nonneg (by linarith [hx.2, hy0.2]) (by linarith [hx.1])
            have hx2 : 0 ≤ 1 - x ^ 2 := by linear_combination hx1
            exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hσ.le hx2))
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add] at h
      have h4 : 0 ≤ (1 + y) * (-y) := mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])
      have h5 : y + 1 ≤ 1 - y ^ 2 := by linear_combination h4
      exact h3.trans h5
    rw [exp_neg_mul_passageIntegrand, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le (hI0 y hy.1.le)) h1.le),
      div_le_iff₀ h1]
    refine mul_le_mul (exp_le_exp.2 (neg_le_neg ?_)) hIle (hI0 y hy.1.le) (exp_pos _).le
    have h6 : 0 ≤ (-y - 1 / 2) * (1 / 2 - y) :=
      mul_nonneg (by linarith [hy.2]) (by linarith [hy.2])
    have h7 : 1 / 4 ≤ y ^ 2 := by linear_combination h6
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h7 hσ.le
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [show |(-(1 / 2) : ℝ) - -1| = 1 / 2 by norm_num]
  exact mul_le_of_le_one_right (exp_pos _).le (by norm_num)

/-- Away from the pole, `-1/2 ≤ y ≤ 0`, the inner integral may be taken up to the equator. -/
private theorem abs_integral_away_sub_le {σ : ℝ} (hσ : 0 < σ) :
    |(∫ y in (-(1 / 2) : ℝ)..0, exp (-σ) * passageIntegrand (fun z => σ * (1 - z ^ 2)) y)
        - (∫ x in (-1 : ℝ)..0, exp (-(σ * (1 - x ^ 2))))
          * ∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2)) / (1 - y ^ 2)|
      ≤ exp (-(σ / 4)) := by
  have hw : Continuous fun x : ℝ => exp (-(σ * (1 - x ^ 2))) := by fun_prop
  set I : ℝ → ℝ := fun y => ∫ x in (-1 : ℝ)..y, exp (-(σ * (1 - x ^ 2))) with hI
  have hU : Continuous fun z : ℝ => σ * (1 - z ^ 2) := by fun_prop
  have h2 : IntervalIntegrable (fun y => exp (-σ) * passageIntegrand (fun z => σ * (1 - z ^ 2)) y)
      volume (-(1 / 2)) 0 := by
    refine ((intervalIntegrable_passageIntegrand hU).mono_set ?_).const_mul _
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num)
  have hiq := ((continuousOn_outer σ).intervalIntegrable (μ := volume)).const_mul (I 0)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h2 hiq]
  have h := norm_integral_le_of_norm_le_const (a := (-(1 / 2) : ℝ)) (b := 0)
    (C := exp (-(σ / 4)))
    (f := fun y => exp (-σ) * passageIntegrand (fun z => σ * (1 - z ^ 2)) y
      - I 0 * (exp (-(σ * y ^ 2)) / (1 - y ^ 2))) fun y hy => by
    rw [uIoc_of_le (by norm_num)] at hy
    have hy' : y ∈ Icc (-(1 / 2) : ℝ) 0 := ⟨hy.1.le, hy.2⟩
    have h34 := three_quarters_le hy'
    have h1 : 0 < 1 - y ^ 2 := lt_of_lt_of_le (by norm_num) h34
    have hsplit : I 0 - I y = ∫ x in y..0, exp (-(σ * (1 - x ^ 2))) :=
      intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _)
        (hw.intervalIntegrable _ _)
    have hR0 : 0 ≤ ∫ x in y..0, exp (-(σ * (1 - x ^ 2))) :=
      intervalIntegral.integral_nonneg hy.2 fun _ _ => (exp_pos _).le
    have hR1 : ∫ x in y..0, exp (-(σ * (1 - x ^ 2))) ≤ exp (-(σ * (3 / 4))) * (1 / 2) := by
      have h := intervalIntegral.integral_mono_on (g := fun _ => exp (-(σ * (3 / 4))))
          (μ := volume)
        hy.2
        (hw.intervalIntegrable _ _) intervalIntegrable_const fun x hx =>
          exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
            (three_quarters_le ⟨hy'.1.trans hx.1, hx.2⟩) hσ.le))
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h
      refine h.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hy.1]) (exp_pos _).le
    have e : exp (-σ) * passageIntegrand (fun z => σ * (1 - z ^ 2)) y
          - I 0 * (exp (-(σ * y ^ 2)) / (1 - y ^ 2))
        = -(exp (-(σ * y ^ 2)) * (∫ x in y..0, exp (-(σ * (1 - x ^ 2)))) / (1 - y ^ 2)) := by
      rw [exp_neg_mul_passageIntegrand, ← hsplit]
      ring
    rw [e, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le hR0) h1.le), div_le_iff₀ h1]
    have h8 : exp (-(σ * y ^ 2)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hσ.le (sq_nonneg _)))
    have h9 : exp (-(σ * (3 / 4))) ≤ exp (-(σ / 4)) := exp_le_exp.2 (by linarith)
    refine (mul_le_mul h8 (hR1.trans (mul_le_mul_of_nonneg_right h9 (by norm_num))) hR0
      zero_le_one).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) h34) (exp_pos _).le
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [show |(0 : ℝ) - -(1 / 2)| = 1 / 2 by norm_num]
  exact mul_le_of_le_one_right (exp_pos _).le (by norm_num)

/-- The integral in the passage time from the pole, up to the factor `e^σ`. -/
private theorem tendsto_barrier_integral :
    Tendsto (fun σ : ℝ => σ ^ (3 / 2 : ℝ) * exp (-σ)
      * ∫ y in (-1 : ℝ)..0, passageIntegrand (fun z => σ * (1 - z ^ 2)) y) atTop (𝓝 (√π / 4)) := by
  set I : ℝ → ℝ → ℝ := fun σ y => ∫ x in (-1 : ℝ)..y, exp (-(σ * (1 - x ^ 2))) with hI
  set J : ℝ → ℝ := fun σ => ∫ y in (-(1 / 2) : ℝ)..0, exp (-(σ * y ^ 2)) / (1 - y ^ 2) with hJ
  have hU : ∀ σ : ℝ, Continuous fun z : ℝ => σ * (1 - z ^ 2) := fun σ => by fun_prop
  -- the error
  have herr : ∀ σ : ℝ, 0 < σ →
      |exp (-σ) * (∫ y in (-1 : ℝ)..0, passageIntegrand (fun z => σ * (1 - z ^ 2)) y)
        - I σ 0 * J σ| ≤ 2 * exp (-(σ / 4)) := by
    intro σ hσ
    have hint := intervalIntegrable_passageIntegrand (hU σ)
    have hsub1 : uIcc (-1 : ℝ) (-(1 / 2)) ⊆ uIcc (-1) 0 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_right (by norm_num)
    have hsub2 : uIcc (-(1 / 2) : ℝ) 0 ⊆ uIcc (-1) 0 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_left (by norm_num)
    have h1 := (hint.mono_set hsub1).const_mul (exp (-σ))
    have h2 := (hint.mono_set hsub2).const_mul (exp (-σ))
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    rw [add_sub_assoc, two_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_integral_near_pole_le hσ) (abs_integral_away_sub_le hσ))
  -- the limit of the leading term and of the error
  have hmain : Tendsto (fun σ : ℝ => (σ * I σ 0) * (√σ * J σ)) atTop (𝓝 (√π / 4)) := by
    have h := tendsto_inner_total.mul tendsto_outer
    rwa [show (1 / 2 : ℝ) * (√π / 2) = √π / 4 by ring] at h
  have hpow : ∀ σ : ℝ, 0 < σ → σ ^ (3 / 2 : ℝ) = σ * √σ := fun σ hσ => by
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hσ, rpow_one]
  have hsmall : Tendsto (fun σ : ℝ => σ ^ (3 / 2 : ℝ) * exp (-σ)
      * (∫ y in (-1 : ℝ)..0, passageIntegrand (fun z => σ * (1 - z ^ 2)) y)
        - (σ * I σ 0) * (√σ * J σ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun σ : ℝ => 2 * (σ ^ (3 / 2 : ℝ) * exp (-(1 / 4) * σ))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) (1 / 4)
        (by norm_num)).const_mul (2 : ℝ)
      rwa [mul_zero] at h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    have e : σ ^ (3 / 2 : ℝ) * exp (-σ)
          * (∫ y in (-1 : ℝ)..0, passageIntegrand (fun z => σ * (1 - z ^ 2)) y)
          - (σ * I σ 0) * (√σ * J σ)
        = σ ^ (3 / 2 : ℝ) * (exp (-σ)
          * (∫ y in (-1 : ℝ)..0, passageIntegrand (fun z => σ * (1 - z ^ 2)) y)
            - I σ 0 * J σ) := by
      rw [hpow σ hσ]
      ring
    have h0 : 0 ≤ σ ^ (3 / 2 : ℝ) := rpow_nonneg hσ.le _
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, mul_left_comm,
      show -(1 / 4) * σ = -(σ / 4) by ring]
    exact mul_le_mul_of_nonneg_left (herr σ hσ) h0
  have h := hsmall.add hmain
  rw [zero_add] at h
  exact h.congr fun σ => sub_add_cancel _ _

/-- **The law of Arrhenius.** For the barrier `U = σ(1 - z²)` the mean time from the pole to the
equator is asymptotically `√π e^σ/(4 D σ^{3/2})`. -/
theorem isEquivalent_passageTime_barrier (hD : D ≠ 0) :
    (fun σ : ℝ => passageTime D (fun z => σ * (1 - z ^ 2)) (-1))
      ~[atTop] fun σ => √π * exp σ / (4 * D * σ ^ (3 / 2 : ℝ)) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with σ hσ
    have h1 := (rpow_pos_of_pos hσ (3 / 2)).ne'
    have h2 := (sqrt_pos.2 pi_pos).ne'
    exact div_ne_zero (mul_ne_zero h2 (exp_pos _).ne')
      (mul_ne_zero (mul_ne_zero four_ne_zero hD) h1)
  · have h := tendsto_barrier_integral.const_mul (4 / √π)
    have h2 := (sqrt_pos.2 pi_pos).ne'
    rw [show 4 / √π * (√π / 4) = 1 by field_simp] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    have h1 := (rpow_pos_of_pos hσ (3 / 2)).ne'
    have h3 := (exp_pos σ).ne'
    rw [Pi.div_apply, passageTime, exp_neg]
    field_simp

end PhysicsMath.CondensedMatter.Micromagnetism
