module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import PhysicsMath.ClassicalMechanics.Pendulum.Motion
public import PhysicsMath.Mathematics.GaussAGM

/-!
# The period of the pendulum

The period `T = 4K(sin(θ₀/2))/ν` of the pendulum released at rest from `θ₀`: the integral over a
swing, Gauss's formula with the arithmetic–geometric mean, and how `T` depends on the amplitude.

## Physical assumptions
Those of `Pendulum/Motion.lean`.

## Main results
- `pendulumPeriod_eq_integral`: `T = 2∫_{-θ₀}^{θ₀} dθ/√(2ν²(cos θ - cos θ₀))`, the time of two
  swings, since `θ'² = 2ν²(cos θ - cos θ₀)`
- `pendulumPeriod_eq_agm`: **Gauss**, `T = 2π/(ν M(1, cos(θ₀/2)))`
- `period_ratio_bounds`: `1 ≤ T/T₀ ≤ 1/√(cos(θ₀/2))` with `T₀ = 2π/ν`
- `strictMonoOn_pendulumPeriod`: the period grows with the amplitude
- `tendsto_pendulumPeriod_top`: it tends to infinity for `θ₀ → π`
- `tendsto_period_ratio_small`: `(T/T₀ - 1)/θ₀² → 1/16`

## References
- G. Almkvist, B. Berndt, *Gauss, Landen, Ramanujan, the Arithmetic-Geometric Mean, Ellipses, π,
  and the Ladies Diary*, Am. Math. Mon. **95**, 585 (1988), doi 10.2307/2323302
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory PhysicsMath.Mathematics
open NNReal (agm agm_pos agmSequences_zero agmSequences_fst_le_agm agm_le_agmSequences_snd)
open scoped NNReal

namespace PhysicsMath.ClassicalMechanics.Pendulum

variable {ν θ₀ : ℝ} {θ v : ℝ → ℝ}

/-- The angular velocity of a swing: `θ'² = 2ν²(cos θ - cos θ₀)`. -/
theorem IsPendulumMotion.velocity_sq (h : IsPendulumMotion ν θ v) (h0 : θ 0 = θ₀) (hv : v 0 = 0)
    (t : ℝ) : v t ^ 2 = 2 * ν ^ 2 * (cos (θ t) - cos θ₀) := by
  have := h.energy_eq t 0
  rw [pendulumEnergy, pendulumEnergy, h0, hv] at this
  linear_combination 2 * this

/-- **The period is the integral `∫ dθ/θ'`** over a swing there and back. -/
theorem pendulumPeriod_eq_integral (hν : 0 < ν) (hθ : θ₀ ∈ Ioo 0 π) :
    IntegrableOn (fun θ => (√(2 * ν ^ 2 * (cos θ - cos θ₀)))⁻¹) (Ioo (-θ₀) θ₀) ∧
      pendulumPeriod ν θ₀
        = 2 * ∫ θ in Ioo (-θ₀) θ₀, (√(2 * ν ^ 2 * (cos θ - cos θ₀)))⁻¹ := by
  have hθ' : θ₀ ∈ Ioo (-π) π := ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hk := sin_half_sq_lt_one hθ'
  have hk0 : 0 < sin (θ₀ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])
  have hπ := pi_div_two_pos
  set k := sin (θ₀ / 2) with hkd
  set f : ℝ → ℝ := fun ψ => 2 * arcsin (k * sin ψ) with hf
  set g : ℝ → ℝ := fun θ => (√(2 * ν ^ 2 * (cos θ - cos θ₀)))⁻¹ with hg
  have hb : ∀ ψ, -1 < k * sin ψ ∧ k * sin ψ < 1 := fun ψ => abs_lt.1 (abs_mul_sin_lt_one hk ψ)
  have hsq : ∀ ψ, 0 < 1 - k ^ 2 * sin ψ ^ 2 := fun ψ => by
    rw [← mul_pow]
    exact sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_mul_sin_lt_one hk ψ))
  set f' : ℝ → ℝ := fun ψ => 2 * (k * cos ψ / √(1 - k ^ 2 * sin ψ ^ 2)) with hf'
  have hd : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2),
      HasDerivWithinAt f (f' ψ) (Ioo (-(π / 2)) (π / 2)) ψ := fun ψ _ => by
    have h1 := (hasDerivAt_arcsin (hb ψ).1.ne' (hb ψ).2.ne).comp ψ
      ((hasDerivAt_sin ψ).const_mul k)
    refine ((h1.const_mul 2).congr_deriv ?_).hasDerivWithinAt
    simp only [hf', mul_pow]
    ring
  have hmono : StrictMonoOn f (Icc (-(π / 2)) (π / 2)) := fun a ha b hb' hab =>
    mul_lt_mul_of_pos_left (strictMonoOn_arcsin ⟨(hb a).1.le, (hb a).2.le⟩
      ⟨(hb b).1.le, (hb b).2.le⟩
      (mul_lt_mul_of_pos_left (strictMonoOn_sin ha hb' hab) hk0)) two_pos
  have fk : f (π / 2) = θ₀ := by
    simp only [hf, sin_pi_div_two, mul_one, hkd]
    rw [arcsin_sin (by linarith [hθ'.1]) (by linarith [hθ'.2])]
    ring
  have fk' : f (-(π / 2)) = -θ₀ := by
    have : f (-(π / 2)) = -f (π / 2) := by simp [hf, arcsin_neg]
    rw [this, fk]
  have himg : f '' Ioo (-(π / 2)) (π / 2) = Ioo (-θ₀) θ₀ := by
    have hc : Continuous f := by fun_prop
    refine Subset.antisymm (image_subset_iff.2 fun ψ hψ => ?_) ?_
    · have h1 := hmono (left_mem_Icc.2 (by linarith)) (Ioo_subset_Icc_self hψ) hψ.1
      have h2 := hmono (Ioo_subset_Icc_self hψ) (right_mem_Icc.2 (by linarith)) hψ.2
      rw [fk'] at h1
      rw [fk] at h2
      exact ⟨h1, h2⟩
    · have := intermediate_value_Ioo (by linarith : -(π / 2) ≤ π / 2) hc.continuousOn
      rwa [fk, fk'] at this
  have hinj : InjOn f (Ioo (-(π / 2)) (π / 2)) := (hmono.mono Ioo_subset_Icc_self).injOn
  have key : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2),
      |f' ψ| • g (f ψ) = ν⁻¹ * (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹ := by
    intro ψ hψ
    have hc := cos_pos_of_mem_Ioo hψ
    have e : 2 * ν ^ 2 * (cos (f ψ) - cos θ₀) = (2 * ν * k * cos ψ) ^ 2 := by
      have c1 : ∀ x : ℝ, cos (2 * x) = 1 - 2 * sin x ^ 2 := fun x => by
        rw [cos_two_mul, cos_sq']
        ring
      have c2 : cos θ₀ = 1 - 2 * k ^ 2 := by
        rw [hkd, ← c1]
        congr 1
        ring
      rw [c2]
      simp only [hf]
      rw [c1, sin_arcsin (hb ψ).1.le (hb ψ).2.le]
      linear_combination (-4 * ν ^ 2 * k ^ 2) * sin_sq_add_cos_sq ψ
    have hs := (sqrt_pos.2 (hsq ψ)).ne'
    have h0 : 0 ≤ 2 * ν * k * cos ψ := by positivity
    rw [hg]
    dsimp only
    rw [e, sqrt_sq h0, smul_eq_mul, hf']
    dsimp only
    rw [abs_of_nonneg (by positivity)]
    have := hc.ne'
    have := hk0.ne'
    have := hν.ne'
    field_simp
  have hcont : Continuous fun ψ => ν⁻¹ * (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹ :=
    continuous_const.mul ((by fun_prop : Continuous fun ψ => √(1 - k ^ 2 * sin ψ ^ 2)).inv₀
      fun ψ => (sqrt_pos.2 (hsq ψ)).ne')
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj g
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj g).2
    ((hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun ψ hψ => (key ψ hψ).symm) measurableSet_Ioo)
  rw [himg] at h1 h2
  refine ⟨h2, ?_⟩
  rw [h1, setIntegral_congr_fun measurableSet_Ioo key, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
  · have even : ∫ ψ in -(π / 2)..0, (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹ = ellipticF k (π / 2) := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := π / 2)
        (fun ψ => (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹)
      simp only [sin_neg, neg_sq, neg_zero] at this
      exact this.symm
    rw [even, ← ellipticF, pendulumPeriod, ← hkd]
    ring
  all_goals
    exact ((by fun_prop : Continuous fun ψ => √(1 - k ^ 2 * sin ψ ^ 2)).inv₀
      fun ψ => (sqrt_pos.2 (hsq ψ)).ne').intervalIntegrable _ _

/-- The arithmetic–geometric mean `M(1, cos(θ₀/2))`. -/
noncomputable def periodMean (θ₀ : ℝ) : ℝ := agm 1 (cos (θ₀ / 2)).toNNReal

/-- **Gauss's formula** `T = 2π/(ν M(1, cos(θ₀/2)))`. -/
theorem pendulumPeriod_eq_agm (hθ : θ₀ ∈ Ioo (-π) π) :
    pendulumPeriod ν θ₀ = 2 * π / (ν * periodMean θ₀) := by
  have hc : 0 ≤ cos (θ₀ / 2) :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).le
  have e : √(1 - sin (θ₀ / 2) ^ 2) = cos (θ₀ / 2) := by rw [← cos_sq', sqrt_sq hc]
  rw [pendulumPeriod, ellipticF_eq_agm (sin_half_sq_lt_one hθ), e, periodMean]
  ring

private theorem periodMean_bounds (hθ : θ₀ ∈ Ioo (-π) π) :
    0 < periodMean θ₀ ∧ √(cos (θ₀ / 2)) ≤ periodMean θ₀
      ∧ periodMean θ₀ ≤ (1 + cos (θ₀ / 2)) / 2 := by
  have hc : 0 < cos (θ₀ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h0 := agm_pos one_pos (Real.toNNReal_pos.2 hc)
  have h1 := agmSequences_fst_le_agm (x := 1) (y := (cos (θ₀ / 2)).toNNReal) 0
  have h2 := agm_le_agmSequences_snd (x := 1) (y := (cos (θ₀ / 2)).toNNReal) 0
  rw [agmSequences_zero] at h1 h2
  refine ⟨NNReal.coe_pos.2 h0, ?_, ?_⟩
  · have := NNReal.coe_le_coe.2 h1
    simpa [periodMean, hc.le] using this
  · have := NNReal.coe_le_coe.2 h2
    simpa [periodMean, hc.le] using this

private theorem period_ratio_eq (hν : ν ≠ 0) (hθ : θ₀ ∈ Ioo (-π) π) :
    pendulumPeriod ν θ₀ / (2 * π / ν) = (periodMean θ₀)⁻¹ := by
  have := (periodMean_bounds hθ).1.ne'
  have := pi_ne_zero
  rw [pendulumPeriod_eq_agm hθ]
  field_simp

/-- **Bounds for the period**: `1 ≤ T/T₀ ≤ 1/√(cos(θ₀/2))` with the period `T₀ = 2π/ν` of small
swings. -/
theorem period_ratio_bounds (hν : ν ≠ 0) (hθ : θ₀ ∈ Ioo (-π) π) :
    1 ≤ pendulumPeriod ν θ₀ / (2 * π / ν)
      ∧ pendulumPeriod ν θ₀ / (2 * π / ν) ≤ (√(cos (θ₀ / 2)))⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := periodMean_bounds hθ
  have hc : 0 < cos (θ₀ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [period_ratio_eq hν hθ]
  refine ⟨(one_le_inv₀ h0).2 (h2.trans ?_), inv_anti₀ (sqrt_pos.2 hc) h1⟩
  linarith [cos_le_one (θ₀ / 2)]

/-- **The period grows strictly with the amplitude.** -/
theorem strictMonoOn_pendulumPeriod (hν : 0 < ν) :
    StrictMonoOn (pendulumPeriod ν) (Ico 0 π) := by
  intro a ha b hb hab
  have mem : ∀ c ∈ Ico (0 : ℝ) π, c ∈ Ioo (-π) π := fun c hc =>
    ⟨by linarith [hc.1, pi_pos], hc.2⟩
  set k := sin (a / 2) with hk
  set l := sin (b / 2) with hl
  have hk0 : 0 ≤ k :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.2, pi_pos])
  have hkl : k < l := strictMonoOn_sin ⟨by linarith [ha.1, pi_pos], by linarith [ha.2]⟩
    ⟨by linarith [hb.1, pi_pos], by linarith [hb.2]⟩ (by linarith)
  have hk1 : k ^ 2 < 1 := sin_half_sq_lt_one (mem a ha)
  have hl1 : l ^ 2 < 1 := sin_half_sq_lt_one (mem b hb)
  have hsq : ∀ m : ℝ, m ^ 2 < 1 → ∀ ψ, 0 < 1 - m ^ 2 * sin ψ ^ 2 := fun m hm ψ =>
    sub_pos.2 ((mul_le_of_le_one_right (sq_nonneg m) (sin_sq_le_one ψ)).trans_lt hm)
  have hc : ∀ m : ℝ, m ^ 2 < 1 → Continuous fun ψ => (√(1 - m ^ 2 * sin ψ ^ 2))⁻¹ := fun m hm =>
    (by fun_prop : Continuous fun ψ => √(1 - m ^ 2 * sin ψ ^ 2)).inv₀
      fun ψ => (sqrt_pos.2 (hsq m hm ψ)).ne'
  have hsq' : k ^ 2 < l ^ 2 := pow_lt_pow_left₀ hkl hk0 two_ne_zero
  have le : ∀ ψ, (√(1 - k ^ 2 * sin ψ ^ 2))⁻¹ ≤ (√(1 - l ^ 2 * sin ψ ^ 2))⁻¹ := fun ψ =>
    inv_anti₀ (sqrt_pos.2 (hsq l hl1 ψ)) (sqrt_le_sqrt
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hsq'.le (sq_nonneg _)) _))
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    pi_div_two_pos (hc k hk1).continuousOn (hc l hl1).continuousOn (fun ψ _ => le ψ)
    ⟨π / 2, ⟨pi_div_two_pos.le, le_rfl⟩, by
      refine inv_strictAnti₀ (sqrt_pos.2 (hsq l hl1 _))
        (sqrt_lt_sqrt (hsq l hl1 _).le ?_)
      rw [sin_pi_div_two]
      linarith⟩
  unfold pendulumPeriod ellipticF
  rw [← hk, ← hl]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h four_pos) hν

/-- **Near the top the period grows without bound.** -/
theorem tendsto_pendulumPeriod_top (hν : 0 < ν) :
    Tendsto (pendulumPeriod ν) (𝓝[<] π) atTop := by
  have hc : Tendsto (fun θ₀ : ℝ => cos (θ₀ / 2)) (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun θ₀ : ℝ => cos (θ₀ / 2)) (𝓝 π) (𝓝 (cos (π / 2))) :=
        (by fun_prop : Continuous fun θ₀ : ℝ => cos (θ₀ / 2)).tendsto π
      rw [cos_pi_div_two] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT pi_pos] with a ha
      exact cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], by linarith [ha.2]⟩
  have h1 : Tendsto (fun θ₀ : ℝ => log (1 + π / 2 / cos (θ₀ / 2)) * (4 / ν)) (𝓝[<] π) atTop := by
    refine (tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ ?_)).atTop_mul_const
      (by positivity)
    exact (tendsto_inv_nhdsGT_zero.comp hc).const_mul_atTop pi_div_two_pos
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with a ha
  have hmem : a ∈ Ioo (-π) π := ⟨by linarith [ha.1, pi_pos], ha.2⟩
  have hcos : 0 ≤ cos (a / 2) :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [hmem.2]⟩).le
  have h := log_le_ellipticF (sin_half_sq_lt_one hmem)
  rw [← cos_sq', sqrt_sq hcos] at h
  unfold pendulumPeriod
  rw [mul_div_right_comm, mul_comm (4 / ν)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem tendsto_one_sub_cos_half :
    Tendsto (fun x : ℝ => (1 - cos (x / 2)) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 8)) := by
  have h : Tendsto (fun x : ℝ => sinc (x / 4) ^ 2 / 8) (𝓝[>] 0) (𝓝 (1 / 8)) := by
    have : Tendsto (fun x : ℝ => sinc (x / 4) ^ 2 / 8) (𝓝 0) (𝓝 (sinc (0 / 4) ^ 2 / 8)) :=
      (((continuous_sinc.comp (continuous_id.div_const 4)).pow 2).div_const 8).tendsto 0
    rw [zero_div, sinc_zero, one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have e : cos (x / 2) = 1 - 2 * sin (x / 4) ^ 2 := by
    rw [show x / 2 = 2 * (x / 4) by ring, cos_two_mul, cos_sq']
    ring
  have hx4 : x / 4 ≠ 0 := by positivity
  rw [sinc_of_ne_zero hx4, e]
  field_simp
  ring

/-- **The first correction for small amplitudes**: `(T/T₀ - 1)/θ₀² → 1/16`. -/
theorem tendsto_period_ratio_small (hν : ν ≠ 0) :
    Tendsto (fun θ₀ => (pendulumPeriod ν θ₀ / (2 * π / ν) - 1) / θ₀ ^ 2) (𝓝[>] 0)
      (𝓝 (1 / 16)) := by
  have hcos : Tendsto (fun x : ℝ => cos (x / 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun x : ℝ => cos (x / 2)) (𝓝 0) (𝓝 (cos (0 / 2))) :=
      (by fun_prop : Continuous fun x : ℝ => cos (x / 2)).tendsto 0
    rw [zero_div, cos_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun x : ℝ => √(cos (x / 2))) (𝓝[>] 0) (𝓝 1) := by
    simpa using hcos.sqrt
  have lo : Tendsto (fun x : ℝ => (1 - cos (x / 2)) / x ^ 2 / (1 + cos (x / 2))) (𝓝[>] 0)
      (𝓝 (1 / 16)) := by
    have := tendsto_one_sub_cos_half.div (hcos.const_add 1) (by norm_num)
    rwa [show (1 / 8 : ℝ) / (1 + 1) = 1 / 16 by norm_num] at this
  have hi : Tendsto (fun x : ℝ => (1 - cos (x / 2)) / x ^ 2
      / (√(cos (x / 2)) * (1 + √(cos (x / 2))))) (𝓝[>] 0) (𝓝 (1 / 16)) := by
    have := tendsto_one_sub_cos_half.div (hsqrt.mul (hsqrt.const_add 1)) (by norm_num)
    rwa [show (1 / 8 : ℝ) / (1 * (1 + 1)) = 1 / 16 by norm_num] at this
  have mem : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  all_goals
    filter_upwards [mem] with x hx
    have hmem : x ∈ Ioo (-π) π := ⟨by linarith [hx.1, pi_pos], hx.2⟩
    have hc : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    obtain ⟨h0, h1, h2⟩ := periodMean_bounds hmem
    rw [period_ratio_eq hν hmem, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg x)
  · have e : (1 - cos (x / 2)) / (1 + cos (x / 2)) = ((1 + cos (x / 2)) / 2)⁻¹ - 1 := by
      have : 1 + cos (x / 2) ≠ 0 := by positivity
      field_simp
      ring
    rw [e]
    exact sub_le_sub_right (inv_anti₀ h0 h2) 1
  · set s := √(cos (x / 2)) with hs
    have hs0 : 0 < s := sqrt_pos.2 hc
    have e : (1 - cos (x / 2)) / (s * (1 + s)) = s⁻¹ - 1 := by
      have : cos (x / 2) = s ^ 2 := (sq_sqrt hc.le).symm
      have : 1 + s ≠ 0 := by positivity
      rw [‹cos (x / 2) = s ^ 2›]
      field_simp
      ring
    rw [e]
    exact sub_le_sub_right (inv_anti₀ hs0 h1) 1

end PhysicsMath.ClassicalMechanics.Pendulum
