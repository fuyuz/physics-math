module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.LogGeometricIntegral

/-!
# The spectrum of the three photons of positronium (Ore and Powell)

The triplet of positronium cannot turn into two photons (`Positronium.lean`). It decays into three
photons with the energies `xᵢ m`, `x₁ + x₂ + x₃ = 2`, with the density

`F = ((1 - x₁)/(x₂x₃))² + ((1 - x₂)/(x₁x₃))² + ((1 - x₃)/(x₁x₂))²`.

The integral over the energy of a second photon is the spectrum of one photon, and the integral of
the spectrum, that of `F` over the triangle of the energies, is `π² - 9`.

## Physical assumptions
The density `F` is the energy dependence of the squared amplitude of lowest order: an input, not
derived here. The rate is in `ThreePhotonRate.lean`.

## Main definitions
- `orePowellDensity`, `orePowellSpectrum`

## Main results
- `integral_orePowellDensity`: **the spectrum of one photon**
- `integral_orePowellSpectrum`: **its integral is `π² - 9`**

## References
- A. Ore, J. L. Powell, *Three-Photon Annihilation of an Electron-Positron Pair*, Phys. Rev.
  **75**, 1696 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.PairProcesses

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- **The density of Ore and Powell**, for the photon energies in units of the electron mass. -/
noncomputable def orePowellDensity (x₁ x₂ x₃ : ℝ) : ℝ :=
  ((1 - x₁) / (x₂ * x₃)) ^ 2 + ((1 - x₂) / (x₁ * x₃)) ^ 2 + ((1 - x₃) / (x₁ * x₂)) ^ 2

/-- **The spectrum of one photon**:
`2 [x(1-x)/(2-x)² - 2(1-x)² ln(1-x)/(2-x)³ + (2-x)/x + 2(1-x) ln(1-x)/x²]`. -/
noncomputable def orePowellSpectrum (x : ℝ) : ℝ :=
  2 * (x * (1 - x) / (2 - x) ^ 2 - 2 * (1 - x) ^ 2 * log (1 - x) / (2 - x) ^ 3
    + (2 - x) / x + 2 * (1 - x) * log (1 - x) / x ^ 2)

/-- **The spectrum of one photon** is the integral of the density over the energy of a second
photon. -/
theorem integral_orePowellDensity {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∫ y in (1 - x)..1, orePowellDensity x y (2 - x - y) = orePowellSpectrum x := by
  set s := 2 - x with hs
  set c := 1 - x with hc
  have hc0 : 0 < c := sub_pos.2 h1
  have hcs : s = 1 + c := by rw [hs, hc]; ring
  set F : ℝ → ℝ := fun y => c ^ 2 / s ^ 2 * (-y⁻¹ + (s - y)⁻¹ + 2 / s * (log y - log (s - y)))
    + 1 / x ^ 2 * ((y - c ^ 2 * y⁻¹ - 2 * c * log y)
      - (s - y - c ^ 2 * (s - y)⁻¹ - 2 * c * log (s - y))) with hF
  have hmem : ∀ y ∈ uIcc c 1, 0 < y ∧ 0 < s - y := by
    intro y hy
    rw [uIcc_of_le (by linarith : c ≤ 1)] at hy
    exact ⟨hc0.trans_le hy.1, by linarith [hy.2]⟩
  have hd : ∀ y ∈ uIcc c 1, HasDerivAt F (orePowellDensity x y (s - y)) y := by
    intro y hy
    obtain ⟨hy0, hsy⟩ := hmem y hy
    have hz : HasDerivAt (fun y => s - y) (-1) y := (hasDerivAt_id y).const_sub s
    have hi := hasDerivAt_inv hy0.ne'
    have hj := hz.inv hsy.ne'
    have hl := hasDerivAt_log hy0.ne'
    have hm := hz.log hsy.ne'
    have h := (((hi.neg.add hj).add ((hl.sub hm).const_mul (2 / s))).const_mul
      (c ^ 2 / s ^ 2)).add (((((hasDerivAt_id y).sub (hi.const_mul (c ^ 2))).sub
        (hl.const_mul (2 * c))).sub ((hz.sub (hj.const_mul (c ^ 2))).sub
          (hm.const_mul (2 * c)))).const_mul (1 / x ^ 2))
    refine h.congr_deriv ?_
    have e1 : (1 : ℝ) - y = s - y - c := by rw [hcs]; ring
    have e2 : 1 - (s - y) = y - c := by rw [hcs]; ring
    have hs0 : s ≠ 0 := by rw [hcs]; positivity
    have := hy0.ne'
    have := hsy.ne'
    have := h0.ne'
    have key : orePowellDensity x y (s - y)
        = c ^ 2 * (y * (s - y))⁻¹ ^ 2 + 1 / x ^ 2 * ((1 - c / (s - y)) ^ 2 + (1 - c / y) ^ 2) := by
      rw [orePowellDensity, ← hc, e1, e2]
      field_simp
      ring
    have key2 : (y * (s - y))⁻¹ ^ 2
        = (s ^ 2)⁻¹ * ((y ^ 2)⁻¹ + ((s - y) ^ 2)⁻¹ + 2 / s * (y⁻¹ + (s - y)⁻¹)) := by
      field_simp
      ring
    rw [key, key2]
    field_simp
    ring
  have hint : IntervalIntegrable (fun y => orePowellDensity x y (s - y)) volume c 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hne : ∀ y ∈ uIcc c 1, y ≠ 0 ∧ s - y ≠ 0 := fun y hy =>
      ⟨(hmem y hy).1.ne', (hmem y hy).2.ne'⟩
    unfold orePowellDensity
    refine ((ContinuousOn.pow ?_ 2).add (ContinuousOn.pow ?_ 2)).add (ContinuousOn.pow ?_ 2)
    · exact continuousOn_const.div (by fun_prop) fun y hy =>
        mul_ne_zero (hne y hy).1 (hne y hy).2
    · exact (by fun_prop : ContinuousOn (fun y : ℝ => 1 - y) (uIcc c 1)).div (by fun_prop)
        fun y hy => mul_ne_zero h0.ne' (hne y hy).2
    · exact (by fun_prop : ContinuousOn (fun y : ℝ => 1 - (s - y)) (uIcc c 1)).div (by fun_prop)
        fun y hy => mul_ne_zero h0.ne' (hne y hy).1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, orePowellSpectrum, ← hc, ← hs]
  have e1 : s - 1 = c := by rw [hcs]; ring
  have e2 : s - c = 1 := by rw [hcs]; ring
  have hx : x = 1 - c := by rw [hc]; ring
  have hs0 : s ≠ 0 := by rw [hcs]; positivity
  have := hc0.ne'
  have := h0.ne'
  simp only [hF, e1, e2, log_one, inv_one]
  rw [hx] at this ⊢
  rw [hcs] at hs0 ⊢
  field_simp
  ring

/-! In the variable `y = 1 - x` the spectrum has two parts. -/

private noncomputable def spectrumRegular (y : ℝ) : ℝ :=
  2 * y * (1 - y) / (1 + y) ^ 2 - 4 * y ^ 2 * log y / (1 + y) ^ 3

private noncomputable def spectrumSingular (y : ℝ) : ℝ :=
  2 * (1 + y) / (1 - y) + 4 * y * log y / (1 - y) ^ 2

/-- The bounds `0 ≤ 2 (1 - y²) + 4 y log y ≤ 2 (1 - y)²` for `0 < y ≤ 1`, from
`(y² - 1)/2y ≤ log y ≤ 2 (y - 1)/(y + 1)`. -/
private theorem singular_numerator_bounds {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 ≤ 2 * (1 - y ^ 2) + 4 * y * log y ∧
    2 * (1 - y ^ 2) + 4 * y * log y ≤ 2 * (1 - y) ^ 2 := by
  have hl : log y ≤ 0 := log_nonpos hy0.le hy1
  -- the two inequalities
  constructor
  · have h3 := self_le_sinh_iff.2 (neg_nonneg.2 hl)
    rw [sinh_eq, neg_neg, exp_neg, exp_log hy0] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * y)
    have h5 : 4 * y * ((y⁻¹ - y) / 2) = 2 * (1 - y ^ 2) := by
      have := hy0.ne'
      field_simp
      ring
    rw [h5] at h4
    linarith
  · have h3 := le_log_one_add_of_nonneg (x := y⁻¹ - 1)
      (sub_nonneg.2 ((one_le_inv₀ hy0).2 hy1))
    rw [add_sub_cancel, log_inv] at h3
    have h4 : 2 * (y⁻¹ - 1) / (y⁻¹ - 1 + 2) = 2 * (1 - y) / (1 + y) := by
      have := hy0.ne'
      field_simp
      ring
    rw [h4, div_le_iff₀ (by linarith)] at h3
    have h6 : 4 * y * log y * (1 + y) ≤ -(8 * y * (1 - y)) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * y)]
    have h7 : (2 * (1 - y ^ 2) + 4 * y * log y) * (1 + y) ≤ 2 * (1 - y) ^ 3 := by
      nlinarith
    have h8 : 2 * (1 - y) ^ 3 ≤ 2 * (1 - y) ^ 2 * (1 + y) := by
      nlinarith [mul_nonneg (sq_nonneg (1 - y)) hy0.le]
    exact le_of_mul_le_mul_right (h7.trans h8) (by linarith)

private theorem integral_spectrumRegular :
    IntegrableOn spectrumRegular (Ioo 0 1) ∧
      ∫ y in Ioo (0 : ℝ) 1, spectrumRegular y = π ^ 2 / 3 - 3 := by
  have hu : spectrumRegular = fun y : ℝ =>
      2 * y * (1 - y) / (1 + y) ^ 2 - 4 * y ^ 2 * log y / (1 + y) ^ 3 := by
    funext y
    rw [spectrumRegular]
  rw [hu]
  set f : ℝ → ℝ := fun y =>
    2 * y * (1 - y) / (1 + y) ^ 2 - 4 * y ^ 2 * log y / (1 + y) ^ 3 with hf
  set F : ℝ → ℝ := fun y => -2 * y + 6 * log (1 + y) + 4 / (1 + y)
    - 4 * (-(2 * (y * log y / (1 + y) - log (1 + y)))
      + (y * log y * (y + 2) / (2 * (1 + y) ^ 2) - log (1 + y) / 2 + (2 * (1 + y))⁻¹))
    with hF
  set r : ℝ → ℝ := fun y => log y / (1 + y) with hr
  have hFc : ContinuousOn F (Icc 0 1) := by
    have h1 : ∀ y ∈ Icc (0 : ℝ) 1, (1 : ℝ) + y ≠ 0 := fun y hy => by linarith [hy.1]
    have h2 := continuous_mul_log
    have h3 : ContinuousOn (fun y : ℝ => log (1 + y)) (Icc 0 1) :=
      ContinuousOn.log (by fun_prop) h1
    rw [hF]
    refine ((((by fun_prop : ContinuousOn (fun y : ℝ => -2 * y) (Icc 0 1)).add
      (h3.const_smul (6 : ℝ))).add (continuousOn_const.div (by fun_prop) h1)).sub
      (ContinuousOn.const_smul (((((h2.continuousOn.div (by fun_prop) h1).sub h3).const_smul
        (2 : ℝ)).neg).add ((((h2.continuousOn.mul (by fun_prop)).div (by fun_prop)
          fun y hy => mul_ne_zero two_ne_zero (pow_ne_zero 2 (h1 y hy))).sub
            (h3.div_const 2)).add (ContinuousOn.inv₀ (by fun_prop)
              fun y hy => mul_ne_zero two_ne_zero (h1 y hy)))) (4 : ℝ)))
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f y + 4 * r y) y := by
    intro y hy
    have hy0 := hy.1
    have h1 : (1 : ℝ) + y ≠ 0 := by linarith
    have hp : HasDerivAt (fun y : ℝ => 1 + y) 1 y := (hasDerivAt_id y).const_add 1
    have hl := hp.log h1
    have hyl := (hasDerivAt_id y).mul (hasDerivAt_log hy0.ne')
    have h := (((((hasDerivAt_id y).const_mul (-2)).add (hl.const_mul 6)).add
      ((hasDerivAt_const y (4 : ℝ)).div hp h1)).sub
      (((((hyl.div hp h1).sub hl).const_mul 2).neg.add
        ((((hyl.mul ((hasDerivAt_id y).add_const 2)).div ((hp.fun_pow 2).const_mul 2)
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1))).sub (hl.div_const 2)).add
            ((hp.const_mul 2).inv (mul_ne_zero two_ne_zero h1)))).const_mul 4))
    refine h.congr_deriv ?_
    have := hy0.ne'
    simp only [hf, hr, id_eq, Pi.mul_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hlog : IntegrableOn log (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'
  have hri : IntegrableOn r (Ioo 0 1) := by
    refine hlog.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h1 : (1 : ℝ) ≤ 1 + y := by linarith [hy.1]
    rw [hr, norm_div, Real.norm_of_nonneg (zero_le_one.trans h1)]
    exact div_le_self (norm_nonneg _) h1
  have hfi : IntegrableOn f (Ioo 0 1) := by
    have h1 : IntegrableOn (fun y : ℝ => 2 * y * (1 - y) / (1 + y) ^ 2) (Ioo 0 1) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      exact (by fun_prop : ContinuousOn (fun y : ℝ => 2 * y * (1 - y)) (Icc 0 1)).div
        (by fun_prop) fun y hy => pow_ne_zero 2 (by linarith [hy.1])
    refine h1.sub ((hlog.norm.const_mul 4).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h2 : (1 : ℝ) ≤ 1 + y := by linarith [hy.1]
    have h3 : y ^ 2 ≤ (1 + y) ^ 3 :=
      (pow_le_one₀ hy.1.le hy.2.le).trans (one_le_pow₀ h2)
    rw [norm_div, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
      Real.norm_of_nonneg (sq_nonneg y), norm_pow, Real.norm_of_nonneg (zero_le_one.trans h2),
      div_le_iff₀ (pow_pos (one_pos.trans_le h2) 3)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg (log y))]
  refine ⟨hfi, ?_⟩
  have hI : IntervalIntegrable (fun y => f y + 4 * r y) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hfi.add (hri.const_mul 4))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc hd hI
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_add hfi (hri.const_mul 4), integral_const_mul, hr, integral_log_div_one_add] at h
  have e : F 1 - F 0 = -3 := by
    simp only [hF, log_one, add_zero, log_zero, mul_zero, zero_div, sub_zero]
    rw [one_add_one_eq_two]
    ring
  rw [e] at h
  linear_combination h

private theorem integral_spectrumSingular :
    IntegrableOn spectrumSingular (Ioo 0 1) ∧
      ∫ y in Ioo (0 : ℝ) 1, spectrumSingular y = 2 * π ^ 2 / 3 - 6 := by
  have hu : spectrumSingular = fun y : ℝ =>
      2 * (1 + y) / (1 - y) + 4 * y * log y / (1 - y) ^ 2 := by
    funext y
    rw [spectrumSingular]
  rw [hu]
  set g : ℝ → ℝ := fun y =>
    2 * (1 + y) / (1 - y) + 4 * y * log y / (1 - y) ^ 2 with hg
  have hgi : IntegrableOn g (Ioo 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 2) measure_Ioo_lt_top.ne
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 := hy.1
    have h1 : 0 < 1 - y := sub_pos.2 hy.2
    have e : g y = (2 * (1 - y ^ 2) + 4 * y * log y) / (1 - y) ^ 2 := by
      have := h1.ne'
      simp only [hg]
      field_simp
      ring
    obtain ⟨hlow, hup⟩ := singular_numerator_bounds hy0 hy.2.le
    rw [e, Real.norm_of_nonneg (div_nonneg hlow (sq_nonneg _)), div_le_iff₀ (pow_pos h1 2)]
    exact hup
  refine ⟨hgi, ?_⟩
  set q : ℝ → ℝ := fun y => log y / (1 - y) with hq
  set G : ℝ → ℝ := fun y => 4 * (y * log y / (1 - y)) - 2 * y with hG
  have hqi : IntegrableOn q (Ioo 0 1) := integrableOn_log_div_one_sub
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt G (g y + 4 * q y) y := by
    intro y hy
    have h1 : (1 : ℝ) - y ≠ 0 := (sub_pos.2 hy.2).ne'
    have h := ((((hasDerivAt_id y).mul (hasDerivAt_log hy.1.ne')).div
      ((hasDerivAt_id y).const_sub 1) h1).const_mul 4).sub ((hasDerivAt_id y).const_mul 2)
    refine h.congr_deriv ?_
    have := hy.1.ne'
    simp only [hg, hq, id_eq, Pi.mul_apply]
    field_simp
    ring
  have h0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt G 0 := by
      have h2 := continuous_mul_log
      exact ((h2.continuousAt.div (by fun_prop) (by norm_num)).const_smul (4 : ℝ)).sub
        (by fun_prop)
    have e : G 0 = 0 := by simp [hG]
    rw [ContinuousAt, e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto G (𝓝[<] 1) (𝓝 (-6)) := by
    have hs : Tendsto (fun y => log y / (y - 1)) (𝓝[<] 1) (𝓝 1) := by
      have h := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_log one_ne_zero))
      rw [inv_one] at h
      refine (h.mono_left (nhdsWithin_mono _ fun y hy => ne_of_lt hy)).congr fun y => ?_
      rw [slope_def_field, log_one, sub_zero]
    have hid : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := ((hid.mul hs).const_mul (-4)).sub (hid.const_mul 2)
    rw [show -4 * (1 * 1) - 2 * 1 = (-6 : ℝ) by norm_num] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1)
    have h2 : y - 1 ≠ 0 := (sub_neg.2 hy).ne
    have h3 : 1 - y ≠ 0 := (sub_pos.2 hy).ne'
    simp only [hG]
    field_simp
    ring
  have hI : IntervalIntegrable (fun y => g y + 4 * q y) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hgi.add (hqi.const_mul 4))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hI h0 h1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_add hgi (hqi.const_mul 4), integral_const_mul, hq, integral_log_div_one_sub] at h
  linear_combination h

/-- The reflection `x ↦ 1 - x` of the unit interval preserves integrals. -/
private theorem integral_Ioo_comp_one_sub {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo 0 1)) :
    IntegrableOn (fun x => u (1 - x)) (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, u (1 - x) = ∫ y in Ioo (0 : ℝ) 1, u y := by
  have h1 : IntervalIntegrable u volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hu
  have h2 := (h1.comp_sub_left 1).symm
  rw [sub_self, sub_zero] at h2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h2, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left u 1, sub_self, sub_zero]

/-- **The integral of the spectrum** is `π² - 9`. -/
theorem integral_orePowellSpectrum :
    IntegrableOn orePowellSpectrum (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, orePowellSpectrum x = π ^ 2 - 9 := by
  set f : ℝ → ℝ := spectrumRegular with hf
  set g : ℝ → ℝ := spectrumSingular with hg
  have hf1 := integral_spectrumRegular
  have hg1 := integral_spectrumSingular
  rw [← hf] at hf1
  rw [← hg] at hg1
  have hsum : ∀ x ∈ Ioo (0 : ℝ) 1, orePowellSpectrum x = f (1 - x) + g (1 - x) := by
    intro x hx
    have e1 : 1 + (1 - x) = 2 - x := by ring
    have e2 : 1 - (1 - x) = x := by ring
    have := hx.1.ne'
    have : (2 : ℝ) - x ≠ 0 := by linarith [hx.2]
    simp only [orePowellSpectrum, hf, hg, spectrumRegular, spectrumSingular, e1, e2]
    field_simp
    ring
  obtain ⟨hfa, hfb⟩ := integral_Ioo_comp_one_sub hf1.1
  obtain ⟨hga, hgb⟩ := integral_Ioo_comp_one_sub hg1.1
  refine ⟨(hfa.add hga).congr_fun (fun x hx => (hsum x hx).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hsum, integral_add hfa hga, hfb, hgb, hf1.2, hg1.2]
  ring

end PhysicsMath.ParticlePhysics.PairProcesses
