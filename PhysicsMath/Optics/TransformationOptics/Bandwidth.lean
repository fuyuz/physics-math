module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PhysicsMath.Optics.TransformationOptics.Cloak

/-!
# A perfect cloak works at one frequency only

The cloak needs a permittivity `ε < 1` along the radius near its inner surface. A passive causal
material without losses cannot keep a value `ε < 1` between two frequencies: in a transparent
band `ω²(1 - ε(ω))` does not increase, so `ε(ω₂) - ε(ω₁) ≥ (1 - ε(ω₁))(1 - ω₁²/ω₂²)`.

## Physical assumptions
- **The dispersion of the material** is an input that describes it: in the band `[ω₁, ω₂]`,
  `0 ≤ ω₁ < ω₂`, it is without losses and `ε(ω) = 1 + ∫ dν(Ω)/(Ω² - ω²)` with a finite positive
  measure `ν` on `[0, ∞)` that does not charge the band (`TransparentBand`). This is the form of
  the relation of Kramers and Kronig for a passive causal material, a sum of oscillators; it is
  **not derived** here (compare `StatisticalMechanics/LinearResponse/KramersKronig.lean`).

Not covered: losses, materials with gain, and how large the bandwidth of an approximate cloak of a
given size can be (Hashemi and others; Strekha and others).

## Main definitions
- `TransparentBand`, `permittivity`
- `transparentBand_dirac`: one oscillator outside the band is an example

## Main results
- `TransparentBand.antitoneOn_sq_mul`: `ω²(1 - ε(ω))` does not increase in the band
- `TransparentBand.monotoneOn_permittivity`: `ε` does not decrease
- `TransparentBand.le_permittivity_sub`, `TransparentBand.permittivity_ne`
- `TransparentBand.sub_le_wavenumber_sub`: with `μ = 1` the group velocity is at most that of
  light
- `cloak_one_frequency`: no such material has the value of the cloak at two frequencies

## References
- J. B. Pendry, D. Schurig, D. R. Smith, *Controlling electromagnetic fields*, Science **312**,
  1780 (2006)
- D. A. B. Miller, *On perfect cloaking*, Opt. Express **14**, 12457 (2006)
- H. Hashemi, C.-W. Qiu, A. P. McCauley, J. D. Joannopoulos, S. G. Johnson, *Diameter-bandwidth
  product limitation of isolated-object cloaking*, Phys. Rev. A **86**, 013804 (2012)
- B. Strekha et al., *Limitations on bandwidth-integrated passive cloaking*, arXiv:2408.00710
  (2024)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Optics.TransformationOptics

/-- The oscillators `ν` of a material that is transparent between `ω₁` and `ω₂`: a finite measure
on the frequencies `Ω ≥ 0` without weight in `[ω₁, ω₂]`, for which the integral for `ε` converges
up to the ends of the band. -/
structure TransparentBand (ν : Measure ℝ) (ω₁ ω₂ : ℝ) : Prop where
  finite : IsFiniteMeasure ν
  nonneg_support : ν (Iio 0) = 0
  gap : ν (Icc ω₁ ω₂) = 0
  left_nonneg : 0 ≤ ω₁
  left_le_right : ω₁ ≤ ω₂
  integrable_left : Integrable (fun Ω => (Ω ^ 2 - ω₁ ^ 2)⁻¹) ν
  integrable_right : Integrable (fun Ω => (Ω ^ 2 - ω₂ ^ 2)⁻¹) ν

/-- The permittivity `ε(ω) = 1 + ∫ dν(Ω)/(Ω² - ω²)`. -/
noncomputable def permittivity (ν : Measure ℝ) (ω : ℝ) : ℝ :=
  1 + ∫ Ω, (Ω ^ 2 - ω ^ 2)⁻¹ ∂ν

/-- One oscillator of the frequency `Ω ≥ 0` outside the band is such a material. -/
theorem transparentBand_dirac {Ω ω₁ ω₂ : ℝ} (hΩ : 0 ≤ Ω) (h1 : 0 ≤ ω₁) (h12 : ω₁ ≤ ω₂)
    (h : Ω ∉ Icc ω₁ ω₂) : TransparentBand (Measure.dirac Ω) ω₁ ω₂ where
  finite := inferInstance
  nonneg_support := by simp [hΩ.not_gt]
  gap := by simp [h]
  left_nonneg := h1
  left_le_right := h12
  integrable_left := integrable_dirac eNorm_lt_top
  integrable_right := integrable_dirac eNorm_lt_top

namespace TransparentBand

variable {ν : Measure ℝ} {ω₁ ω₂ w v : ℝ}

private theorem ae_outside (h : TransparentBand ν ω₁ ω₂) :
    ∀ᵐ Ω ∂ν, 0 ≤ Ω ∧ (Ω < ω₁ ∨ ω₂ < Ω) := by
  have h1 : ∀ᵐ Ω ∂ν, Ω ∉ Iio (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 h.nonneg_support
  have h2 : ∀ᵐ Ω ∂ν, Ω ∉ Icc ω₁ ω₂ := measure_eq_zero_iff_ae_notMem.1 h.gap
  filter_upwards [h1, h2] with Ω hΩ1 hΩ2
  refine ⟨not_lt.1 hΩ1, ?_⟩
  rcases lt_or_ge Ω ω₁ with h | h
  · exact Or.inl h
  · exact Or.inr (not_le.1 fun h' => hΩ2 ⟨h, h'⟩)

/-- For an oscillator outside the band, `1/(Ω² - ω²)` increases with `ω` in the band. -/
private theorem inv_le_inv_of_outside {Ω : ℝ} (h0 : 0 ≤ ω₁) (hΩ : 0 ≤ Ω ∧ (Ω < ω₁ ∨ ω₂ < Ω))
    (hw : w ∈ Icc ω₁ ω₂) (hv : v ∈ Icc ω₁ ω₂) (hwv : w ≤ v) :
    (Ω ^ 2 - w ^ 2)⁻¹ ≤ (Ω ^ 2 - v ^ 2)⁻¹ := by
  have hw0 : 0 ≤ w := h0.trans hw.1
  have hsq : w ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hw0 hwv 2
  rcases hΩ.2 with h | h
  · have hΩw : Ω ^ 2 < w ^ 2 := pow_lt_pow_left₀ (h.trans_le hw.1) hΩ.1 two_ne_zero
    exact (inv_le_inv_of_neg (by linarith) (by linarith)).2 (by linarith)
  · have hΩv : v ^ 2 < Ω ^ 2 :=
      pow_lt_pow_left₀ (hv.2.trans_lt h) (hw0.trans hwv) two_ne_zero
    exact inv_anti₀ (by linarith) (by linarith)

/-- The integral for `ε` converges at every frequency of the band. -/
theorem integrable (h : TransparentBand ν ω₁ ω₂) (hw : w ∈ Icc ω₁ ω₂) :
    Integrable (fun Ω => (Ω ^ 2 - w ^ 2)⁻¹) ν := by
  have h1 : ω₁ ∈ Icc ω₁ ω₂ := left_mem_Icc.2 h.left_le_right
  have h2 : ω₂ ∈ Icc ω₁ ω₂ := right_mem_Icc.2 h.left_le_right
  refine (h.integrable_left.norm.add h.integrable_right.norm).mono'
    ((measurable_id.pow_const 2).sub_const _).inv.aestronglyMeasurable ?_
  filter_upwards [h.ae_outside] with Ω hΩ
  have l := inv_le_inv_of_outside h.left_nonneg hΩ h1 hw hw.1
  have r := inv_le_inv_of_outside h.left_nonneg hΩ hw h2 hw.2
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.2 ⟨by
    linarith [neg_abs_le (Ω ^ 2 - ω₁ ^ 2)⁻¹, abs_nonneg (Ω ^ 2 - ω₂ ^ 2)⁻¹], by
    linarith [le_abs_self (Ω ^ 2 - ω₂ ^ 2)⁻¹, abs_nonneg (Ω ^ 2 - ω₁ ^ 2)⁻¹]⟩

/-- **The permittivity does not decrease** in a transparent band. -/
theorem monotoneOn_permittivity (h : TransparentBand ν ω₁ ω₂) :
    MonotoneOn (permittivity ν) (Icc ω₁ ω₂) := by
  intro w hw v hv hwv
  refine add_le_add_right (integral_mono_ae (h.integrable hw) (h.integrable hv) ?_) 1
  filter_upwards [h.ae_outside] with Ω hΩ
  exact inv_le_inv_of_outside h.left_nonneg hΩ hw hv hwv

/-- **`ω²(1 - ε(ω))` does not increase** in a transparent band. -/
theorem antitoneOn_sq_mul (h : TransparentBand ν ω₁ ω₂) :
    AntitoneOn (fun w => w ^ 2 * (1 - permittivity ν w)) (Icc ω₁ ω₂) := by
  intro w hw v hv hwv
  have key : ∀ u : ℝ, u ^ 2 * (1 - permittivity ν u)
      = -∫ Ω, u ^ 2 * (Ω ^ 2 - u ^ 2)⁻¹ ∂ν := fun u => by
    rw [integral_const_mul, permittivity]
    ring
  simp only [key, neg_le_neg_iff]
  refine integral_mono_ae ((h.integrable hw).const_mul _) ((h.integrable hv).const_mul _) ?_
  filter_upwards [h.ae_outside] with Ω hΩ
  -- `u²/(Ω² - u²) = Ω²/(Ω² - u²) - 1` away from `u² = Ω²`
  have e : ∀ u ∈ Icc ω₁ ω₂, Ω ^ 2 - u ^ 2 ≠ 0 →
      u ^ 2 * (Ω ^ 2 - u ^ 2)⁻¹ = Ω ^ 2 * (Ω ^ 2 - u ^ 2)⁻¹ - 1 := fun u _ hne => by
    field_simp
    ring
  have ne : ∀ u ∈ Icc ω₁ ω₂, Ω ^ 2 - u ^ 2 ≠ 0 := by
    intro u hu
    have hu0 : 0 ≤ u := h.left_nonneg.trans hu.1
    rw [sub_ne_zero, Ne, pow_left_inj₀ hΩ.1 hu0 two_ne_zero]
    rcases hΩ.2 with h' | h'
    · exact (h'.trans_le hu.1).ne
    · exact (hu.2.trans_lt h').ne'
  rw [e w hw (ne w hw), e v hv (ne v hv)]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (inv_le_inv_of_outside h.left_nonneg hΩ hw hv hwv) (sq_nonneg Ω)) 1

/-- `ε(ω₂) - ε(ω₁) ≥ (1 - ε(ω₁))(1 - ω₁²/ω₂²)`. -/
theorem le_permittivity_sub (h : TransparentBand ν ω₁ ω₂) (h2 : 0 < ω₂) :
    (1 - permittivity ν ω₁) * (1 - ω₁ ^ 2 / ω₂ ^ 2)
      ≤ permittivity ν ω₂ - permittivity ν ω₁ := by
  have ha := h.antitoneOn_sq_mul (left_mem_Icc.2 h.left_le_right)
    (right_mem_Icc.2 h.left_le_right) h.left_le_right
  have hq : 0 < ω₂ ^ 2 := pow_pos h2 2
  have hb : 1 - permittivity ν ω₂ ≤ ω₁ ^ 2 / ω₂ ^ 2 * (1 - permittivity ν ω₁) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hq]
    exact ha
  linarith

/-- **A value below one is not kept**: if `ε(ω₁) < 1`, then `ε(ω₂) ≠ ε(ω₁)`. -/
theorem permittivity_ne (h : TransparentBand ν ω₁ ω₂) (hlt : ω₁ < ω₂)
    (h1 : permittivity ν ω₁ < 1) : permittivity ν ω₂ ≠ permittivity ν ω₁ := by
  intro he
  have h2 : 0 < ω₂ := h.left_nonneg.trans_lt hlt
  have hq : ω₁ ^ 2 / ω₂ ^ 2 < 1 := by
    rw [div_lt_one (pow_pos h2 2)]
    exact pow_lt_pow_left₀ hlt h.left_nonneg two_ne_zero
  have h3 := h.le_permittivity_sub h2
  rw [he, sub_self] at h3
  exact absurd h3 (not_le.2 (mul_pos (sub_pos.2 h1) (sub_pos.2 hq)))

/-- **Signals are not faster than light**: with `μ = 1` the wave number `k = ω√ε` grows at least
as fast as `ω` in a transparent band with `ε ≥ 0`, so the group velocity is at most `1`. -/
theorem sub_le_wavenumber_sub (h : TransparentBand ν ω₁ ω₂) (h0 : 0 ≤ permittivity ν ω₁) :
    ω₂ - ω₁ ≤ ω₂ * √(permittivity ν ω₂) - ω₁ * √(permittivity ν ω₁) := by
  have hm := left_mem_Icc.2 h.left_le_right
  have hn := right_mem_Icc.2 h.left_le_right
  have hmono := h.monotoneOn_permittivity hm hn h.left_le_right
  have hanti := h.antitoneOn_sq_mul hm hn h.left_le_right
  have hw1 := h.left_nonneg
  have hw12 := h.left_le_right
  have hw2 : 0 ≤ ω₂ := hw1.trans hw12
  set e₁ := permittivity ν ω₁
  set e₂ := permittivity ν ω₂
  simp only at hanti
  have s1 : √e₁ ^ 2 = e₁ := Real.sq_sqrt h0
  have s2 : √e₂ ^ 2 = e₂ := Real.sq_sqrt (h0.trans hmono)
  have hs : √e₁ ≤ √e₂ := Real.sqrt_le_sqrt hmono
  rcases le_or_gt 1 e₁ with h1 | h1
  · have h3 : 1 ≤ √e₁ := Real.one_le_sqrt.2 h1
    have h4 := mul_le_mul_of_nonneg_left hs hw2
    have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hw12)
    linarith
  · have h3 : √e₁ ≤ 1 := Real.sqrt_le_one.2 h1.le
    have h4 : ω₁ * √e₁ ≤ ω₁ := mul_le_of_le_one_right hw1 h3
    have h5 : (ω₂ - ω₁ + ω₁ * √e₁) ^ 2 ≤ (ω₂ * √e₂) ^ 2 := by
      have h6 : 0 ≤ (ω₂ - ω₁) * (ω₁ - ω₁ * √e₁) :=
        mul_nonneg (sub_nonneg.2 hw12) (sub_nonneg.2 h4)
      linear_combination 2 * h6 + hanti + ω₁ ^ 2 * s1 - ω₂ ^ 2 * s2
    have h7 := (pow_le_pow_iff_left₀ (add_nonneg (sub_nonneg.2 hw12)
      (mul_nonneg hw1 (Real.sqrt_nonneg _))) (mul_nonneg hw2 (Real.sqrt_nonneg _))
      two_ne_zero).1 h5
    linarith

end TransparentBand

/-- **A perfect cloak works at one frequency only**: near the inner surface no material that is
transparent between `ω₁ < ω₂` has the permittivity `cloakRadial` along the radius at both
frequencies. -/
theorem cloak_one_frequency {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ r in 𝓝[>] a, ∀ (ν : Measure ℝ) (ω₁ ω₂ : ℝ), TransparentBand ν ω₁ ω₂ → ω₁ < ω₂ →
      ¬(permittivity ν ω₁ = cloakRadial a b r ∧ permittivity ν ω₂ = cloakRadial a b r) := by
  have h : ContinuousAt (cloakRadial a b) a :=
    continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).div continuousAt_id
      ha.ne').pow 2)
  have h0 : cloakRadial a b a < 1 := by simp [cloakRadial]
  filter_upwards [nhdsWithin_le_nhds (h.eventually_lt_const h0)] with r hr ν ω₁ ω₂ hν hlt
  rintro ⟨h1, h2⟩
  exact hν.permittivity_ne hlt (h1 ▸ hr) (h2.trans h1.symm)

end PhysicsMath.Optics.TransformationOptics
