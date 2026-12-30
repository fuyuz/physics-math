module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PhysicsMath.Optics.Interference.TwoBeams

/-!
# Partial coherence

A source whose points radiate independently has a finite measure `μ` of intensity over the angle
`θ` under which its points are seen. Behind two openings at the distance `d` the point at the angle
`θ` gives `|1 + e^{i(kdθ + δ)}|²`, where `δ` is the phase at the screen; the intensities of the
points add. The fringes have the visibility `|∫ e^{ikdθ} dμ|/μ(ℝ)`, the modulus of the
characteristic function of `μ` at `kd`. The same function of the spectrum, at the delay `τ` in
place of `kd`, gives the visibility in an interferometer with unequal arms.

## Physical assumptions
- Those of `TwoBeams.lean`; small angles, so that the path difference of a source point at the
  angle `θ` is `dθ`.
- The points of the source (or the frequencies of the spectrum) radiate independently: their
  intensities add.

## Main results
- `visibility_eq`: **the visibility is `|∫ e^{iτx} dμ|/μ(ℝ)`**, at most `1`
- `visibility_doubleStar`, `visibility_uniformSlit`: a double star and a slit of uniform
  brightness; where the fringes first disappear (Michelson's measurement of the size of a star)
- `one_sub_le_visibility`, `one_le_of_visibility_le_half`: **coherence length times width of the
  spectrum**

## References
- M. Born, E. Wolf, *Principles of Optics*
- A. A. Michelson, F. G. Pease, *Measurement of the diameter of alpha Orionis with the
  interferometer*, Astrophys. J. 53, 249 (1921)
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real ComplexConjugate

namespace PhysicsMath.Optics.Interference

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- The intensity behind the two openings at a point of the screen where the phase between them
is `δ`: the intensities of the source points add. -/
noncomputable def fringeIntensity (τ δ : ℝ) : ℝ :=
  ∫ x, normSq (1 + exp (I * (τ * x + δ : ℝ))) ∂μ

/-- The **visibility** `(I_max - I_min)/(I_max + I_min)` of the fringes. -/
noncomputable def visibility (τ : ℝ) : ℝ :=
  ((⨆ δ, fringeIntensity μ τ δ) - ⨅ δ, fringeIntensity μ τ δ) /
    ((⨆ δ, fringeIntensity μ τ δ) + ⨅ δ, fringeIntensity μ τ δ)

private theorem integrable_phase (τ : ℝ) : Integrable (fun x : ℝ => exp (τ * x * I)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [← ofReal_mul, norm_exp_ofReal_mul_I]

/-- `I(δ) = 2 μ(ℝ) + 2 Re (e^{iδ} γ)`. -/
theorem fringeIntensity_eq (τ δ : ℝ) :
    fringeIntensity μ τ δ = 2 * μ.real univ + 2 * (exp (I * δ) * charFun μ τ).re := by
  have h : ∀ x : ℝ, normSq (1 + exp (I * (τ * x + δ : ℝ)))
      = 2 + 2 * (exp (I * δ) * exp (τ * x * I)).re := by
    intro x
    have e : exp (I * (τ * x + δ : ℝ)) = exp (I * δ) * exp (τ * x * I) := by
      rw [← exp_add]
      push_cast
      ring_nf
    have h1 : normSq (exp (I * (τ * x + δ : ℝ))) = 1 := by
      rw [normSq_eq_norm_sq, norm_exp_I_mul_ofReal, one_pow]
    rw [normSq_add, normSq_one, h1, one_mul, conj_re, e]
    ring
  have hi : Integrable (fun x : ℝ => exp (I * δ) * exp (τ * x * I)) μ :=
    (integrable_phase μ τ).const_mul _
  have hre : ∫ x, (exp (I * δ) * exp (τ * x * I)).re ∂μ = (exp (I * δ) * charFun μ τ).re := by
    have := integral_re (𝕜 := ℂ) hi
    simp only [RCLike.re_to_complex] at this
    rw [this, integral_const_mul, charFun_apply_real]
  have hir : Integrable (fun x : ℝ => (exp (I * δ) * exp (τ * x * I)).re) μ := hi.re
  simp only [fringeIntensity, h]
  rw [integral_add (integrable_const _) (hir.const_mul 2), integral_const, integral_const_mul, hre,
    smul_eq_mul, mul_comm]

private theorem re_exp_mul_le (δ : ℝ) (z : ℂ) : |(exp (I * δ) * z).re| ≤ ‖z‖ := by
  refine (abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]

/-- The brightest and the darkest fringe. -/
theorem iSup_iInf_fringeIntensity (τ : ℝ) :
    (⨆ δ, fringeIntensity μ τ δ) = 2 * μ.real univ + 2 * ‖charFun μ τ‖ ∧
      (⨅ δ, fringeIntensity μ τ δ) = 2 * μ.real univ - 2 * ‖charFun μ τ‖ := by
  set z := charFun μ τ with hz
  have hpolar : (‖z‖ : ℂ) * exp (arg z * I) = z := norm_mul_exp_arg_mul_I z
  have hmax : exp (I * (-(arg z) : ℝ)) * z = ‖z‖ := by
    conv_lhs => arg 2; rw [← hpolar]
    rw [mul_left_comm, ← exp_add, ofReal_neg]
    ring_nf
    simp
  have hmin : exp (I * (π - arg z : ℝ)) * z = -‖z‖ := by
    have : exp (I * (π - arg z : ℝ)) = -exp (I * (-(arg z) : ℝ)) := by
      rw [show I * ((π - arg z : ℝ) : ℂ) = I * (-(arg z) : ℝ) + π * I by push_cast; ring,
        exp_add, exp_pi_mul_I, mul_neg_one]
    rw [this, neg_mul, hmax]
  have h := fringeIntensity_eq μ τ
  rw [← hz] at h
  have hb := fun δ => abs_le.1 (re_exp_mul_le δ z)
  constructor
  · refine IsGreatest.csSup_eq ⟨⟨-arg z, ?_⟩, ?_⟩
    · simp only [h, hmax, ofReal_re]
    · rintro _ ⟨δ, rfl⟩
      simp only [h]
      linarith [(hb δ).2]
  · refine IsLeast.csInf_eq ⟨⟨π - arg z, ?_⟩, ?_⟩
    · simp only [h, hmin, neg_re, ofReal_re]
      ring
    · rintro _ ⟨δ, rfl⟩
      simp only [h]
      linarith [(hb δ).1]

/-- **The visibility of the fringes** is the modulus of the characteristic function of the source,
divided by its total intensity. -/
theorem visibility_eq (hμ : μ ≠ 0) (τ : ℝ) :
    visibility μ τ = ‖charFun μ τ‖ / μ.real univ := by
  have hm : μ.real univ ≠ 0 := by
    rw [Ne, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero]
    exact hμ
  obtain ⟨h1, h2⟩ := iSup_iInf_fringeIntensity μ τ
  rw [visibility, h1, h2,
    show 2 * μ.real univ + 2 * ‖charFun μ τ‖ - (2 * μ.real univ - 2 * ‖charFun μ τ‖)
      = 4 * ‖charFun μ τ‖ by ring,
    show 2 * μ.real univ + 2 * ‖charFun μ τ‖ + (2 * μ.real univ - 2 * ‖charFun μ τ‖)
      = 4 * μ.real univ by ring,
    mul_div_mul_left _ _ four_ne_zero]

theorem visibility_le_one (hμ : μ ≠ 0) (τ : ℝ) : visibility μ τ ≤ 1 := by
  rw [visibility_eq μ hμ]
  exact div_le_one_of_le₀ (norm_charFun_le τ) measureReal_nonneg

/-! ### Two stars and a star with a disc -/

/-- **A double star** of equal parts at the angular distance `θ₀`: the visibility is
`|cos(kdθ₀/2)|`, with `τ = kd`. -/
theorem visibility_doubleStar (θ₀ τ : ℝ) :
    visibility (Measure.dirac (θ₀ / 2) + Measure.dirac (-(θ₀ / 2))) τ
      = |Real.cos (τ * θ₀ / 2)| := by
  have hne : Measure.dirac (θ₀ / 2) + Measure.dirac (-(θ₀ / 2)) ≠ (0 : Measure ℝ) := by
    intro h
    have := congrArg (fun ν : Measure ℝ => ν univ) h
    simp at this
  have hc : charFun (Measure.dirac (θ₀ / 2) + Measure.dirac (-(θ₀ / 2))) τ
      = ((2 * Real.cos (τ * θ₀ / 2) : ℝ) : ℂ) := by
    rw [charFun_apply_real, integral_add_measure (integrable_phase _ _) (integrable_phase _ _),
      integral_dirac, integral_dirac]
    push_cast
    rw [two_cos]
    ring_nf
  have hm : (Measure.dirac (θ₀ / 2) + Measure.dirac (-(θ₀ / 2)) : Measure ℝ).real univ = 2 := by
    rw [measureReal_def, _root_.add_apply, measure_univ, measure_univ]
    norm_num
  rw [visibility_eq _ hne, hc, hm, norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  ring

/-- The fringes of a double star first disappear at the distance `d = λ/(2θ₀)` of the openings. -/
theorem visibility_doubleStar_first_zero {θ₀ l : ℝ} (hθ : 0 < θ₀) (hl : 0 < l) :
    visibility (Measure.dirac (θ₀ / 2) + Measure.dirac (-(θ₀ / 2)))
        (2 * π / l * (l / (2 * θ₀))) = 0 ∧
      ∀ d ∈ Ico 0 (l / (2 * θ₀)), 0 < visibility
        (Measure.dirac (θ₀ / 2) + Measure.dirac (-(θ₀ / 2))) (2 * π / l * d) := by
  constructor
  · have e : 2 * π / l * (l / (2 * θ₀)) * θ₀ / 2 = π / 2 := by
      field_simp
    rw [visibility_doubleStar, e, Real.cos_pi_div_two, abs_zero]
  · intro d hd
    have e : 2 * π / l * d * θ₀ / 2 = π / 2 * (d / (l / (2 * θ₀))) := by
      field_simp
    have h1 : d / (l / (2 * θ₀)) < 1 := (div_lt_one (by positivity)).2 hd.2
    have h0 : 0 ≤ d / (l / (2 * θ₀)) := div_nonneg hd.1 (by positivity)
    rw [visibility_doubleStar, e]
    refine abs_pos.2 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · linarith [Real.pi_pos, mul_nonneg (div_nonneg Real.pi_pos.le zero_le_two) h0]
    · exact mul_lt_of_lt_one_right (by positivity) h1

/-- **A slit of uniform brightness** of the angular width `α`: the visibility is
`|sinc(kdα/2)|`, with `τ = kd`. -/
theorem visibility_uniformSlit {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    visibility (volume.restrict (Icc (-(α / 2)) (α / 2))) τ = |Real.sinc (τ * α / 2)| := by
  have hm : (volume.restrict (Icc (-(α / 2)) (α / 2)) : Measure ℝ).real univ = α := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hne : (volume.restrict (Icc (-(α / 2)) (α / 2)) : Measure ℝ) ≠ 0 := by
    intro h
    rw [h, measureReal_zero_apply] at hm
    exact hα.ne hm
  have hc : charFun (volume.restrict (Icc (-(α / 2)) (α / 2))) τ
      = ((α * Real.sinc (τ * α / 2) : ℝ) : ℂ) := by
    rw [charFun_apply_real, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    rcases eq_or_ne τ 0 with rfl | hτ
    · simp
    have hτα : τ * α / 2 ≠ 0 := div_ne_zero (mul_ne_zero hτ hα.ne') two_ne_zero
    have hI : (τ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hτ) I_ne_zero
    have e : ∀ x : ℝ, exp (τ * x * I) = exp (τ * I * x) := fun x => by ring_nf
    simp only [e]
    rw [integral_exp_mul_complex hI, Real.sinc_of_ne_zero hτα]
    have h1 : exp (τ * I * ((α / 2 : ℝ) : ℂ)) = exp (((τ * α / 2 : ℝ) : ℂ) * I) := by
      push_cast
      ring_nf
    have h2 : exp (τ * I * ((-(α / 2) : ℝ) : ℂ)) = exp (-((τ * α / 2 : ℝ) : ℂ) * I) := by
      push_cast
      ring_nf
    have hs : exp (((τ * α / 2 : ℝ) : ℂ) * I) - exp (-((τ * α / 2 : ℝ) : ℂ) * I)
        = 2 * (Real.sin (τ * α / 2) : ℂ) * I := by
      rw [ofReal_sin, two_sin]
      linear_combination (exp (((τ * α / 2 : ℝ) : ℂ) * I)
        - exp (-((τ * α / 2 : ℝ) : ℂ) * I)) * I_sq
    have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ
    have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
    rw [h1, h2, hs]
    generalize Real.sin (τ * α / 2) = y
    push_cast
    field_simp
  rw [visibility_eq _ hne, hc, hm, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hα,
    mul_div_cancel_left₀ _ hα.ne']

/-- **The size of a star** (Michelson): for a uniform slit the fringes first disappear at the
distance `d = λ/α` of the openings. -/
theorem visibility_uniformSlit_first_zero {α l : ℝ} (hα : 0 < α) (hl : 0 < l) :
    visibility (volume.restrict (Icc (-(α / 2)) (α / 2))) (2 * π / l * (l / α)) = 0 ∧
      ∀ d ∈ Ico 0 (l / α),
        0 < visibility (volume.restrict (Icc (-(α / 2)) (α / 2))) (2 * π / l * d) := by
  constructor
  · have e : 2 * π / l * (l / α) * α / 2 = π := by
      field_simp
    rw [visibility_uniformSlit hα, e, Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi, zero_div,
      abs_zero]
  · intro d hd
    have e : 2 * π / l * d * α / 2 = π * (d / (l / α)) := by
      field_simp
    have h1 : d / (l / α) < 1 := (div_lt_one (by positivity)).2 hd.2
    have h0 : 0 ≤ d / (l / α) := div_nonneg hd.1 (by positivity)
    rw [visibility_uniformSlit hα, e, abs_pos]
    rcases h0.eq_or_lt with h | h
    · rw [← h, mul_zero, Real.sinc_zero]
      exact one_ne_zero
    · have hx : 0 < π * (d / (l / α)) := mul_pos Real.pi_pos h
      rw [Real.sinc_of_ne_zero hx.ne']
      exact (div_pos (Real.sin_pos_of_pos_of_lt_pi hx (mul_lt_of_lt_one_right Real.pi_pos h1))
        hx).ne'

/-! ### The spectrum: coherence time and width -/

/-- For every frequency `x₀`: `V(τ) ≥ 1 - τ² ⟨(x - x₀)²⟩/2`. The best bound is at the mean
frequency, where `⟨(x - x₀)²⟩` is the square `Δω²` of the width of the spectrum. -/
theorem one_sub_le_visibility (hμ : μ ≠ 0) (x₀ τ : ℝ)
    (h2 : Integrable (fun x => (x - x₀) ^ 2) μ) :
    1 - τ ^ 2 * ((∫ x, (x - x₀) ^ 2 ∂μ) / μ.real univ) / 2 ≤ visibility μ τ := by
  have hm : 0 < μ.real univ := by
    refine lt_of_le_of_ne measureReal_nonneg fun h => hμ ?_
    rwa [eq_comm, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h
  have hcos : Integrable (fun x : ℝ => Real.cos (τ * (x - x₀))) μ :=
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have h : ∫ x, Real.cos (τ * (x - x₀)) ∂μ ≤ ‖charFun μ τ‖ := by
    have hi : Integrable (fun x : ℝ => exp (I * (-(τ * x₀) : ℝ)) * exp (τ * x * I)) μ :=
      (integrable_phase μ τ).const_mul _
    have e : ∫ x, Real.cos (τ * (x - x₀)) ∂μ
        = (exp (I * (-(τ * x₀) : ℝ)) * charFun μ τ).re := by
      have hre := integral_re (𝕜 := ℂ) hi
      simp only [RCLike.re_to_complex] at hre
      rw [charFun_apply_real, ← integral_const_mul, ← hre]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [← exp_add, show I * ((-(τ * x₀) : ℝ) : ℂ) + τ * x * I
        = ((τ * (x - x₀) : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
    rw [e]
    exact (le_abs_self _).trans (re_exp_mul_le _ _)
  rw [visibility_eq μ hμ, le_div_iff₀ hm]
  refine le_trans ?_ h
  have hint : Integrable (fun x : ℝ => 1 - τ ^ 2 / 2 * (x - x₀) ^ 2) μ :=
    (integrable_const _).sub (h2.const_mul _)
  refine le_of_eq_of_le ?_ (integral_mono hint hcos fun x => ?_)
  · rw [integral_sub (integrable_const _) (h2.const_mul _), integral_const, integral_const_mul,
      smul_eq_mul]
    field_simp
  · have := Real.one_sub_sq_div_two_le_cos (x := τ * (x - x₀))
    linear_combination this

/-- **Coherence time times width of the spectrum**: where the visibility has dropped to one half,
`|τ| Δω ≥ 1`. -/
theorem one_le_of_visibility_le_half (hμ : μ ≠ 0) (x₀ τ : ℝ)
    (h2 : Integrable (fun x => (x - x₀) ^ 2) μ) (hV : visibility μ τ ≤ 1 / 2) :
    1 ≤ τ ^ 2 * ((∫ x, (x - x₀) ^ 2 ∂μ) / μ.real univ) := by
  linarith [one_sub_le_visibility μ hμ x₀ τ h2]

end PhysicsMath.Optics.Interference
