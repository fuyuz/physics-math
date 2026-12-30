module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The width of the line of a laser (Schawlow and Townes)

Far above threshold the intensity `I₀` of the field is fixed and only its phase `φ` moves: the
noise makes it diffuse, `∂ₜp = D ∂_φ² p` with `D = q/(2 I₀)`. Then `⟨e^{iφ}⟩` decays exactly like
`e^{-Dt}`, and the spectrum `Re ∫₀^∞ e^{iνt} e^{-Dt} dt = D/(D² + ν²)` is a Lorentzian of half width
`D`: the line becomes narrower in proportion to the inverse of the intensity.

## Physical assumptions
The diffusion of the phase on the circle (`IsPhaseDiffusion`) is an input, and so is the value
`D = q/(2 I₀)` of its constant, where `q` measures the noise of spontaneous emission.
The spectrum of the field is taken to be that of its phase at constant amplitude, with the correlation
`⟨e^{iφ(t)}⟩/⟨e^{iφ(0)}⟩` of a phase that is known at the start.

## Main definitions
- `IsPhaseDiffusion D p`, `phaseMoment p t`, `lineSpectrum D ν`

## Main results
- `IsPhaseDiffusion.phaseMoment_eq`: `⟨e^{iφ}⟩(t) = e^{-Dt} ⟨e^{iφ}⟩(0)`
- `IsPhaseDiffusion.spectrum_eq`: **the Lorentzian line**
- `lineSpectrum_halfWidth`: the half width of the line is `D`
- `lineWidth_strictAntiOn`: the value `q/(2 I₀)` assumed for `D` falls with the intensity
- `isPhaseDiffusion_example`: a solution

## Not covered
The derivation of the diffusion of the phase and of its constant `q/(2 I₀)` from the equation of
the field with noise, the fluctuations of the amplitude, and the enhancement of the width in
semiconductor lasers.

## References
- A. L. Schawlow, C. H. Townes, *Infrared and Optical Masers*, Phys. Rev. 112, 1940 (1958)
- M. O. Scully, W. E. Lamb, *Quantum Theory of an Optical Maser. I. General Theory*, Phys. Rev.
  159, 208 (1967)
-/

@[expose] public section

open Real Set Filter MeasureTheory Function Complex
open scoped Topology Interval

namespace PhysicsMath.Optics.Lasers

/-- **Diffusion of the phase**: `p(t, φ)` is twice continuously differentiable, has the period
`2π` in `φ`, and `∂ₜp = D ∂_φ² p` for `t ≥ 0`. -/
structure IsPhaseDiffusion (D : ℝ) (p : ℝ → ℝ → ℝ) : Prop where
  /-- The density is `C²` in time and phase. -/
  smooth : ContDiff ℝ 2 (uncurry p)
  /-- The phase is an angle. -/
  periodic : ∀ t, Periodic (p t) (2 * π)
  /-- The equation of diffusion. -/
  diffusion : ∀ t, 0 ≤ t → ∀ φ, deriv (fun s => p s φ) t = D * deriv (deriv (p t)) φ

/-- The mean `⟨e^{iφ}⟩` at the time `t`. -/
noncomputable def phaseMoment (p : ℝ → ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ φ in (0 : ℝ)..2 * π, (p t φ : ℂ) * Complex.exp (φ * I)

variable {D : ℝ} {p : ℝ → ℝ → ℝ} {t : ℝ}

private theorem contDiff_slice (h : IsPhaseDiffusion D p) (t : ℝ) : ContDiff ℝ 2 (p t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

/-- The derivative in time is continuous in time and phase. -/
private theorem exists_time_derivative (h : IsPhaseDiffusion D p) :
    ∃ p' : ℝ → ℝ → ℝ, Continuous (uncurry p') ∧ ∀ t φ, HasDerivAt (fun s => p s φ) (p' t φ) t := by
  refine ⟨fun t φ => fderiv ℝ (uncurry p) (t, φ) (1, 0), ?_, fun t φ => ?_⟩
  · exact (h.smooth.continuous_fderiv two_ne_zero).clm_apply continuous_const
  · exact ((h.smooth.differentiable two_ne_zero (t, φ)).hasFDerivAt).comp_hasDerivAt
      (f := fun s => (s, φ)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t φ))

private theorem hasDerivAt_cexp_phase (φ : ℝ) :
    HasDerivAt (fun φ : ℝ => Complex.exp (φ * I)) (Complex.exp (φ * I) * I) φ := by
  have h := ((hasDerivAt_id (φ : ℂ)).mul_const I).cexp.comp_ofReal
  simpa using h

/-- **Two integrations by parts on the circle**: `∫ f'' e^{iφ} = -∫ f e^{iφ}`. -/
private theorem integral_deriv_deriv_mul_cexp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hp : Periodic f (2 * π)) :
    ∫ φ in (0 : ℝ)..2 * π, ((deriv (deriv f) φ : ℝ) : ℂ) * Complex.exp (φ * I)
      = -∫ φ in (0 : ℝ)..2 * π, (f φ : ℂ) * Complex.exp (φ * I) := by
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 (hf.of_le
    (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ 2))).2.2
  have hd1 : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable two_ne_zero x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x =>
    (hf'.differentiable one_ne_zero x).hasDerivAt
  have he : Complex.exp ((2 * π : ℝ) * I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hf0 : f (2 * π) = f 0 := by simpa using hp 0
  have hf'0 : deriv f (2 * π) = deriv f 0 := by
    have e : (fun x : ℝ => f (x + 2 * π)) = f := funext hp
    have : deriv (fun x : ℝ => f (x + 2 * π)) = deriv f := by rw [e]
    have h0 := congrFun this 0
    rwa [deriv_comp_add_const, zero_add] at h0
  have hec : Continuous fun φ : ℝ => Complex.exp (φ * I) * I := by fun_prop
  -- one integration by parts, for any `u` with equal values at the ends
  have key : ∀ (u u' : ℝ → ℝ), (∀ x, HasDerivAt u (u' x) x) → Continuous u' →
      u (2 * π) = u 0 → ∫ φ in (0 : ℝ)..2 * π, (u' φ : ℂ) * Complex.exp (φ * I)
        = -(I * ∫ φ in (0 : ℝ)..2 * π, (u φ : ℂ) * Complex.exp (φ * I)) := by
    intro u u' hu hc h0
    have := intervalIntegral.integral_deriv_mul_eq_sub
      (a := 0) (b := 2 * π) (u := fun x => (u x : ℂ)) (u' := fun x => (u' x : ℂ))
      (v := fun x : ℝ => Complex.exp (x * I)) (v' := fun x : ℝ => Complex.exp (x * I) * I)
      (fun x _ => (hu x).ofReal_comp) (fun x _ => hasDerivAt_cexp_phase x)
      ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _)
      (hec.intervalIntegrable _ _)
    rw [h0, he, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self] at this
    have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)] at this
    have e : ∫ φ in (0 : ℝ)..2 * π, (u φ : ℂ) * (Complex.exp (φ * I) * I)
        = I * ∫ φ in (0 : ℝ)..2 * π, (u φ : ℂ) * Complex.exp (φ * I) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [e] at this
    exact eq_neg_of_add_eq_zero_left this
  rw [key _ _ hd2 (hf'.continuous_deriv le_rfl) hf'0, key _ _ hd1 hf'.continuous hf0,
    mul_neg, neg_neg, ← mul_assoc, I_mul_I, neg_one_mul]

/-- **The mean `⟨e^{iφ}⟩` obeys `m' = -D m`.** -/
theorem IsPhaseDiffusion.hasDerivAt_phaseMoment (h : IsPhaseDiffusion D p) (ht : 0 ≤ t) :
    HasDerivAt (phaseMoment p) (-D * phaseMoment p t) t := by
  obtain ⟨p', hp'c, hp'⟩ := exists_time_derivative h
  have hc : ∀ s, Continuous fun φ : ℝ => (p s φ : ℂ) * Complex.exp (φ * I) := fun s => by
    have := (contDiff_slice h s).continuous
    fun_prop
  have hc' : ∀ s, Continuous fun φ : ℝ => (p' s φ : ℂ) * Complex.exp (φ * I) := fun s => by
    have : Continuous (p' s) := hp'c.comp (continuous_const.prodMk continuous_id)
    fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn hp'c.continuousOn
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (x₀ := t)
    (F := fun s φ => (p s φ : ℂ) * Complex.exp (φ * I))
    (F' := fun s φ => (p' s φ : ℂ) * Complex.exp (φ * I)) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc t).intervalIntegrable _ _) (hc' t).aestronglyMeasurable
    (Eventually.of_forall fun φ hφ s hs => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      exact hM (s, φ) ⟨hs, uIoc_subset_uIcc hφ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun φ _ s _ => (hp' s φ).ofReal_comp.mul_const _)).2
  refine hd.congr_deriv ?_
  have e : ∀ φ, p' t φ = D * deriv (deriv (p t)) φ := fun φ =>
    (hp' t φ).deriv.symm.trans (h.diffusion t ht φ)
  simp only [e, Complex.ofReal_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul,
    integral_deriv_deriv_mul_cexp (contDiff_slice h t) (h.periodic t), phaseMoment,
    mul_neg, neg_mul]

/-- **`⟨e^{iφ}⟩` decays exactly like `e^{-Dt}`.** -/
theorem IsPhaseDiffusion.phaseMoment_eq (h : IsPhaseDiffusion D p) (ht : 0 ≤ t) :
    phaseMoment p t = Complex.exp (-(D * t)) * phaseMoment p 0 := by
  set g : ℝ → ℂ := fun s => Complex.exp (D * s) * phaseMoment p s with hg
  have hd : ∀ s, 0 ≤ s → HasDerivAt g 0 s := fun s hs => by
    have he : HasDerivAt (fun s : ℝ => Complex.exp (D * s)) (Complex.exp (D * s) * D) s := by
      have := ((hasDerivAt_id (s : ℂ)).const_mul (D : ℂ)).cexp.comp_ofReal
      simpa using this
    refine (he.mul (h.hasDerivAt_phaseMoment hs)).congr_deriv ?_
    ring
  have h0 := constant_of_has_deriv_right_zero (a := 0) (b := t) (f := g)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [hg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
  rw [← h0, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The Lorentzian line `D/(D² + ν²)`. -/
noncomputable def lineSpectrum (D ν : ℝ) : ℝ := D / (D ^ 2 + ν ^ 2)

/-- `Re ∫₀^∞ e^{iνt - Dt} dt = D/(D² + ν²)` for `D > 0`. -/
theorem re_integral_cexp_eq_lineSpectrum (hD : 0 < D) (ν : ℝ) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (((ν : ℂ) * I - D) * t)).re = lineSpectrum D ν := by
  have hre : ((ν : ℂ) * I - D).re < 0 := by simpa using hD
  rw [integral_exp_mul_complex_Ioi hre, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    lineSpectrum, neg_div, Complex.neg_re, one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_sub, Complex.sub_im, Complex.mul_im,
    add_zero, sub_zero]
  ring

/-- **The spectrum of the laser is a Lorentzian** of half width `D`: the transform of the
correlation `⟨e^{iφ}⟩(t)/⟨e^{iφ}⟩(0)`. -/
theorem IsPhaseDiffusion.spectrum_eq (h : IsPhaseDiffusion D p) (hD : 0 < D)
    (h0 : phaseMoment p 0 ≠ 0) (ν : ℝ) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (ν * t * I) * (phaseMoment p t / phaseMoment p 0)).re
      = lineSpectrum D ν := by
  rw [← re_integral_cexp_eq_lineSpectrum hD ν]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h.phaseMoment_eq (le_of_lt ht), mul_div_cancel_right₀ _ h0, ← Complex.exp_add]
  ring_nf

/-- **The half width of the line is `D`**: at the distance `D` from the centre the spectrum is half
of its maximum, inside it is more. -/
theorem lineSpectrum_halfWidth (hD : 0 < D) (ν : ℝ) :
    (lineSpectrum D ν = lineSpectrum D 0 / 2 ↔ |ν| = D)
      ∧ (lineSpectrum D 0 / 2 < lineSpectrum D ν ↔ |ν| < D) := by
  have h1 : 0 < D ^ 2 + ν ^ 2 := by positivity
  have e : lineSpectrum D 0 / 2 = D / (2 * D ^ 2) := by
    rw [lineSpectrum, zero_pow two_ne_zero, add_zero, div_div, mul_comm]
  have h2 : 0 < 2 * D ^ 2 := by positivity
  rw [e, lineSpectrum]
  constructor
  · rw [div_eq_div_iff h1.ne' h2.ne', mul_right_inj' hD.ne', two_mul, add_right_inj, eq_comm,
      sq_eq_sq_iff_abs_eq_abs, abs_of_pos hD]
  · rw [div_lt_div_iff_of_pos_left hD h2 h1, two_mul, add_lt_add_iff_left, sq_lt_sq,
      abs_of_pos hD]

/-- **The width of Schawlow and Townes falls with the intensity** `I₀`: the value `q/(2 I₀)` of the
constant `D`, which is an input here, is strictly decreasing. -/
theorem lineWidth_strictAntiOn {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (fun I₀ : ℝ => q / (2 * I₀)) (Ioi 0) := fun x hx y _ hxy =>
  div_lt_div_of_pos_left hq (mul_pos two_pos hx) (by linarith)

/-- A solution: a phase that is concentrated near `0` at the start and spreads over the circle,
`p = (1 + e^{-Dt} cos φ)/2π`. -/
theorem isPhaseDiffusion_example (D : ℝ) :
    IsPhaseDiffusion D fun t φ => (1 + Real.exp (-(D * t)) * Real.cos φ) / (2 * π) where
  smooth := by
    unfold uncurry
    fun_prop
  periodic t φ := by simp only [Real.cos_add_two_pi]
  diffusion t _ φ := by
    have ht : HasDerivAt (fun s => (1 + Real.exp (-(D * s)) * Real.cos φ) / (2 * π))
        (Real.exp (-(D * t)) * -(D * 1) * Real.cos φ / (2 * π)) t :=
      ((((hasDerivAt_id t).const_mul D).neg.exp.mul_const _).const_add 1).div_const _
    have h1 : deriv (fun φ => (1 + Real.exp (-(D * t)) * Real.cos φ) / (2 * π))
        = fun φ => Real.exp (-(D * t)) * -Real.sin φ / (2 * π) :=
      funext fun x => ((((Real.hasDerivAt_cos x).const_mul _).const_add 1).div_const _).deriv
    have h2 : HasDerivAt (fun φ => Real.exp (-(D * t)) * -Real.sin φ / (2 * π))
        (Real.exp (-(D * t)) * -Real.cos φ / (2 * π)) φ :=
      (((Real.hasDerivAt_sin φ).neg).const_mul _).div_const _
    rw [ht.deriv, h1, h2.deriv]
    ring

end PhysicsMath.Optics.Lasers
