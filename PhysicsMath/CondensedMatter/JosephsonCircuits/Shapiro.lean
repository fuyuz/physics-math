module

public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.BesselFourier
public import PhysicsMath.Mathematics.PeriodicModulatedMean

/-!
# Shapiro's steps

A junction with the voltage `V + V₁ cos ωt` across it. The phase obeys `ħ φ'/2e = V + V₁ cos ωt`
and the current is `I_c sin φ`. A current with a mean value different from zero flows only for
`2eV = n ħω`, `n ∈ ℤ`; then the largest mean current over the initial phase is
`I_c |J_n(2eV₁/ħω)|`.

## Physical assumptions
- The junction carries the current `I_c sin φ`, and the voltage is `ħ φ'/2e` (see
  `Superconductivity/Josephson.lean`).
- The voltage across the junction is given: the circuit is stiff, and the current of the junction
  does not change the voltage. This is an idealization of the irradiated junction.

## Main results
- `tendsto_meanSupercurrent_of_ne`: for `2eV ≠ n ħω` the mean current tends to zero
- `tendsto_meanSupercurrent_step`: for `2eV = n ħω` it tends to
  `I_c sin φ₀ · J_n(-2eV₁/ħω)`
- `isGreatest_shapiroStep`: the largest mean current is `I_c |J_n(2eV₁/ħω)|`

Here `J_n` is Bessel's integral `besselFourier n`.

## References
- S. Shapiro, *Josephson Currents in Superconducting Tunneling: The Effect of Microwaves and Other
  Observations*, Phys. Rev. Lett. **11**, 80 (1963), doi 10.1103/PhysRevLett.11.80
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.JosephsonCircuits

variable {ħ e V V₁ ω Ic φ₀ : ℝ} {φ : ℝ → ℝ}

/-- `ħ φ'/2e = V + V₁ cos ωt` at all times. -/
def IsVoltageBiased (ħ e V V₁ ω : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt φ (2 * e / ħ * (V + V₁ * cos (ω * t))) t

/-- The phase `φ₀ + (2e/ħ)(V t + V₁ sin ωt/ω)`. -/
noncomputable def biasedPhase (ħ e V V₁ ω φ₀ t : ℝ) : ℝ :=
  φ₀ + 2 * e / ħ * V * t + 2 * e * V₁ / (ħ * ω) * sin (ω * t)

theorem isVoltageBiased_biasedPhase (hω : ω ≠ 0) (ħ e V V₁ φ₀ : ℝ) :
    IsVoltageBiased ħ e V V₁ ω (biasedPhase ħ e V V₁ ω φ₀) := fun t => by
  have h1 := ((hasDerivAt_id t).const_mul (2 * e / ħ * V)).const_add φ₀
  have h2 := (((hasDerivAt_id t).const_mul ω).sin).const_mul (2 * e * V₁ / (ħ * ω))
  refine (h1.add h2).congr_deriv ?_
  simp only [id, mul_one]
  field_simp

/-- Every solution is of this form. -/
theorem IsVoltageBiased.eq_biasedPhase (hω : ω ≠ 0) (h : IsVoltageBiased ħ e V V₁ ω φ) :
    φ = biasedPhase ħ e V V₁ ω (φ 0) := by
  have hd : ∀ t, HasDerivAt (fun t => φ t - biasedPhase ħ e V V₁ ω (φ 0) t) 0 t := fun t =>
    ((h t).sub (isVoltageBiased_biasedPhase hω ħ e V V₁ (φ 0) t)).congr_deriv (sub_self _)
  funext t
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h0 : biasedPhase ħ e V V₁ ω (φ 0) 0 = φ 0 := by
    simp [biasedPhase]
  rwa [h0, sub_self, sub_eq_zero] at this

/-- The mean of the current `I_c sin φ` over the time from `0` to `T`. -/
noncomputable def meanSupercurrent (Ic : ℝ) (φ : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, Ic * sin (φ t)) / T

/-- The oscillating factor `e^{i(at + b sin ωt)}`. -/
private noncomputable def phaseFactor (a b ω t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a * t + b * sin (ω * t) : ℝ))

private theorem continuous_phaseFactor (a b ω : ℝ) : Continuous (phaseFactor a b ω) := by
  unfold phaseFactor
  fun_prop

private theorem phaseFactor_add_period (a b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    phaseFactor a b ω (t + 2 * π / ω)
      = Complex.exp (Complex.I * (a * (2 * π / ω) : ℝ)) * phaseFactor a b ω t := by
  have h : ω * (t + 2 * π / ω) = ω * t + 2 * π := by
    rw [mul_add, mul_div_cancel₀ _ hω]
  rw [phaseFactor, phaseFactor, ← Complex.exp_add, h, sin_add_two_pi]
  congr 1
  push_cast
  ring

/-- The mean current is the imaginary part of the mean of the phase factor. -/
private theorem meanSupercurrent_eq (Ic ħ e V V₁ ω φ₀ T : ℝ) :
    meanSupercurrent Ic (biasedPhase ħ e V V₁ ω φ₀) T
      = Ic * (Complex.exp (Complex.I * φ₀) * ((∫ t in (0 : ℝ)..T,
          phaseFactor (2 * e / ħ * V) (2 * e * V₁ / (ħ * ω)) ω t) / T)).im := by
  set a := 2 * e / ħ * V with ha
  set b := 2 * e * V₁ / (ħ * ω) with hb
  have hpt : ∀ t, sin (biasedPhase ħ e V V₁ ω φ₀ t)
      = (Complex.exp (Complex.I * φ₀) * phaseFactor a b ω t).im := fun t => by
    rw [phaseFactor, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im, biasedPhase, add_assoc]
  have hint : IntervalIntegrable (fun t => Complex.exp (Complex.I * φ₀) * phaseFactor a b ω t)
      MeasureTheory.volume 0 T :=
    (continuous_const.mul (continuous_phaseFactor a b ω)).intervalIntegrable _ _
  have h := Complex.imCLM.intervalIntegral_comp_comm hint
  simp only [Complex.imCLM_apply] at h
  rw [meanSupercurrent, intervalIntegral.integral_const_mul]
  simp only [hpt]
  rw [h, intervalIntegral.integral_const_mul, mul_div_assoc, ← Complex.div_ofReal_im,
    mul_div_assoc]

/-- **A mean current flows only on a step**: if `2eV ≠ n ħω` for all integers `n`, the mean current
tends to zero. -/
theorem tendsto_meanSupercurrent_of_ne (hħ : ħ ≠ 0) (hω : ω ≠ 0)
    (hV : ∀ n : ℤ, 2 * e * V ≠ n * (ħ * ω)) (h : IsVoltageBiased ħ e V V₁ ω φ) (Ic : ℝ) :
    Tendsto (meanSupercurrent Ic φ) atTop (𝓝 0) := by
  rw [h.eq_biasedPhase hω]
  set a := 2 * e / ħ * V with ha
  set b := 2 * e * V₁ / (ħ * ω) with hb
  set z := Complex.exp (Complex.I * (a * (2 * π / ω) : ℝ)) with hz
  have hz1 : z ≠ 1 := fun h1 => by
    rw [hz, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : a * (2 * π / ω) = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    refine hV n ?_
    rw [ha] at h2
    field_simp at h2
    linear_combination h2
  have hm := tendsto_mean_zero_of_quasiperiodic (continuous_phaseFactor a b ω)
    (P := 2 * π / ω) (div_ne_zero two_pi_pos.ne' hω) (z := z)
    (by rw [hz, mul_comm, Complex.norm_exp_ofReal_mul_I]) hz1
    (phaseFactor_add_period a b hω)
  have h2 := ((Complex.continuous_im.tendsto _).comp
    (hm.const_mul (Complex.exp (Complex.I * φ 0)))).const_mul Ic
  rw [mul_zero, Complex.zero_im, mul_zero] at h2
  exact h2.congr fun T => (meanSupercurrent_eq _ _ _ _ _ _ _ _).symm

/-- **On the `n`-th step**, `2eV = n ħω`, the mean current tends to
`I_c J_n(-2eV₁/ħω) sin φ₀`. -/
theorem tendsto_meanSupercurrent_step (hħ : ħ ≠ 0) (hω : ω ≠ 0) {n : ℤ}
    (hV : 2 * e * V = n * (ħ * ω)) (h : IsVoltageBiased ħ e V V₁ ω φ) (Ic : ℝ) :
    Tendsto (meanSupercurrent Ic φ) atTop
      (𝓝 (Ic * (besselFourier n (-(2 * e * V₁ / (ħ * ω))) * sin (φ 0)))) := by
  have hφ := h.eq_biasedPhase hω
  set b := 2 * e * V₁ / (ħ * ω) with hb
  have ha : 2 * e / ħ * V = n * ω := by
    rw [div_mul_eq_mul_div, hV]
    field_simp
  have hP : 2 * π / ω ≠ 0 := div_ne_zero two_pi_pos.ne' hω
  have hper : Function.Periodic (phaseFactor (n * ω) b ω) (2 * π / ω) := fun t => by
    have h1 : Complex.exp (Complex.I * ((n * ω) * (2 * π / ω) : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      rw [mul_assoc, mul_div_cancel₀ _ hω]
      push_cast
      ring
    rw [phaseFactor_add_period _ _ hω, h1, one_mul]
  have hperiod : (∫ t in (0 : ℝ)..(2 * π / ω), phaseFactor (n * ω) b ω t) / (2 * π / ω : ℝ)
      = (besselFourier n (-b) : ℝ) := by
    have h1 : ∫ t in (0 : ℝ)..(2 * π / ω), phaseFactor (n * ω) b ω t
        = ω⁻¹ • ∫ θ in (0 : ℝ)..2 * π, Complex.exp (Complex.I * (n * θ + b * sin θ : ℝ)) := by
      have h2 := intervalIntegral.integral_comp_mul_left
        (fun θ => Complex.exp (Complex.I * (n * θ + b * sin θ : ℝ))) (a := 0) (b := 2 * π / ω) hω
      rw [mul_zero, mul_div_cancel₀ _ hω] at h2
      rw [← h2]
      simp only [phaseFactor, mul_assoc]
    rw [h1, integral_exp_I_mul_add_sin, Complex.real_smul]
    have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    push_cast
    field_simp
  have hm := tendsto_mean_of_periodic (continuous_phaseFactor (n * ω) b ω) hP hper
  rw [hperiod] at hm
  have h2 := ((Complex.continuous_im.tendsto _).comp
    (hm.const_mul (Complex.exp (Complex.I * φ 0)))).const_mul Ic
  have e1 : (Complex.exp (Complex.I * φ 0) * (besselFourier n (-b) : ℝ)).im
      = besselFourier n (-b) * sin (φ 0) := by
    rw [Complex.im_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, mul_comm]
  rw [e1] at h2
  refine h2.congr fun T => ?_
  rw [Function.comp_apply]
  conv_rhs => rw [hφ, meanSupercurrent_eq, ha, ← hb]

/-- **The height of the `n`-th step**: the largest mean current of the solutions, over their initial
phases, is `I_c |J_n(2eV₁/ħω)|`. -/
theorem isGreatest_shapiroStep (hħ : ħ ≠ 0) (hω : ω ≠ 0) {n : ℤ} (hV : 2 * e * V = n * (ħ * ω))
    (hIc : 0 ≤ Ic) (V₁ : ℝ) :
    IsGreatest {I | ∃ φ, IsVoltageBiased ħ e V V₁ ω φ ∧
        Tendsto (meanSupercurrent Ic φ) atTop (𝓝 I)}
      (Ic * |besselFourier n (2 * e * V₁ / (ħ * ω))|) := by
  set b := 2 * e * V₁ / (ħ * ω) with hb
  have habs : |besselFourier n (-b)| = |besselFourier n b| := by
    rw [besselFourier_neg_right, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hlim : ∀ φ₀, Tendsto (meanSupercurrent Ic (biasedPhase ħ e V V₁ ω φ₀)) atTop
      (𝓝 (Ic * (besselFourier n (-b) * sin φ₀))) := fun φ₀ => by
    have h := tendsto_meanSupercurrent_step hħ hω hV
      (isVoltageBiased_biasedPhase hω ħ e V V₁ φ₀) Ic
    have h0 : biasedPhase ħ e V V₁ ω φ₀ 0 = φ₀ := by simp [biasedPhase]
    rwa [h0] at h
  constructor
  · rcases le_total 0 (besselFourier n (-b)) with hs | hs
    · refine ⟨_, isVoltageBiased_biasedPhase hω ħ e V V₁ (π / 2), ?_⟩
      have h := hlim (π / 2)
      rwa [sin_pi_div_two, mul_one, ← abs_of_nonneg hs, habs] at h
    · refine ⟨_, isVoltageBiased_biasedPhase hω ħ e V V₁ (-(π / 2)), ?_⟩
      have h := hlim (-(π / 2))
      rwa [sin_neg, sin_pi_div_two, mul_neg_one, ← abs_of_nonpos hs, habs] at h
  · rintro I ⟨φ, hφ, hI⟩
    rw [tendsto_nhds_unique hI (tendsto_meanSupercurrent_step hħ hω hV hφ Ic), ← habs]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hIc
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

end PhysicsMath.CondensedMatter.JosephsonCircuits
