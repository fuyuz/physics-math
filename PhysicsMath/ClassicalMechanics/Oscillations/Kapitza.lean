module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhysicsMath.ClassicalMechanics.Oscillations.ShakenPendulumStability
public import PhysicsMath.Mathematics.CoshCosRemainder

/-!
# Kapitza's criterion: fast shaking stabilizes the upper position

For the shaken inverted pendulum of `ShakenPendulum.lean` with `u = d² s` fixed, the trace of the
map over one period obeys `trace - 2 = (4ω₀² - u²/3) s² + o(s²)`. The upper position is therefore
**stabilized** by fast shaking if `u² > 12 ω₀²`, and unstable if `u² < 12 ω₀²`. This is Kapitza's
criterion: the mean square velocity of the support, `l² u²/12`, exceeds `g l`.

## Physical assumptions
Those of `ShakenPendulum.lean`: the linearized pendulum on a support with piecewise constant
acceleration.

## Main results
- `tendsto_trace_sub_two_div_sq`: the expansion for fast shaking
- `eventually_stable_of_lt`, `eventually_unstable_of_lt`: **Kapitza's criterion**

## Not covered
The boundary `u² = 12 ω₀²`, the nonlinear pendulum, a sinusoidal motion of the support.

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*
-/

@[expose] public section

open Matrix Real Set Filter
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Oscillations

open PhysicsMath.Mathematics

variable {ω₀ : ℝ}

/-- **The expansion for fast shaking**: with `u = d² s` fixed,
`(trace - 2) / s² → 4 ω₀² - u²/3`. -/
theorem tendsto_trace_sub_two_div_sq (ω₀ : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun s => ((periodMatrix ω₀ (√(u / s)) s).trace - 2) / s ^ 2) (𝓝[>] 0)
      (𝓝 (4 * ω₀ ^ 2 - u ^ 2 / 3)) := by
  set a : ℝ → ℝ := fun s => √(u * s + ω₀ ^ 2 * s ^ 2) with ha
  set b : ℝ → ℝ := fun s => √(u * s - ω₀ ^ 2 * s ^ 2) with hb
  have h0 : ∀ f : ℝ → ℝ, Continuous f → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun f hf =>
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ ω₀ ^ 2 * s < u := by
    have h := (h0 (fun s => ω₀ ^ 2 * s) (by fun_prop)).eventually_lt_const (u := u)
      (by simpa using hu)
    filter_upwards [h, self_mem_nhdsWithin] with s h1 h2 using ⟨h2, h1⟩
  have hsq : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < a s ∧ 0 < b s
      ∧ a s ^ 2 = u * s + ω₀ ^ 2 * s ^ 2 ∧ b s ^ 2 = u * s - ω₀ ^ 2 * s ^ 2 := by
    filter_upwards [hsmall] with s ⟨hs, hsu⟩
    have h1 : 0 < u * s - ω₀ ^ 2 * s ^ 2 := by
      have := mul_pos hs (sub_pos.2 hsu)
      linear_combination this
    have h2 : 0 < u * s + ω₀ ^ 2 * s ^ 2 := by positivity
    exact ⟨sqrt_pos.2 h2, sqrt_pos.2 h1, sq_sqrt h2.le, sq_sqrt h1.le⟩
  have ha0 : Tendsto a (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hsq.mono fun s h => h.1.ne'⟩
    have h := h0 a (by fun_prop)
    simpa [ha] using h
  have hb0 : Tendsto b (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hsq.mono fun s h => h.2.1.ne'⟩
    have h := h0 b (by fun_prop)
    simpa [hb] using h
  -- `a² / s` and `b² / s`
  have hr : ∀ c : ℝ, Tendsto (fun s => u + c * s) (𝓝[>] 0) (𝓝 u) := fun c => by
    simpa using h0 (fun s => u + c * s) (by fun_prop)
  set A : ℝ → ℝ := fun s => (cosh (a s) - 1 - a s ^ 2 / 2) / s ^ 2 with hA
  set B : ℝ → ℝ := fun s => (cos (b s) - 1 + b s ^ 2 / 2) / s ^ 2 with hB
  have hAl : Tendsto A (𝓝[>] 0) (𝓝 (1 / 24 * u ^ 2)) := by
    refine ((tendsto_cosh_sub_quadratic_div_pow.comp ha0).mul ((hr (ω₀ ^ 2)).pow 2)).congr' ?_
    filter_upwards [hsq, hsmall] with s h hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have h4 : a s ^ 4 = (a s ^ 2) ^ 2 := by ring
    have h5 : u + ω₀ ^ 2 * s = a s ^ 2 / s := by
      rw [h.2.2.1]
      field_simp
    have h6 : a s ≠ 0 := h.1.ne'
    simp only [Function.comp_apply, hA, h4, h5]
    field_simp
  have hBl : Tendsto B (𝓝[>] 0) (𝓝 (1 / 24 * u ^ 2)) := by
    refine ((tendsto_cos_sub_quadratic_div_pow.comp hb0).mul ((hr (-ω₀ ^ 2)).pow 2)).congr' ?_
    filter_upwards [hsq, hsmall] with s h hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have h4 : b s ^ 4 = (b s ^ 2) ^ 2 := by ring
    have h5 : u + -ω₀ ^ 2 * s = b s ^ 2 / s := by
      rw [h.2.2.2]
      field_simp
      ring
    have h6 : b s ≠ 0 := h.2.1.ne'
    simp only [Function.comp_apply, hB, h4, h5]
    field_simp
  -- `sinh a / a` and `sin b / b`
  have hsinh : Tendsto (fun s => sinh (a s) / a s) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [zero_add, sinh_zero, sub_zero, cosh_zero, smul_eq_mul] at h
    exact (h.comp ha0).congr fun s => by rw [Function.comp_apply, inv_mul_eq_div]
  have hsin : Tendsto (fun s => sin (b s) / b s) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto sinc (𝓝[≠] 0) (𝓝 1) :=
      (continuous_sinc.tendsto' 0 1 sinc_zero).mono_left nhdsWithin_le_nhds
    refine (h.comp hb0).congr' ?_
    filter_upwards [hsq] with s h
    rw [Function.comp_apply, sinc_of_ne_zero h.2.1.ne']
  have hsinsin := (hsinh.mul hsin).const_mul (2 * ω₀ ^ 2)
  have hcos := (((((hAl.add hBl).const_add (ω₀ ^ 2)).sub
    (((hr (ω₀ ^ 2)).mul (hr (-ω₀ ^ 2))).div_const 4)).add
      (hAl.mul (h0 (fun s => -((u * s - ω₀ ^ 2 * s ^ 2) / 2)) (by fun_prop)))).add
        (hBl.mul (h0 (fun s => (u * s + ω₀ ^ 2 * s ^ 2) / 2) (by fun_prop)))).add
          ((hAl.mul hBl).mul (h0 (fun s => s ^ 2) (by fun_prop)))
  have htot := (hcos.const_mul 2).add hsinsin
  have hval : 2 * (ω₀ ^ 2 + (1 / 24 * u ^ 2 + 1 / 24 * u ^ 2) - u * u / 4
        + 1 / 24 * u ^ 2 * -((u * 0 - ω₀ ^ 2 * 0 ^ 2) / 2)
        + 1 / 24 * u ^ 2 * ((u * 0 + ω₀ ^ 2 * 0 ^ 2) / 2)
        + 1 / 24 * u ^ 2 * (1 / 24 * u ^ 2) * 0 ^ 2) + 2 * ω₀ ^ 2 * (1 * 1)
      = 4 * ω₀ ^ 2 - u ^ 2 / 3 := by ring
  rw [hval] at htot
  refine htot.congr' ?_
  filter_upwards [hsq, hsmall] with s h ⟨hs, hsu⟩
  have hs0 : s ≠ 0 := hs.ne'
  have hd : ω₀ ^ 2 < √(u / s) ^ 2 := by
    rw [sq_sqrt (div_nonneg hu.le hs.le), lt_div_iff₀ hs]
    exact hsu
  have hκ : growthRate ω₀ (√(u / s)) = a s / s := by
    rw [eq_div_iff hs0, growthRate, sq_sqrt (div_nonneg hu.le hs.le)]
    simp only [ha]
    conv_lhs => arg 2; rw [← sqrt_sq hs.le]
    rw [← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hν : shakenFrequency ω₀ (√(u / s)) = b s / s := by
    rw [eq_div_iff hs0, shakenFrequency, sq_sqrt (div_nonneg hu.le hs.le)]
    simp only [hb]
    conv_lhs => arg 2; rw [← sqrt_sq hs.le]
    rw [← sqrt_mul (sub_nonneg.2 (by rw [le_div_iff₀ hs]; exact hsu.le))]
    congr 1
    field_simp
  have ha' : a s ≠ 0 := h.1.ne'
  have hb' : b s ≠ 0 := h.2.1.ne'
  have hc : cosh (a s) = 1 + a s ^ 2 / 2 + s ^ 2 * A s := by
    simp only [hA]
    field_simp
    ring
  have hco : cos (b s) = 1 - b s ^ 2 / 2 + s ^ 2 * B s := by
    simp only [hB]
    field_simp
    ring
  have hdiff : a s / s / (b s / s) - b s / s / (a s / s) = 2 * ω₀ ^ 2 * s ^ 2 / (a s * b s) := by
    have e : 2 * ω₀ ^ 2 * s ^ 2 = a s ^ 2 - b s ^ 2 := by
      rw [h.2.2.1, h.2.2.2]
      ring
    rw [e]
    field_simp
  rw [trace_periodMatrix hd, hκ, hν, div_mul_cancel₀ _ hs0, div_mul_cancel₀ _ hs0, hdiff, hc,
    hco, h.2.2.1, h.2.2.2]
  field_simp
  ring

private theorem eventually_lt_sq_sqrt_div (ω₀ : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ ω₀ ^ 2 < √(u / s) ^ 2 := by
  have h : Tendsto (fun s : ℝ => ω₀ ^ 2 * s) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  filter_upwards [h.eventually_lt_const hu, self_mem_nhdsWithin] with s h1 (hs : 0 < s)
  refine ⟨hs, ?_⟩
  rwa [sq_sqrt (div_nonneg hu.le hs.le), lt_div_iff₀ hs]

/-- **Fast shaking stabilizes the upper position** (Kapitza's criterion): if `u² > 12 ω₀²`, then
for all sufficiently short periods every motion is bounded, where the acceleration is chosen such
that `d² s = u`. -/
theorem eventually_stable_of_lt {u : ℝ} (hu : 0 < u) (h : 12 * ω₀ ^ 2 < u ^ 2) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x v, IsShakenPendulumMotion ω₀ (√(u / s)) s x v →
      ∃ C, ∀ t, |x t| ≤ C ∧ |v t| ≤ C := by
  have hlim := tendsto_trace_sub_two_div_sq ω₀ hu
  have h0 : Tendsto (fun s => (periodMatrix ω₀ (√(u / s)) s).trace - 2) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow 2).tendsto' 0 0 (zero_pow two_ne_zero)).mono_left nhdsWithin_le_nhds
    have h3 := hlim.mul h2
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')
  filter_upwards [eventually_lt_sq_sqrt_div ω₀ hu,
    hlim.eventually_lt_const (u := 0) (by linear_combination h / 3),
    h0.eventually_const_lt (u := -4) (by norm_num)] with s ⟨hs, hd⟩ h1 h2 x v hm
  refine hm.bounded_of_abs_trace_lt hd hs (abs_lt.2 ⟨by linear_combination h2, ?_⟩)
  have h3 := (div_lt_iff₀ (pow_pos hs 2)).1 h1
  rw [zero_mul] at h3
  exact sub_neg.1 h3

/-- **Slow shaking does not suffice**: if `u² < 12 ω₀²`, then for all sufficiently short periods
some motion is unbounded. -/
theorem eventually_unstable_of_lt {u : ℝ} (hu : 0 < u) (h : u ^ 2 < 12 * ω₀ ^ 2) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ x v, IsShakenPendulumMotion ω₀ (√(u / s)) s x v ∧
      ∀ C, ∃ t, 0 ≤ t ∧ C < |x t| := by
  filter_upwards [eventually_lt_sq_sqrt_div ω₀ hu,
    (tendsto_trace_sub_two_div_sq ω₀ hu).eventually_const_lt (u := 0)
      (by linear_combination h / 3)] with s ⟨hs, hd⟩ h1
  refine exists_unbounded_of_two_lt_abs_trace hd hs (lt_of_lt_of_le ?_ (le_abs_self _))
  have h2 := (lt_div_iff₀ (pow_pos hs 2)).1 h1
  rw [zero_mul] at h2
  exact sub_pos.1 h2

end PhysicsMath.ClassicalMechanics.Oscillations
