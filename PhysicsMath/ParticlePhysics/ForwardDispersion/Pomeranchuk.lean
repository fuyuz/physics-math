module

public import PhysicsMath.Mathematics.HalfPlaneLimits

/-!
# Pomeranchuk's theorem

Let `f(E)` be the forward amplitude of `A B → A B` as a function of the energy of `A` in the rest
frame of `B`. The amplitude of the antiparticle `Ā` is `conj f(-E)` (crossing), and the optical
theorem gives the total cross sections `σ(E) = (4π/E) Im f(E)`. If `f` is analytic in the upper
half-plane, `‖f(E)‖/E` stays bounded, and both total cross sections have limits for `E → ∞`, then
**the limits are the same**.

The bound on `f(E)/E` is needed: `f(E) = E log(E + i)` has the constant cross sections `0` for `A`
and `4π²` for `Ā`; there the real part of `f(E)/E` grows like `log E`.

## Physical assumptions
**Analyticity** in the upper half-plane of the energy (causality), **crossing**, the optical
theorem, and the **bound** `‖f(z)‖ ≤ M (1 + ‖z‖)`, which is stronger than what axiomatic field
theory gives and is Pomeranchuk's assumption on the real part; the limits of the cross sections
are assumed to exist. They describe the amplitude and are not derived here.
Units `ħ = c = 1`.

## Main definitions
- `crossedAmplitude f`
- `labCrossSection f E`

## Main results
- `pomeranchuk`
- `pomeranchuk_needs_bound`

## Not covered
Cross sections that grow with the energy, for which only the ratio tends to one under further
assumptions.

## References
- I. Ya. Pomeranchuk, *Equality of the nucleon and antinucleon total interaction cross section at
  high energies*, Sov. Phys. JETP **7**, 499 (1958)
-/

@[expose] public section

open Complex Set Filter
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.ParticlePhysics.ForwardDispersion

open Mathematics

/-- **Crossing**: the amplitude of the antiparticle at the real energy `E` is `conj f(-E)`. -/
noncomputable def crossedAmplitude (f : ℂ → ℂ) (E : ℝ) : ℂ := conj (f (-E : ℝ))

/-- **The optical theorem** in the rest frame of the target, `σ = (4π/E) Im f`, for the values
`g(E)` of an amplitude on the real axis. -/
noncomputable def labCrossSection (g : ℝ → ℂ) (E : ℝ) : ℝ := 4 * π / E * (g E).im

/-- **Pomeranchuk's theorem**: the total cross sections of a particle and of its antiparticle
have the same limit. -/
theorem pomeranchuk {f : ℂ → ℂ} {M σ σ' : ℝ}
    (hc : ContinuousOn f {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ f {z | 0 < z.im})
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M * (1 + ‖z‖))
    (hσ : Tendsto (labCrossSection fun E => f E) atTop (𝓝 σ))
    (hσ' : Tendsto (labCrossSection (crossedAmplitude f)) atTop (𝓝 σ')) : σ = σ' := by
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM 0 (by simp))
    simpa using this
  have hne : ∀ z : ℂ, 0 ≤ z.im → z + I ≠ 0 := fun z hz h0 => by
    have := congrArg Complex.im h0
    rw [add_im, I_im, zero_im] at this
    linarith
  -- `g = f/(z + i)` is bounded
  set g : ℂ → ℂ := fun z => f z / (z + I) with hg
  have hgc : ContinuousOn g {z | 0 ≤ z.im} :=
    hc.div (continuousOn_id.add continuousOn_const) hne
  have hgd : DifferentiableOn ℂ g {z | 0 < z.im} :=
    hd.div (differentiableOn_id.add_const I) fun z (hz : 0 < z.im) => hne z hz.le
  have hgM : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ 2 * M := by
    intro z hz
    have h1 : 1 ≤ ‖z + I‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      rw [add_im, I_im, abs_of_nonneg (by linarith)]
      linarith
    have h2 : ‖z‖ ≤ ‖z + I‖ + 1 := by
      have := norm_sub_le (z + I) I
      rwa [add_sub_cancel_right, norm_I] at this
    rw [hg, norm_div, div_le_iff₀ (zero_lt_one.trans_le h1)]
    refine (hM z hz).trans ?_
    have h3 : 1 + ‖z‖ ≤ 4 * ‖z + I‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + ‖z‖ ≤ 2 * (‖z + I‖ + 0) by
      have := norm_nonneg z
      rcases le_or_gt ‖z‖ 3 with h | h
      · rcases le_or_gt ‖z‖ 1 with h' | h'
        · linarith
        · have h4 : (1 + ‖z‖) ^ 2 ≤ (2 * ‖z + I‖) ^ 2 := by
            have h5 : ‖z‖ ^ 2 + 1 ≤ ‖z + I‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
              simp only [add_re, I_re, add_zero, add_im, I_im]
              nlinarith
            nlinarith [sq_nonneg (‖z‖ - 1)]
          have := (sq_le_sq₀ (by positivity) (by positivity)).1 h4
          linarith
      · linarith) hM0]
  -- the limits of `Im g`
  have hrest : Tendsto (fun x : ℝ => (f x).im * (x / (x ^ 2 + 1)) - (f x).re / (x ^ 2 + 1)
      - (g x).im) (cocompact ℝ) (𝓝 0) := by
    refine tendsto_const_nhds.congr fun x => ?_
    simp only [hg, div_im, add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add,
      mul_one, normSq_apply]
    ring
  have hre : Tendsto (fun x : ℝ => (f x).re / (x ^ 2 + 1)) (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => 2 * M * ‖x‖⁻¹) ?_ ?_
    · filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with x hx
      have h1 := (abs_re_le_norm _).trans (hM x (by simp))
      rw [norm_real] at h1
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 + 1),
        ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
        ← sq_abs x, ← Real.norm_eq_abs x]
      nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg x), mul_nonneg hM0
        (mul_nonneg (norm_nonneg x) (sub_nonneg.2 hx))]
    · simpa using (tendsto_norm_cocompact_atTop (E := ℝ)).inv_tendsto_atTop.const_mul (2 * M)
  have hfac : Tendsto (fun x : ℝ => x ^ 2 / (x ^ 2 + 1)) (cocompact ℝ) (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => (‖x‖ ^ 2 + 1)⁻¹) (cocompact ℝ) (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 1 ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_norm_cocompact_atTop)).inv_tendsto_atTop
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    refine h'.congr fun x => ?_
    rw [Real.norm_eq_abs, sq_abs]
    have : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have limit : ∀ (l : Filter ℝ) (c : ℝ), l ≤ cocompact ℝ → (∀ᶠ x in l, x ≠ 0) →
      Tendsto (fun x : ℝ => (f x).im / x) l (𝓝 c) → Tendsto (fun x : ℝ => (g x).im) l (𝓝 c) := by
    intro l c hl h0 h
    have h1 := ((h.mul (hfac.mono_left hl)).sub (hre.mono_left hl)).sub (hrest.mono_left hl)
    rw [mul_one, sub_zero, sub_zero] at h1
    refine h1.congr' (h0.mono fun x hx => ?_)
    have : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hπ : (4 : ℝ) * π ≠ 0 := by positivity
  have htop : Tendsto (fun x : ℝ => (g x).im) atTop (𝓝 (σ / (4 * π))) := by
    refine limit atTop _ atTop_le_cocompact (eventually_ne_atTop 0)
      ((hσ.div_const (4 * π)).congr fun x => ?_)
    rw [labCrossSection]
    field_simp
  have hbot : Tendsto (fun x : ℝ => (g x).im) atBot (𝓝 (σ' / (4 * π))) := by
    refine limit atBot _ atBot_le_cocompact (eventually_ne_atBot 0)
      (((hσ'.comp tendsto_neg_atBot_atTop).div_const (4 * π)).congr fun x => ?_)
    rw [Function.comp_apply, labCrossSection, crossedAmplitude, neg_neg, conj_im]
    field_simp
  have h := eq_of_tendsto_im_of_upperHalfPlane hgc hgd hgM htop hbot
  exact (div_left_inj₀ hπ).1 h

/-- **The bound on `f(E)/E` is needed**: `f(z) = z log(z + i)` is analytic in the upper half-plane,
and its cross sections are `0` for the particle and `4π²` for the antiparticle. -/
theorem pomeranchuk_needs_bound :
    ∃ f : ℂ → ℂ, ContinuousOn f {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ f {z | 0 < z.im}
      ∧ Tendsto (labCrossSection fun E => f E) atTop (𝓝 0)
      ∧ Tendsto (labCrossSection (crossedAmplitude f)) atTop (𝓝 (4 * π ^ 2)) := by
  have hslit : ∀ z : ℂ, 0 ≤ z.im → z + I ∈ slitPlane := fun z hz =>
    Or.inr (by
      rw [add_im, I_im]
      positivity)
  refine ⟨fun z => z * log (z + I),
    continuousOn_id.mul ((continuousOn_id.add continuousOn_const).clog hslit),
    differentiableOn_id.mul ((differentiableOn_id.add_const I).clog fun z (hz : 0 < z.im) =>
      hslit z hz.le), ?_, ?_⟩
  -- the argument of `x + i` tends to `0` on the right and to `π` on the left
  · have harg : Tendsto (fun x : ℝ => arg (1 + x⁻¹ * I)) atTop (𝓝 (arg 1)) := by
      refine (continuousAt_arg one_mem_slitPlane).tendsto.comp ?_
      have h := ((continuous_ofReal.tendsto' 0 0 ofReal_zero).comp
        (tendsto_inv_atTop_zero (𝕜 := ℝ))).mul_const I
      simpa using h.const_add 1
    rw [arg_one] at harg
    have h := harg.const_mul (4 * π)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have e : (x : ℂ) + I = (x : ℂ) * (1 + x⁻¹ * I) := by
      have : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
      push_cast
      field_simp
    have harg' : arg ((x : ℂ) + I) = arg (1 + x⁻¹ * I) := by
      rw [e, arg_ofReal_mul hx]
    rw [labCrossSection, im_ofReal_mul, log_im, harg']
    have := hx.ne'
    field_simp
  · have harg : Tendsto (fun x : ℝ => arg (-1 + x⁻¹ * I)) atTop (𝓝 π) := by
      have h := ((continuous_ofReal.tendsto' 0 0 ofReal_zero).comp
        (tendsto_inv_atTop_zero (𝕜 := ℝ))).mul_const I
      have h1 : Tendsto (fun x : ℝ => -1 + (x⁻¹ : ℝ) * I) atTop (𝓝[{z | 0 ≤ z.im}] (-1)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using h.const_add (-1)) ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        show 0 ≤ (-1 + ((x⁻¹ : ℝ) : ℂ) * I).im
        rw [add_im, neg_im, one_im, neg_zero, zero_add, im_ofReal_mul, I_im, mul_one]
        exact (inv_pos.2 hx).le
      have h2 := (continuousWithinAt_arg_of_re_neg_of_im_zero (z := -1) (by simp) (by simp)).tendsto
      rw [arg_neg_one] at h2
      simpa only [Function.comp_def, ofReal_inv] using h2.comp h1
    have h := harg.const_mul (4 * π)
    rw [show 4 * π * π = 4 * π ^ 2 by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have e : ((-x : ℝ) : ℂ) + I = (x : ℂ) * (-1 + x⁻¹ * I) := by
      have : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
      push_cast
      field_simp
    have harg' : arg (((-x : ℝ) : ℂ) + I) = arg (-1 + x⁻¹ * I) := by
      rw [e, arg_ofReal_mul hx]
    rw [labCrossSection, crossedAmplitude, conj_im, im_ofReal_mul, log_im, harg']
    have := hx.ne'
    field_simp

end PhysicsMath.ParticlePhysics.ForwardDispersion
